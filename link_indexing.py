# -*- coding: utf-8 -*-
"""
فهرسة — Link Indexing
=====================
أداة محلية صغيرة: تحوّل قائمة تشغيل يوتيوب أو سلسلة منشورات تيليجرام إلى قائمة
مرقّمة، رابط كل درس فيها داخل عنوانه، جاهزة للنسخ واللصق في تيليجرام.

- يوتيوب: إدخال رابط قائمة تشغيل -> قائمة بكل حلقة وعنوانها والرابط داخل العنوان.
- تليجرام (القنوات العامة فقط): إدخال رابط أول منشور وآخر منشور -> النتيجة نفسها.
تظهر النتيجة داخل البرنامج، وينسخها المستخدم ويلصقها بنفسه.

التشغيل من المصدر:  python link_indexing.py
(وضع يوتيوب من المصدر يحتاج مكتبة yt-dlp:  pip install yt-dlp)
أو شغّل النسخة الجاهزة:  فهرسة.exe  (لا تحتاج تثبيت أي شيء)
"""

import html
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

MAX_TELEGRAM_RANGE = 500
TELEGRAM_WORKERS = 8
USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"
)

# تقدم آخر عملية جلب (تعرضه الواجهة أثناء الانتظار)
_progress_lock = threading.Lock()
_progress = {"active": False, "done": 0, "total": 0, "stage": ""}


def _set_progress(active=None, done=None, total=None, stage=None):
    with _progress_lock:
        if active is not None:
            _progress["active"] = active
        if done is not None:
            _progress["done"] = done
        if total is not None:
            _progress["total"] = total
        if stage is not None:
            _progress["stage"] = stage


def get_progress():
    with _progress_lock:
        return dict(_progress)


# ------------------------- جمع العناوين والروابط -------------------------

def format_entries(entries, fmt="md"):
    """entries: قائمة (عنوان, لينك) -> نص مرقّم بالفورمات المطلوب."""
    lines = []
    for n, (title, link) in enumerate(entries, start=1):
        if fmt == "plain":
            lines.append(f"{n}. {title}\n{link}")
        else:  # md: اللينك جوّه العنوان
            safe_title = title.replace("[", r"\[").replace("]", r"\]")
            lines.append(f"{n}. [{safe_title}]({link})")
    joiner = "\n\n" if fmt == "plain" else "\n"
    return joiner.join(lines)


def parse_telegram_link(s):
    s = (s or "").strip()
    m = re.search(
        r"(?:https?://)?(?:t\.me|telegram\.me|telegram\.dog)/(?:s/)?([A-Za-z][A-Za-z0-9_]*)/(\d+)",
        s,
    )
    if not m:
        raise ValueError(
            "رابط تيليجرام غير صحيح. يرجى إدخال رابط بصيغة: https://t.me/ChannelName/123"
        )
    return m.group(1), int(m.group(2))


# سطور تمهيدية قصيرة تسبق العنوان الحقيقي في بعض المنشورات (مثل: "جديد الحلقة:")
_LEADIN_PHRASES = {
    "جديد", "جديدنا", "الجديد", "حصري", "حصريا", "حصريًا",
    "شاهد", "شاهدوا", "شاهد الآن", "استمع", "استمعوا", "اسمع", "اسمعوا",
    "الحلقة الجديدة", "حلقة جديدة", "جديد الحلقة", "منشور جديد", "فيديو جديد",
    "درس جديد", "درس اليوم", "موضوع اليوم", "عنوان الدرس", "العنوان",
    "تابعونا", "اشتركوا", "لا تفوتكم", "لا تفوتك", "لا يفوتك",
}
# بدايات تدل على أن السطر اسم قناة/مصدر وليس عنوان الدرس (تُطبَّق فقط على السطور القصيرة)
_ATTRIBUTION_RE = re.compile(
    r"^(?:إذاعة|قناة|القناة|المصدر|مصدر|من قناة|عبر قناة|عبر|via|source|channel)\b",
    re.IGNORECASE,
)
# علامة 👤 التي تلحق عادةً باسم القناة/المصدر في تيليجرام
_ATTRIBUTION_EMOJI = "\U0001F464"


def _is_meta_line(raw_line, cleaned):
    """هل السطر اسم قناة/مصدر أو سطر تمهيدي قصير وليس عنوان الدرس؟"""
    if _ATTRIBUTION_EMOJI in raw_line:
        return True  # سطر اسم القناة/المصدر مثل: "إذاعة مختلف 👤"
    words = cleaned.split()
    if cleaned.startswith("@") and len(words) <= 2:
        return True  # مجرد معرف قناة مثل: @SomeChannel
    if len(words) <= 5 and (
        cleaned.endswith((":", "："))
        or cleaned.rstrip("!.-–— ") in _LEADIN_PHRASES
    ):
        return True  # سطر تمهيدي مثل: "جديد الحلقة:" أو "شاهد الآن:"
    if (
        len(words) <= 4
        and "|" not in cleaned
        and not re.search(r"\s[-–—]\s", cleaned)
        and _ATTRIBUTION_RE.match(cleaned)
    ):
        return True  # سطر قصير يبدأ باسم قناة/مصدر مثل: "إذاعة مختلف"
    return False


def extract_title(raw):
    """استخراج عنوان الدرس فقط من نص المنشور.

    العنوان هو أول سطر ذي معنى في نص المنشور. يتم تجاهل:
    - أسطر الهاشتاجات الخالصة (#فقه_النفس ...)
    - أسطر الروابط الخالصة (https://... و t.me/...)
    - أسطر اسم القناة/المصدر (مثل "إذاعة مختلف 👤" أو "@Channel")
    - الأسطر التمهيدية القصيرة قبل العنوان (مثل "جديد الحلقة:")
    - أي أسطر تالية بعد سطر العنوان مهما كانت (هاشتاجات أو لينكات بعيدة)
    كما يتم حذف الهاشتاجات والروابط الملحقة بآخر سطر العنوان نفسه.
    """
    if not raw:
        return ""
    for line in raw.splitlines():
        text = re.sub(r"https?://\S+|t\.me/\S+", " ", line)
        tokens = [t for t in text.split() if not t.startswith("#")]
        # إسقاط الرموز والإيموجي والفواصل المنفصلة في أول السطر وآخره (مثل 👇 و | و -)
        while tokens and not re.search(r"[^\W_]", tokens[0], re.UNICODE):
            tokens.pop(0)
        while tokens and not re.search(r"[^\W_]", tokens[-1], re.UNICODE):
            tokens.pop()
        cleaned = " ".join(tokens).strip()
        cleaned = re.sub(r"^[-•·–—]+\s*", "", cleaned).strip()
        if not cleaned:
            continue
        if re.fullmatch(r"[\s\-•·=~_┈┉–—*]+", cleaned):
            continue  # سطر فواصل/زخرفة فقط
        if _is_meta_line(line, cleaned):
            continue  # اسم قناة/مصدر أو سطر تمهيدي قصير
        return cleaned
    return ""


class _MessageTextParser(HTMLParser):
    """يستخرج نص المنشور من صفحة المعاينة (embed) مع الحفاظ على فواصل الأسطر."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self._depth = 0
        self._capturing = False
        self._parts = []
        self.found = False

    def handle_starttag(self, tag, attrs):
        if self._capturing:
            if tag == "br":
                self._parts.append("\n")
            elif tag == "div":
                self._depth += 1
                self._parts.append("\n")
        elif tag == "div":
            cls = dict(attrs).get("class") or ""
            if "tgme_widget_message_text" in cls.split():
                self._capturing = True
                self.found = True
                self._depth = 1

    def handle_startendtag(self, tag, attrs):
        if self._capturing and tag == "br":
            self._parts.append("\n")

    def handle_endtag(self, tag):
        if self._capturing and tag == "div":
            self._depth -= 1
            if self._depth <= 0:
                self._capturing = False

    def handle_data(self, data):
        if self._capturing:
            self._parts.append(data)

    def text(self):
        return "".join(self._parts)


def _telegram_get(url, retries=2):
    """جلب صفحة تيليجرام مع إعادة المحاولة عند الضغط المؤقت (429/5xx) أو انقطاع الشبكة."""
    last_err = None
    for attempt in range(retries + 1):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=25) as r:
                return r.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code == 404:
                return ""
            if e.code not in (429, 500, 502, 503, 504):
                break
            time.sleep(1.2 * (attempt + 1))
        except Exception as e:  # انقطاع مؤقت أو مهلة
            last_err = e
            time.sleep(0.8 * (attempt + 1))
    if last_err:
        raise last_err
    return ""


_JOIN_ONLY_RE = re.compile(
    r"You can view and join @[A-Za-z0-9_]+ right away\.?|Telegram:\s*Contact @[A-Za-z0-9_]+",
    re.I,
)


def _telegram_post_title(channel, post):
    """عنوان منشور واحد -> (الحالة, العنوان).

    الحالة:
      ok      تم العثور على عنوان
      empty   تم جلب الصفحة لكن لا يوجد نص/عنوان
      blocked القناة لا تتيح معاينة المنشورات للزوار
      error   فشل الاتصال

    نجرب أولًا صفحة المعاينة (embed) لأنها تعطي نص المنشور كاملًا بفواصل أسطره،
    ثم الصفحة العادية كبديل (منشورات قديمة/خدمية لا يظهر نصها في المعاينة).
    """
    link = f"https://t.me/{channel}/{post}"
    reached = False
    page = ""
    try:
        page = _telegram_get(f"{link}?embed=1&mode=tme")
        reached = True
    except Exception:
        pass
    if page:
        parser = _MessageTextParser()
        try:
            parser.feed(page)
        except Exception:
            pass
        if parser.found:
            title = extract_title(parser.text())
            if title:
                return "ok", title

    try:
        page = _telegram_get(link)
        reached = True
    except Exception:
        return ("empty", "") if reached else ("error", "")

    m = re.search(
        r'<meta[^>]+property=["\']og:description["\'][^>]+content=["\']([^"\']*)["\']',
        page,
    ) or re.search(
        r'<meta[^>]+content=["\']([^"\']*)["\'][^>]+property=["\']og:description["\']',
        page,
    )
    raw = html.unescape(m.group(1)) if m else ""
    if _JOIN_ONLY_RE.search(raw):
        return "blocked", ""
    title = extract_title(raw)
    return ("ok", title) if title else ("empty", "")


def fetch_telegram(first_link, last_link):
    """من لينك أول بوست لينك آخر بوست في قناة عامة.

    يرجع (entries, skipped, failed):
    - entries: [(العنوان, الرابط, ترتيب المنشور)]
    - skipped: عدد المنشورات التي لا تحتوي نصًا أو لا تتيح معاينتها
    - failed: [{"link": ..., "order": ...}] عناصر تعذّر جلبها (يمكن إعادة محاولتها فقط)
    """
    channel1, start = parse_telegram_link(first_link)
    channel2, end = parse_telegram_link(last_link)
    if channel1.lower() != channel2.lower():
        raise ValueError("يجب أن يكون رابط البداية ورابط النهاية من القناة نفسها.")
    if end < start:
        raise ValueError("يجب أن يكون رابط النهاية بعد رابط البداية.")
    total = end - start + 1
    if total > MAX_TELEGRAM_RANGE:
        raise ValueError(
            f"النطاق المحدد كبير جدًا. الحد الأقصى هو {MAX_TELEGRAM_RANGE} منشورًا في المرة الواحدة."
        )

    posts = list(range(start, end + 1))
    _set_progress(active=True, done=0, total=total, stage="telegram")
    results = {}
    done = 0
    errors = 0
    blocked = 0
    try:
        with ThreadPoolExecutor(max_workers=min(TELEGRAM_WORKERS, total)) as pool:
            futures = {
                pool.submit(_telegram_post_title, channel1, post): post for post in posts
            }
            for fut in futures:
                post = futures[fut]
                try:
                    state, title = fut.result()
                except Exception:
                    state, title = "error", ""
                if state == "error":
                    errors += 1
                elif state == "blocked":
                    blocked += 1
                results[post] = (state, title if state == "ok" else "")
                done += 1
                _set_progress(done=done)
    finally:
        _set_progress(active=False)

    if errors == total:
        raise RuntimeError(
            "تعذّر الاتصال بتيليجرام. تحقق من اتصالك بالإنترنت ثم أعد المحاولة."
        )
    if blocked and blocked >= total - errors:
        raise RuntimeError(
            "هذه القناة لا تتيح معاينة منشوراتها للزوار، لذلك لا يمكن جلب العناوين منها. "
            "جرّب قناة عامة تظهر منشوراتها عند فتح روابطها على t.me."
        )

    entries, skipped, failed = [], 0, []
    for post in posts:
        state, title = results.get(post, ("error", ""))
        title = (title or "").strip()
        link = f"https://t.me/{channel1}/{post}"
        if state == "ok" and title:
            entries.append((title, link, post))
        elif state == "error":
            failed.append({"link": link, "order": post})
        else:
            skipped += 1
    return entries, skipped, failed


def _validate_youtube_url(url):
    url = (url or "").strip().strip('"').strip("'")
    if not url:
        raise ValueError("يرجى إدخال رابط قائمة التشغيل على يوتيوب أولًا.")
    parsed = urlparse(url if re.match(r"https?://", url, re.I) else "https://" + url)
    host = (parsed.hostname or "").lower()
    if not (host == "youtu.be" or host == "youtube.com" or host.endswith(".youtube.com")):
        raise ValueError("يرجى إدخال رابط صحيح من يوتيوب (يبدأ بـ youtube.com أو youtu.be).")
    qs = parse_qs(parsed.query)
    list_id = (qs.get("list") or [""])[0]
    if not list_id:
        raise ValueError(
            "الرابط المدخل لا يحتوي على قائمة تشغيل. الصق رابط القائمة الذي يظهر فيه ‎list=‎ (مثل: https://youtube.com/playlist?list=...)."
        )
    return url, list_id


def fetch_youtube(playlist_url, lang="ar", playlistend=None):
    """لينك بلاي ليست يوتيوب -> (entries, skipped, failed).

    lang="ar" بتجبر يوتيوب يرجّع العناوين بالعربي، فنتجنب العناوين المترجمة/المدبلجة
    بلغات أجنبية (زي الإنجليزية). مرّر lang=None لعدم فرض أي لغة.
    الفيديوهات الخاصة/المحذوفة تُحسب ضمن skipped ولا يمكن إعادة محاولتها.
    """
    playlist_url, list_id = _validate_youtube_url(playlist_url)
    try:
        import yt_dlp
    except ImportError:
        raise RuntimeError(
            "وضع يوتيوب يتطلب مكتبة yt-dlp غير المثبتة على هذا الجهاز. "
            "يمكن تثبيتها بالأمر: pip install yt-dlp"
        )

    opts = {
        "quiet": True,
        "no_warnings": True,
        "extract_flat": True,
        "skip_download": True,
        "ignoreerrors": True,
        "socket_timeout": 30,
    }
    if lang:
        # القيمة لازم قائمة في واجهة بايثون: {"lang": ["ar"]}
        opts["extractor_args"] = {"youtube": {"lang": [lang]}}
    if playlistend:
        opts["playlistend"] = playlistend

    _set_progress(active=True, done=0, total=0, stage="youtube")
    try:
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(playlist_url, download=False)
    except Exception as e:
        raise RuntimeError(
            "تعذّر جلب قائمة التشغيل من يوتيوب. تأكد من صحة الرابط وأن القائمة عامة "
            "وأن اتصالك بالإنترنت يعمل، ثم أعد المحاولة."
        ) from e
    finally:
        _set_progress(active=False)

    if not info:
        raise RuntimeError(
            "تعذّر جلب قائمة التشغيل من يوتيوب. تأكد من أن القائمة عامة وليست خاصة، وأن الرابط صحيح."
        )

    playlist_id = info.get("id") or list_id

    entries, skipped = [], 0
    for idx, e in enumerate(info.get("entries") or [], start=1):
        if not e:
            skipped += 1
            continue
        title = (e.get("title") or "").strip()
        vid = e.get("id") or ""
        if not title or not vid:
            skipped += 1  # فيديو خاص/مش متاح من غير عنوان
            continue
        pos = e.get("playlist_index") or idx
        link = f"https://youtube.com/watch?index={pos}&list={playlist_id}&v={vid}"
        entries.append((title, link, pos))
    return entries, skipped, []


# ------------------------- الروابط المختارة (متفرقة) -------------------------

MAX_CUSTOM_LINKS = 300

_TG_LINK_RE = re.compile(
    r"^(?:https?://)?(?:t\.me|telegram\.me|telegram\.dog)/(?:s/)?([A-Za-z][A-Za-z0-9_]*)/(\d+)(?:[/?#].*)?$",
    re.I,
)
_YT_ID_RE = re.compile(r"^[A-Za-z0-9_-]{11}$")


def _youtube_video_id(url):
    """يرجع معرّف فيديو يوتيوب من روابط watch / youtu.be / shorts / embed / live."""
    parsed = urlparse(url)
    host = (parsed.hostname or "").lower()
    path = parsed.path or ""
    if host == "youtu.be":
        vid = path.strip("/").split("/")[0]
        return vid if _YT_ID_RE.match(vid) else ""
    qs = parse_qs(parsed.query)
    vid = (qs.get("v") or [""])[0]
    if vid and _YT_ID_RE.match(vid):
        return vid
    m = re.match(r"^/(?:shorts|embed|live|v)/([A-Za-z0-9_-]{11})(?:[/?#]|$)", path)
    return m.group(1) if m else ""


def _classify_link(raw):
    """يحوّل سطرًا واحدًا إلى عنصر: ('tg', channel, post, link) أو ('yt', video_id, url, link)."""
    s = (raw or "").strip().strip("<>").strip()
    if not s:
        raise ValueError("سطر فارغ")
    m = _TG_LINK_RE.match(s)
    if m:
        channel, post = m.group(1), int(m.group(2))
        return ("tg", channel, post, f"https://t.me/{channel}/{post}")

    candidate = s if re.match(r"https?://", s, re.I) else "https://" + s
    try:
        parsed = urlparse(candidate)
    except Exception:
        raise ValueError("ليس رابطًا صحيحًا")
    host = (parsed.hostname or "").lower()
    if host == "youtu.be" or host == "youtube.com" or host.endswith(".youtube.com"):
        qs = parse_qs(parsed.query)
        if (qs.get("list") or [""])[0] and not (qs.get("v") or [""])[0]:
            raise ValueError("روابط قوائم التشغيل غير مدعومة هنا؛ استخدم وضع «يوتيوب».")
        vid = _youtube_video_id(candidate)
        if not vid:
            raise ValueError("رابط يوتيوب غير مكتمل")
        return ("yt", vid, candidate, f"https://www.youtube.com/watch?v={vid}")

    raise ValueError("ليس رابط منشور تيليجرام عام أو فيديو يوتيوب")


def parse_custom_links(text):
    """نص فيه رابط في كل سطر -> قائمة عناصر بالترتيب مع إزالة التكرار."""
    lines = [ln.strip() for ln in re.split(r"[\r\n]+", text or "") if ln.strip()]
    if not lines:
        raise ValueError("يرجى لصق رابط واحد على الأقل (رابط في كل سطر).")

    items, seen, errors = [], set(), []
    for i, line in enumerate(lines, start=1):
        try:
            item = _classify_link(line)
        except ValueError as e:
            errors.append(f"السطر {i}: {e}")
            continue
        key = ("tg", item[1].lower(), item[2]) if item[0] == "tg" else ("yt", item[1])
        if key in seen:
            continue
        seen.add(key)
        items.append(item)

    if errors:
        shown = "\n".join("• " + e for e in errors[:6])
        more = f"\n• و{len(errors) - 6} أسطر أخرى غير صالحة" if len(errors) > 6 else ""
        raise ValueError(
            "تعذّر قبول بعض الروابط. ضع رابطًا واحدًا في كل سطر (منشور تيليجرام عام أو فيديو يوتيوب):\n"
            + shown + more
        )
    if len(items) > MAX_CUSTOM_LINKS:
        raise ValueError(
            f"عدد الروابط كبير جدًا. الحد الأقصى {MAX_CUSTOM_LINKS} رابطًا في المرة الواحدة."
        )
    return items


def _youtube_video_title(url):
    """عنوان فيديو يوتيوب واحد -> (الحالة, العنوان)."""
    try:
        import yt_dlp
    except ImportError:
        raise RuntimeError(
            "وضع يوتيوب يتطلب مكتبة yt-dlp غير المثبتة على هذا الجهاز. "
            "يمكن تثبيتها بالأمر: pip install yt-dlp"
        )
    opts = {
        "quiet": True,
        "no_warnings": True,
        "skip_download": True,
        "extract_flat": True,
        "noplaylist": True,
        "socket_timeout": 15,
        "retries": 1,
        "extractor_retries": 1,
        "fragment_retries": 0,
    }
    try:
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False)
    except Exception:
        return "error", ""
    if not info or info.get("_type") == "playlist":
        return "empty", ""
    title = (info.get("title") or "").strip()
    return ("ok", title) if title else ("empty", "")


def fetch_links(text):
    """روابط مختارة (منشورات تيليجرام متفرقة / فيديوهات يوتيوب) -> (entries, skipped, failed)."""
    items = parse_custom_links(text)
    total = len(items)
    _set_progress(active=True, done=0, total=total, stage="links")
    results = {}
    done = errors = blocked = 0
    pool = ThreadPoolExecutor(max_workers=min(TELEGRAM_WORKERS, total))
    try:
        submitted = []
        for idx, item in enumerate(items):
            if item[0] == "tg":
                fut = pool.submit(_telegram_post_title, item[1], item[2])
                limit = 40.0
            else:
                fut = pool.submit(_youtube_video_title, item[2])
                limit = 25.0
            submitted.append((idx, fut, time.time() + limit))
        for idx, fut, deadline in submitted:
            try:
                state, title = fut.result(timeout=max(0.05, deadline - time.time()))
            except TimeoutError:
                state, title = "error", ""  # رابط بطيء/معلّق: نتخطاه بدل تعليق القائمة
            except Exception:
                state, title = "error", ""
            if state == "error":
                errors += 1
            elif state == "blocked":
                blocked += 1
            results[idx] = (state, title if state == "ok" else "")
            done += 1
            _set_progress(done=done)
    finally:
        # لا ننتظر الخيوط المعلّقة حتى لا يتأخر رد الواجهة
        pool.shutdown(wait=False, cancel_futures=True)
        _set_progress(active=False)

    if errors == total:
        raise RuntimeError(
            "تعذّر جلب عناوين الروابط. تأكد من صحة الروابط واتصال الإنترنت، ثم أعد المحاولة."
        )
    if blocked and blocked >= total - errors:
        raise RuntimeError(
            "إحدى قنوات تيليجرام لا تتيح معاينة منشوراتها للزوار، لذلك لا يمكن جلب عناوين منشوراتها. "
            "جرّب روابط من قناة عامة تظهر منشوراتها عند فتحها على t.me."
        )

    entries, failed, skipped = [], [], 0
    for idx, item in enumerate(items):
        state, title = results.get(idx, ("error", ""))
        title = (title or "").strip()
        if state == "ok" and title:
            entries.append((title, item[3], idx))
        elif state == "error":
            failed.append({"link": item[3], "order": idx})
        else:
            skipped += 1
    return entries, skipped, failed


# ------------------------- صفحة البرنامج (واجهة) -------------------------

PAGE = r"""<!doctype html>
<html lang="ar" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>فهرسة — Link Indexing</title>
<meta name="description" content="فهرسة — حوّل قائمة تشغيل يوتيوب أو منشورات تيليجرام، متتالية أو مختارة، إلى قائمة مرقّمة، رابط كل درس فيها داخل عنوانه.">
<link rel="icon" type="image/png" href="data:image/png;base64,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">
<meta name="theme-color" content="#070b22">
<script>try{var _t=localStorage.getItem('fahrasa-theme');if(_t==='light'||_t==='dark')document.documentElement.dataset.theme=_t;}catch(e){}</script>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Cairo:wght@600;700;800;900&family=IBM+Plex+Sans+Arabic:wght@400;500;600;700&display=swap" rel="stylesheet">
<style>
  *{box-sizing:border-box}
  :root{
    color-scheme:dark;
    --bg-1:#070b22; --bg-2:#0a1130; --bg-3:#060a1c;
    --glow-1:rgba(40,104,255,.30); --glow-2:rgba(255,74,62,.15); --glow-3:rgba(247,185,62,.07);
    --noise-op:.22;
    --text:#eef2ff; --heading:#ffffff; --muted:#a7b4d8; --muted-2:#8d9bc4; --faint:#7584b0;
    --step-text:#c3cdea;
    --panel-1:rgba(22,33,78,.92); --panel-2:rgba(13,21,52,.94);
    --panel-border:rgba(126,148,220,.17); --panel-shadow:0 26px 60px rgba(2,6,20,.55);
    --panel-inset:rgba(255,255,255,.045);
    --field-bg:rgba(6,10,30,.62); --field-bg-focus:rgba(6,10,30,.84);
    --field-border:rgba(126,148,220,.24); --field-border-hover:rgba(126,148,220,.4);
    --field-text:#f2f5ff;
    --surface:rgba(6,10,30,.55); --surface-2:rgba(6,10,30,.42); --surface-3:rgba(6,10,30,.35);
    --surface-4:rgba(6,10,30,.66);
    --line:rgba(126,148,220,.17); --line-strong:rgba(126,148,220,.30);
    --row-hover:rgba(255,255,255,.05); --row-active:rgba(247,185,62,.10);
    --gold:#f7b93e; --gold-2:#ffd766; --gold-3:#f5b12a; --gold-4:#ea9d12; --gold-5:#f2a91e;
    --gold-text:#ffd578; --gold-soft:rgba(247,185,62,.12); --gold-border:rgba(247,185,62,.32);
    --num:#e9b04a; --btn-ink:#1d1403; --btn-ink-2:#201503;
    --link:#7cc4ff; --link-hover:#a9d9ff;
    --blue-1:#2ea7f2; --blue-2:#1b82d2; --blue-shadow:rgba(42,171,238,.30);
    --ok-bg:rgba(61,220,151,.10); --ok-text:#8ff0c4; --ok-border:rgba(61,220,151,.30);
    --err-bg:rgba(255,75,62,.10); --err-text:#ffb3ab; --err-border:rgba(255,75,62,.32);
    --info-bg:rgba(56,168,245,.10); --info-text:#a6d6ff; --info-border:rgba(56,168,245,.30);
    --warn-bg:rgba(247,185,62,.10); --warn-text:#ffd578; --warn-border:rgba(247,185,62,.32);
    --plain-bg:rgba(4,7,22,.8); --plain-text:#cfd8f5;
    --scroll-track:rgba(6,10,30,.4); --scroll-thumb:#2c3b70; --scroll-thumb-hover:#3d5093;
    --sec-bg:rgba(255,255,255,.04); --sec-bg-hover:rgba(255,255,255,.09);
    --sec-text:#dbe3ff; --sec-border:rgba(126,148,220,.30);
    --seg-text:#a9b6da; --seg-hover-bg:rgba(255,255,255,.05);
    --footer:#7483ad; --logo-bg:#070b22;
    --brand-en-bg:rgba(247,185,62,.10);
    --step-bg:rgba(255,255,255,.03);
    --kbd-bg:rgba(29,20,3,.10); --kbd-border:rgba(29,20,3,.20);
    --toast-bg:rgba(13,21,52,.97); --toast-text:#eef2ff; --toast-border:rgba(126,148,220,.30);
    --shadow-btn:0 12px 26px rgba(242,169,30,.30); --shadow-btn-hover:0 16px 30px rgba(242,169,30,.36);
    --logo-shadow:0 14px 34px rgba(2,6,22,.6), 0 0 36px rgba(247,185,62,.15);
    --focus:#f7b93e;
    --del-hover-bg:rgba(255,75,62,.14); --del-hover-text:#ff9b90;
    --theme-btn-shadow:0 8px 22px rgba(2,6,20,.18);
    --tg-chat-bg:#0e1621; --tg-dot:rgba(255,255,255,.055);
    --tg-bubble-bg:#2b5278; --tg-text:#ffffff; --tg-link:#8fd0ff; --tg-meta:rgba(255,255,255,.62);
  }
  html[data-theme="light"]{
    color-scheme:light;
    --bg-1:#f7f4ee; --bg-2:#eff1f6; --bg-3:#f4f1ea;
    --glow-1:rgba(56,132,255,.13); --glow-2:rgba(255,120,90,.08); --glow-3:rgba(247,185,62,.22);
    --noise-op:.05;
    --text:#16203f; --heading:#0b1433; --muted:#4d5a7c; --muted-2:#5a6788; --faint:#8792ac;
    --step-text:#33406a;
    --panel-1:#ffffff; --panel-2:#fbfaf7;
    --panel-border:rgba(20,35,80,.12); --panel-shadow:0 18px 44px rgba(20,35,80,.10);
    --panel-inset:rgba(255,255,255,.9);
    --field-bg:#ffffff; --field-bg-focus:#ffffff;
    --field-border:rgba(20,35,80,.18); --field-border-hover:rgba(20,35,80,.32);
    --field-text:#16203f;
    --surface:#fbf9f4; --surface-2:#fbf9f4; --surface-3:#fbf9f4; --surface-4:#f0ede5;
    --line:rgba(20,35,80,.11); --line-strong:rgba(20,35,80,.22);
    --row-hover:rgba(20,35,80,.045); --row-active:rgba(217,154,26,.13);
    --gold:#d99a1a; --gold-2:#f0b53a; --gold-3:#e0a01e; --gold-4:#c2860c; --gold-5:#d99a1a;
    --gold-text:#8a5a05; --gold-soft:rgba(217,154,26,.12); --gold-border:rgba(217,154,26,.40);
    --num:#a86a08; --btn-ink:#1d1403; --btn-ink-2:#201503;
    --link:#0b63b8; --link-hover:#084a8a;
    --blue-1:#1b86d6; --blue-2:#0f6cb5; --blue-shadow:rgba(15,108,181,.24);
    --ok-bg:#e9f8f0; --ok-text:#0c6b44; --ok-border:#a5e0c4;
    --err-bg:#fdecea; --err-text:#9b1c13; --err-border:#f2b3ad;
    --info-bg:#e8f3fd; --info-text:#0a4f8a; --info-border:#a6d1f3;
    --warn-bg:#fdf4e3; --warn-text:#7a4d00; --warn-border:#efd397;
    --plain-bg:#fbfaf6; --plain-text:#25304f;
    --scroll-track:#efece4; --scroll-thumb:#cdc6b6; --scroll-thumb-hover:#b5ad99;
    --sec-bg:#ffffff; --sec-bg-hover:#f6f3ec; --sec-text:#1d2a52; --sec-border:rgba(20,35,80,.22);
    --seg-text:#4d5a7c; --seg-hover-bg:rgba(20,35,80,.05);
    --footer:#6b7692; --logo-bg:#070b22;
    --brand-en-bg:rgba(217,154,26,.10);
    --step-bg:#fbf9f4;
    --kbd-bg:rgba(29,20,3,.10); --kbd-border:rgba(29,20,3,.20);
    --toast-bg:#ffffff; --toast-text:#16203f; --toast-border:rgba(20,35,80,.16);
    --shadow-btn:0 10px 22px rgba(217,154,26,.26); --shadow-btn-hover:0 14px 28px rgba(217,154,26,.32);
    --logo-shadow:0 12px 28px rgba(2,6,22,.35), 0 0 30px rgba(247,185,62,.18);
    --focus:#b8790a;
    --del-hover-bg:#fdecea; --del-hover-text:#b3261c;
    --theme-btn-shadow:0 8px 22px rgba(20,35,80,.10);
    --tg-chat-bg:#dfe8ee; --tg-dot:rgba(20,35,80,.06);
    --tg-bubble-bg:#effdde; --tg-text:#0f1720; --tg-link:#168acd; --tg-meta:rgba(15,23,32,.52);
  }
  html{scroll-behavior:smooth}
  body{
    margin:0;min-height:100vh;color:var(--text);
    font-family:"IBM Plex Sans Arabic","Cairo","Segoe UI",Tahoma,sans-serif;
    background:var(--bg-3);padding:30px 18px 22px;position:relative;overflow-x:hidden;
    transition:background-color .25s ease, color .25s ease;
  }
  body::before{
    content:"";position:fixed;inset:0;z-index:-2;pointer-events:none;
    background:
      radial-gradient(900px 520px at 86% -10%, var(--glow-1), transparent 62%),
      radial-gradient(820px 480px at 4% 106%, var(--glow-2), transparent 60%),
      radial-gradient(720px 420px at 52% 42%, var(--glow-3), transparent 66%),
      linear-gradient(180deg,var(--bg-1) 0%,var(--bg-2) 55%,var(--bg-3) 100%);
  }
  body::after{
    content:"";position:fixed;inset:0;z-index:-1;pointer-events:none;opacity:var(--noise-op);mix-blend-mode:overlay;
    background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='160' height='160'%3E%3Cfilter id='n'%3E%3CfeTurbulence type='fractalNoise' baseFrequency='.9' numOctaves='2' stitchTiles='stitch'/%3E%3C/filter%3E%3Crect width='100%25' height='100%25' filter='url(%23n)' opacity='.55'/%3E%3C/svg%3E");
  }
  body.dragging-row{user-select:none;-webkit-user-select:none;cursor:grabbing}
  .wrap{max-width:1120px;margin:0 auto;position:relative}
  .app-header{display:flex;gap:18px;align-items:center;margin-bottom:22px}
  .brand-logo{
    flex:0 0 auto;width:92px;height:74px;border-radius:20px;padding:2px;
    background:linear-gradient(140deg,rgba(255,213,120,.8),rgba(242,169,30,.28) 45%,rgba(56,168,245,.5));
    box-shadow:var(--logo-shadow);
  }
  .brand-logo img{display:block;width:100%;height:100%;object-fit:cover;border-radius:18px;background:var(--logo-bg)}
  .brand-copy{min-width:0}
  .brand-line{display:flex;align-items:center;gap:12px;flex-wrap:wrap;margin:0 0 7px}
  h1{font-family:"Cairo",sans-serif;font-size:34px;font-weight:900;line-height:1.25;margin:0;color:var(--heading)}
  .brand-en{
    font-family:"Cairo",sans-serif;font-size:12px;font-weight:700;letter-spacing:.16em;text-transform:uppercase;
    color:var(--gold-text);background:var(--brand-en-bg);border:1px solid var(--gold-border);
    padding:5px 12px 4px;border-radius:999px;direction:ltr;line-height:1.4;white-space:nowrap;
    box-shadow:inset 0 1px 0 rgba(255,255,255,.06);
  }
  .subtitle{margin:0;font-size:15.5px;line-height:1.95;color:var(--muted);max-width:740px}
  .theme-btn{
    flex:0 0 auto;margin-inline-start:auto;align-self:flex-start;
    width:44px;height:44px;border-radius:14px;display:grid;place-items:center;cursor:pointer;
    background:var(--panel-2);border:1px solid var(--panel-border);color:var(--muted);
    box-shadow:var(--theme-btn-shadow);
    transition:background .16s,border-color .16s,color .16s,transform .16s;
  }
  .theme-btn:hover{color:var(--gold-text);border-color:var(--gold-border);transform:translateY(-1px)}
  .theme-btn svg{width:20px;height:20px}
  .theme-btn .icon-moon{display:none}
  html[data-theme="light"] .theme-btn .icon-sun{display:none}
  html[data-theme="light"] .theme-btn .icon-moon{display:block}
  .layout{display:grid;grid-template-columns:400px 1fr;gap:18px;align-items:start}
  @media (max-width:920px){
    .layout{grid-template-columns:1fr}
    .app-header{gap:14px;align-items:flex-start}
    h1{font-size:28px}
    .brand-logo{width:76px;height:62px;border-radius:17px}
    .brand-logo img{border-radius:15px}
    .brand-en{font-size:11px;padding:4px 10px 3px}
    .theme-btn{width:40px;height:40px;border-radius:12px}
  }
  .panel{
    background:linear-gradient(180deg,var(--panel-1),var(--panel-2));
    border:1px solid var(--panel-border);border-radius:20px;padding:24px;
    box-shadow:var(--panel-shadow), inset 0 1px 0 var(--panel-inset);
    transition:background .25s ease, border-color .25s ease, box-shadow .25s ease;
  }
  .panel h2{font-family:"Cairo",sans-serif;font-size:19px;font-weight:700;margin:0 0 16px;color:var(--heading)}
  label.fld{display:block;font-weight:600;font-size:14.5px;margin:18px 0 8px;color:var(--muted)}
  label.fld:first-of-type{margin-top:0}
  input[type=text],textarea{
    width:100%;border:1.5px solid var(--field-border);border-radius:12px;padding:12px 13px;font-size:15px;
    font-family:inherit;background:var(--field-bg);color:var(--field-text);
    transition:border-color .16s, box-shadow .16s, background .16s;
  }
  input[type=text]:hover,textarea:hover{border-color:var(--field-border-hover)}
  input[type=text]:focus,textarea:focus{outline:none;border-color:var(--gold);background:var(--field-bg-focus);box-shadow:0 0 0 3px var(--gold-soft)}
  input::placeholder,textarea::placeholder{color:var(--faint)}
  .hint{color:var(--muted-2);font-size:13px;line-height:1.9;margin:9px 0 0}
  .segmented{display:flex;background:var(--surface-4);border:1px solid var(--line);border-radius:14px;padding:4px;gap:4px}
  .segmented .seg{
    flex:1;border:0;background:transparent;color:var(--seg-text);font-family:inherit;font-weight:600;font-size:15px;
    padding:10px 8px;border-radius:10px;cursor:pointer;line-height:1.5;
    transition:background .16s,color .16s,box-shadow .16s,opacity .16s;
  }
  .segmented .seg:hover:not(.active):not(:disabled){color:var(--heading);background:var(--seg-hover-bg)}
  .segmented .seg.active{
    background:linear-gradient(180deg,var(--gold-2),var(--gold-5));color:var(--btn-ink-2);font-weight:700;
    box-shadow:0 6px 18px rgba(242,169,30,.28), inset 0 1px 0 rgba(255,255,255,.4);
  }
  .segmented .seg:disabled{opacity:.4;cursor:not-allowed}
  .segmented.small .seg{font-size:13.5px;padding:8px 6px}
  #links-input{min-height:122px;resize:vertical;direction:ltr;text-align:left;line-height:1.85;font-size:13.5px;font-family:Consolas,"Courier New",monospace;padding:11px 12px}
  @media (max-width:400px){ .segmented .seg{font-size:14px;padding:10px 4px} }
  button.create{
    width:100%;margin-top:22px;border:0;border-radius:13px;padding:14px;cursor:pointer;
    font-family:"Cairo",sans-serif;font-size:18px;font-weight:800;color:var(--btn-ink);
    background:linear-gradient(180deg,var(--gold-2) 0%,var(--gold-3) 55%,var(--gold-4) 100%);
    box-shadow:var(--shadow-btn), inset 0 1px 0 rgba(255,255,255,.45);
    display:flex;align-items:center;justify-content:center;gap:10px;
    transition:filter .16s, transform .16s, box-shadow .16s;
  }
  button.create:hover:not(:disabled){filter:brightness(1.06);transform:translateY(-1px);box-shadow:var(--shadow-btn-hover), inset 0 1px 0 rgba(255,255,255,.45)}
  button.create:active:not(:disabled){transform:translateY(0)}
  button.create:disabled{opacity:.6;cursor:not-allowed;transform:none;filter:saturate(.75)}
  button.create.loading{cursor:wait;opacity:.78}
  .spinner{width:18px;height:18px;border:2.5px solid rgba(29,20,3,.25);border-top-color:var(--btn-ink);border-radius:50%;animation:spin .7s linear infinite;display:none;flex:0 0 auto}
  button.create.loading .spinner{display:block}
  @keyframes spin{to{transform:rotate(360deg)}}
  .kbd{
    font-family:Consolas,"Courier New",monospace;font-size:11px;font-weight:600;line-height:1.4;
    padding:2px 7px;border-radius:7px;background:var(--kbd-bg);border:1px solid var(--kbd-border);
    color:inherit;opacity:.72;direction:ltr;white-space:nowrap;flex:0 0 auto;
  }
  #copy-rich .kbd{background:rgba(255,255,255,.16);border-color:rgba(255,255,255,.30);color:#fff}
  @media (max-width:600px){ .kbd{display:none} }
  .status{margin-top:14px;border-radius:12px;padding:11px 14px;font-size:14px;line-height:1.85;display:none;overflow-wrap:anywhere;white-space:pre-line}
  .go-hint{margin:10px 0 0;font-size:13px;line-height:1.8;color:var(--muted-2);text-align:center}
  .go-hint.err{color:var(--err-text);font-weight:600}
  .field-feedback{
    margin-top:9px;border-radius:11px;padding:9px 11px;font-size:13px;line-height:1.8;
    background:var(--err-bg);border:1px solid var(--err-border);color:var(--err-text);
  }
  .links-summary{font-weight:600}
  .links-errors{list-style:none;margin:5px 0 0;padding:0;display:grid;gap:2px}
  .links-errors li{font-size:12.5px;line-height:1.8;overflow-wrap:anywhere}
  .links-errors li b{font-weight:700}
  textarea.invalid{border-color:var(--err-border);box-shadow:0 0 0 3px var(--err-bg)}
  .status.show{display:block}
  .status.info{background:var(--info-bg);color:var(--info-text);border:1px solid var(--info-border)}
  .status.ok{background:var(--ok-bg);color:var(--ok-text);border:1px solid var(--ok-border)}
  .status.error{background:var(--err-bg);color:var(--err-text);border:1px solid var(--err-border)}
  .result-head{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:14px}
  .view-tabs{flex:0 0 auto;margin-inline-start:auto;width:auto}
  .view-tabs .seg{flex:0 0 auto;min-width:0;white-space:nowrap;padding:8px 13px}
  @media (max-width:560px){
    .view-tabs{flex:1 1 100%;margin-inline-start:0;width:100%}
    .view-tabs .seg{flex:1 1 0;padding:8px 6px}
  }
  .result-head h2{margin:0}
  .badge-count{background:var(--gold-soft);color:var(--gold-text);border:1px solid var(--gold-border);border-radius:999px;padding:3px 12px;font-size:13px;font-weight:600;white-space:nowrap}
  .empty{
    border:1.5px dashed var(--line-strong);border-radius:16px;padding:26px 22px;text-align:center;color:var(--muted-2);
    font-size:15px;line-height:1.95;background:var(--surface-3);
  }
  .empty-title{font-family:"Cairo",sans-serif;font-weight:700;font-size:17px;color:var(--heading);margin-bottom:16px}
  .steps{display:grid;gap:10px;max-width:400px;margin:0 auto;text-align:start}
  .step{display:flex;align-items:center;gap:11px;background:var(--step-bg);border:1px solid var(--line);border-radius:12px;padding:10px 12px;font-size:14px;line-height:1.7;color:var(--step-text)}
  .step-num{flex:0 0 26px;width:26px;height:26px;border-radius:50%;display:grid;place-items:center;font-family:"Cairo",sans-serif;font-weight:800;font-size:13px;color:var(--btn-ink-2);background:linear-gradient(180deg,var(--gold-2),var(--gold-5));box-shadow:0 4px 10px rgba(242,169,30,.25)}
  .toolbar{
    display:flex;flex-wrap:wrap;align-items:center;gap:10px 18px;
    background:var(--surface-2);border:1px solid var(--line);border-radius:13px;
    padding:9px 12px;margin-bottom:8px;
    transition:background .25s ease, border-color .25s ease;
  }
  .tool-group{display:flex;align-items:center;gap:8px}
  .tool-label{font-size:12.5px;font-weight:600;color:var(--muted-2);white-space:nowrap}
  .toolbar .segmented{background:var(--surface-4);padding:3px;border-radius:11px;gap:2px}
  .toolbar .segmented .seg{font-size:13px;padding:6px 10px;min-width:38px;border-radius:8px;font-variant-numeric:tabular-nums;flex:0 0 auto}
  #sep-seg{transition:opacity .16s}
  .edit-hint{margin:0 0 10px;font-size:12.5px;line-height:1.8;color:var(--muted-2)}
  .edit-hint .grip{display:inline-block;direction:ltr;letter-spacing:-2px;color:var(--faint)}
  .num-custom{
    background:var(--surface-2);border:1px solid var(--line);border-radius:13px;
    padding:10px 12px;margin-bottom:8px;display:grid;gap:9px;
    transition:background .25s ease, border-color .25s ease;
  }
  .num-custom-row,.num-emoji-row,.num-presets-row{display:flex;align-items:center;gap:8px 9px;flex-wrap:wrap}
  .num-custom-label{font-size:12.5px;font-weight:600;color:var(--muted-2);white-space:nowrap}
  .num-custom-row .num-custom-input{
    flex:1 1 220px;width:auto;min-width:0;padding:8px 11px;font-size:14px;border-radius:10px;line-height:1.6;
  }
  .num-emoji{display:flex;flex-wrap:wrap;gap:5px}
  .emoji-btn{
    width:34px;height:34px;border-radius:9px;border:1px solid var(--sec-border);background:var(--sec-bg);
    font-size:17px;line-height:1;cursor:pointer;display:grid;place-items:center;padding:0;font-family:inherit;
    transition:background .14s,border-color .14s,transform .14s;
  }
  .emoji-btn:hover{background:var(--sec-bg-hover);border-color:var(--gold-border);transform:translateY(-1px)}
  .chip-btn.preset{padding:5px 11px;font-size:12.5px}
  .chip-btn.preset.active{border-color:var(--gold-border);color:var(--gold-text);background:var(--gold-soft);transform:none}
  .num-custom-example{margin:0;font-size:13px;color:var(--muted-2);line-height:1.8;overflow-wrap:anywhere}
  .num-custom-example b{color:var(--text);font-weight:700}
  .num-custom-hint{margin:0;font-size:12px;line-height:1.95;color:var(--muted-2)}
  .num-custom-hint code{
    font-family:inherit;background:var(--surface-4);border:1px solid var(--line);border-radius:6px;
    padding:0 5px;color:var(--gold-text);direction:ltr;display:inline-block;font-weight:600;
  }
  #result-body.custom-num .preview .lesson-num{max-width:42%;overflow:hidden;text-overflow:ellipsis}
  #result-body.custom-num .tg-num{white-space:pre-wrap;overflow-wrap:anywhere}
  .preview{
    border:1px solid var(--line);border-radius:14px;background:var(--surface);padding:8px 8px 8px 10px;
    max-height:440px;overflow:auto;line-height:2;font-size:15.5px;
    transition:background .25s ease, border-color .25s ease;
  }
  .preview .lesson-list{display:grid;gap:2px}
  .preview .lesson-row{
    display:flex;align-items:flex-start;gap:5px;line-height:1.9;border-radius:10px;
    padding:3px 2px;position:relative;
    transition:background .14s ease, box-shadow .14s ease;
  }
  .preview .lesson-row:hover{background:var(--row-hover)}
  .preview .lesson-row.dragging{
    background:var(--row-active);
    box-shadow:0 10px 26px rgba(2,6,20,.28), inset 0 0 0 1px var(--gold-border);
    z-index:2;
  }
  .drag-handle{
    flex:0 0 auto;width:26px;height:30px;margin-top:1px;display:grid;place-items:center;
    border:0;background:transparent;color:var(--faint);border-radius:8px;cursor:grab;
    touch-action:none;opacity:.4;padding:0;
    transition:opacity .14s,color .14s,background .14s;
  }
  .lesson-row:hover .drag-handle,.drag-handle:focus-visible{opacity:1}
  .drag-handle:hover{color:var(--gold-text);background:var(--row-hover)}
  .drag-handle:active{cursor:grabbing}
  .drag-handle svg{width:16px;height:16px}
  .preview .lesson-num{
    flex:0 0 auto;min-width:2.2em;text-align:right;color:var(--num);font-weight:700;font-size:14px;
    font-variant-numeric:tabular-nums;direction:ltr;user-select:none;margin-top:3px;white-space:pre;
  }
  .lesson-title{
    flex:1 1 auto;min-width:0;overflow-wrap:anywhere;white-space:pre-wrap;
    padding:1px 6px;margin:-1px -6px;border-radius:7px;outline:none;cursor:text;
    border:1.5px solid transparent;color:var(--text);
    transition:background .14s, border-color .14s, box-shadow .14s;
  }
  .lesson-title:hover{background:var(--row-hover);border-color:var(--line)}
  .lesson-title:focus{background:var(--field-bg-focus);border-color:var(--gold);box-shadow:0 0 0 3px var(--gold-soft)}
  .row-actions{flex:0 0 auto;display:flex;align-items:center;gap:2px;margin-top:2px;opacity:0;transition:opacity .14s}
  .lesson-row:hover .row-actions,.lesson-row:focus-within .row-actions{opacity:1}
  .row-btn{
    width:28px;height:28px;border-radius:8px;display:grid;place-items:center;cursor:pointer;
    border:0;background:transparent;color:var(--faint);text-decoration:none;padding:0;
    transition:background .14s,color .14s;
  }
  .row-btn svg{width:15px;height:15px}
  .row-btn:hover{background:var(--row-hover);color:var(--link)}
  .row-btn.del:hover{background:var(--del-hover-bg);color:var(--del-hover-text)}
  @media (hover:none){
    .row-actions{opacity:1}
    .drag-handle{opacity:.75}
  }
  .preview-empty{padding:26px 12px;text-align:center;color:var(--muted-2);font-size:14px;line-height:1.9}
  #result-body.tg-mode .edit-hint,#result-body.tg-mode #preview{display:none}
  .tg-chat{
    border:1px solid var(--line);border-radius:14px;padding:16px 14px;max-height:440px;overflow:auto;
    background-color:var(--tg-chat-bg);
    background-image:radial-gradient(var(--tg-dot) 1px, transparent 1.3px);
    background-size:18px 18px;
    transition:background-color .25s ease, border-color .25s ease;
  }
  .tg-bubble{
    background:var(--tg-bubble-bg);color:var(--tg-text);
    border-radius:16px;border-end-start-radius:4px;
    padding:9px 13px 6px;width:fit-content;max-width:100%;min-width:min(100%, 260px);
    box-shadow:0 1px 2px rgba(0,0,0,.14);
  }
  .tg-lines{display:grid;gap:1px;font-size:15px;line-height:1.85}
  .tg-line{overflow-wrap:anywhere;color:var(--tg-text)}
  .tg-num{color:var(--tg-text);font-variant-numeric:tabular-nums;white-space:pre}
  .tg-link{color:var(--tg-link);font-weight:600}
  .tg-meta{display:flex;justify-content:flex-end;align-items:center;gap:4px;font-size:11px;color:var(--tg-meta);margin-top:5px;font-variant-numeric:tabular-nums}
  .tg-meta svg{width:15px;height:15px;flex:0 0 15px}
  .tg-note{margin:9px 0 0;font-size:12.5px;line-height:1.8;color:var(--muted-2)}
  .failed-box{
    margin-top:12px;border:1px solid var(--warn-border);background:var(--warn-bg);
    border-radius:13px;padding:11px 13px;
  }
  .failed-head{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
  .failed-title{font-size:14px;font-weight:600;color:var(--warn-text);line-height:1.7}
  .failed-title b{font-weight:800}
  .retry-btn{
    margin-inline-start:auto;border:0;border-radius:10px;padding:8px 13px;cursor:pointer;
    font-family:"Cairo",sans-serif;font-size:13.5px;font-weight:700;color:var(--btn-ink);
    background:linear-gradient(180deg,var(--gold-2) 0%,var(--gold-3) 55%,var(--gold-4) 100%);
    box-shadow:0 6px 16px rgba(242,169,30,.24), inset 0 1px 0 rgba(255,255,255,.4);
    display:inline-flex;align-items:center;gap:7px;
    transition:filter .16s, transform .16s;
  }
  .retry-btn:hover:not(:disabled){filter:brightness(1.05);transform:translateY(-1px)}
  .retry-btn:active:not(:disabled){transform:translateY(0)}
  .retry-btn:disabled{opacity:.72;cursor:wait}
  .retry-btn .spinner{display:none;width:14px;height:14px;border-width:2px}
  .retry-btn.loading .spinner{display:block}
  @media (max-width:560px){
    .retry-btn{margin-inline-start:0;width:100%;justify-content:center}
  }
  .failed-list{
    list-style:none;margin:8px 0 0;padding:0;max-height:104px;overflow:auto;
    direction:ltr;text-align:left;font-size:12px;line-height:1.9;color:var(--muted-2);
    font-family:Consolas,"Courier New",monospace;
  }
  .failed-list li{padding:1px 2px;border-radius:6px;overflow-wrap:anywhere}
  .failed-box .hint{margin-top:7px}
  .copy-src{position:fixed;left:-10000px;top:0;width:1px;height:1px;overflow:hidden;opacity:0;pointer-events:none}
  details.plain-box{margin-top:14px;border:1px solid var(--line);border-radius:14px;padding:10px 14px;background:var(--surface-2)}
  details.plain-box summary{cursor:pointer;font-weight:600;font-size:14.5px;color:var(--muted);padding:4px 0}
  details.plain-box summary:hover{color:var(--heading)}
  details.plain-box textarea{
    margin-top:10px;height:170px;direction:ltr;text-align:left;font-size:12.5px;line-height:1.7;
    font-family:Consolas,"Courier New",monospace;background:var(--plain-bg);color:var(--plain-text);
  }
  .next-step{margin:16px 0 0;font-family:"Cairo",sans-serif;font-weight:700;font-size:14.5px;color:var(--gold-text)}
  .copy-actions{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-top:10px}
  @media (max-width:560px){ .copy-actions{grid-template-columns:1fr} }
  .copy-actions button{
    border-radius:13px;padding:13px 10px;font-family:"Cairo",sans-serif;font-size:15.5px;font-weight:700;cursor:pointer;
    display:flex;align-items:center;justify-content:center;gap:8px;line-height:1.6;
    transition:filter .16s, background .16s, transform .16s, border-color .16s, color .16s;
  }
  .copy-actions button:active{transform:translateY(1px)}
  .copy-actions button svg{width:18px;height:18px;flex:0 0 18px}
  #copy-rich{border:0;color:#fff;background:linear-gradient(180deg,var(--blue-1),var(--blue-2));box-shadow:0 10px 24px var(--blue-shadow), inset 0 1px 0 rgba(255,255,255,.25)}
  #copy-rich:hover{filter:brightness(1.07)}
  #copy{border:1.5px solid var(--sec-border);background:var(--sec-bg);color:var(--sec-text)}
  #copy:hover{background:var(--sec-bg-hover);border-color:var(--line-strong)}
  .export-row{
    display:flex;align-items:center;gap:9px;flex-wrap:wrap;margin-top:12px;
    padding:10px 12px;border:1px dashed var(--line-strong);border-radius:13px;background:var(--surface-2);
    transition:background .25s ease, border-color .25s ease;
  }
  .export-label{font-size:13px;font-weight:600;color:var(--muted-2);white-space:nowrap}
  .export-btns{display:flex;flex-wrap:wrap;gap:7px}
  .chip-btn{
    display:inline-flex;align-items:center;gap:6px;border:1px solid var(--sec-border);
    background:var(--sec-bg);color:var(--sec-text);border-radius:999px;padding:7px 12px;
    font-family:inherit;font-size:13px;font-weight:600;cursor:pointer;line-height:1.5;
    transition:background .14s,border-color .14s,color .14s,transform .14s;
  }
  .chip-btn:hover{background:var(--sec-bg-hover);border-color:var(--gold-border);color:var(--gold-text);transform:translateY(-1px)}
  .chip-btn:active{transform:translateY(0)}
  .chip-btn svg{width:14px;height:14px;flex:0 0 14px}
  .console-note{
    display:flex;align-items:center;gap:10px;
    background:var(--info-bg);border:1px solid var(--info-border);color:var(--info-text);
    border-radius:13px;padding:9px 13px;margin-bottom:16px;font-size:13.5px;line-height:1.8;
  }
  .console-note svg{width:19px;height:19px;flex:0 0 19px;opacity:.85}
  .console-note p{margin:0;flex:1 1 auto;min-width:0}
  .console-note b{font-weight:700}
  .console-note button{
    flex:0 0 auto;border:1px solid currentColor;background:transparent;color:inherit;
    border-radius:999px;padding:5px 12px;font-family:inherit;font-size:12.5px;font-weight:600;
    cursor:pointer;white-space:nowrap;opacity:.85;transition:opacity .14s,background .14s;
  }
  .console-note button:hover{opacity:1;background:rgba(127,127,127,.14)}
  .link-btn{
    background:none;border:0;padding:0;font:inherit;color:var(--gold-text);cursor:pointer;
    text-decoration:underline;text-decoration-style:dotted;text-underline-offset:4px;
  }
  .link-btn:hover{text-decoration-style:solid}
  @media (max-width:560px){
    .console-note{flex-wrap:wrap}
    .console-note p{flex-basis:calc(100% - 32px)}
    .console-note button{margin-inline-start:29px}
  }
  .footer-note{text-align:center;color:var(--footer);font-size:13px;line-height:1.95;margin:20px 0 4px}
  .footer-note b{color:var(--num);font-weight:700}
  .toast{
    position:fixed;left:50%;bottom:24px;transform:translate(-50%,16px);
    display:flex;align-items:center;gap:12px;padding:11px 15px;border-radius:13px;
    background:var(--toast-bg);color:var(--toast-text);border:1px solid var(--toast-border);
    box-shadow:0 18px 44px rgba(2,6,20,.35);font-size:14px;line-height:1.7;
    opacity:0;pointer-events:none;z-index:50;max-width:calc(100vw - 32px);
    transition:opacity .2s ease, transform .2s ease;
  }
  .toast.show{opacity:1;transform:translate(-50%,0);pointer-events:auto}
  .toast button{
    border:0;background:transparent;color:var(--gold-text);font-family:inherit;font-weight:700;
    font-size:14px;cursor:pointer;padding:4px 8px;border-radius:8px;white-space:nowrap;
  }
  .toast button:hover{background:var(--gold-soft)}
  button:focus-visible,summary:focus-visible,a:focus-visible{outline:2px solid var(--focus);outline-offset:2px}
  input:focus-visible{outline:none}
  .preview{scrollbar-width:thin;scrollbar-color:var(--scroll-thumb) var(--scroll-track)}
  .tg-chat{scrollbar-width:thin;scrollbar-color:var(--scroll-thumb) var(--scroll-track)}
  .preview::-webkit-scrollbar,.failed-list::-webkit-scrollbar,.tg-chat::-webkit-scrollbar{width:10px}
  .preview::-webkit-scrollbar-track,.failed-list::-webkit-scrollbar-track,.tg-chat::-webkit-scrollbar-track{background:var(--scroll-track);border-radius:8px}
  .preview::-webkit-scrollbar-thumb,.failed-list::-webkit-scrollbar-thumb,.tg-chat::-webkit-scrollbar-thumb{background:var(--scroll-thumb);border-radius:8px;border:2px solid var(--scroll-track)}
  .preview::-webkit-scrollbar-thumb:hover,.failed-list::-webkit-scrollbar-thumb:hover,.tg-chat::-webkit-scrollbar-thumb:hover{background:var(--scroll-thumb-hover)}
  @media (prefers-reduced-motion:reduce){*{animation-duration:.01ms !important;transition-duration:.01ms !important}}
  [hidden]{display:none !important}
</style>
</head>
<body>
<div class="wrap">

  <div id="console-note" class="console-note" role="note"__HIDE_NOTE__>
    <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="2" y="4" width="20" height="16" rx="2"/><path d="m6 9 3 3-3 3"/><path d="M13 15h5"/></svg>
    <p><b>نافذة فهرسة السوداء هي محرك البرنامج:</b> اتركها مفتوحة أثناء الاستخدام، ولا تغلقها أثناء جلب القوائم، وأغلقها عند الانتهاء لإيقاف البرنامج.</p>
    <button id="console-note-close" type="button">فهمت، أخفِها</button>
  </div>

  <header class="app-header">
    <div class="brand-logo">
      <img src="data:image/webp;base64,UklGRqQeAABXRUJQVlA4IJgeAADwdgCdASrSAKUAPjEWiUMiISEUKNYYIAMEswHYDfuli5v4D8VPy7+XKv/3H8AfvH/n+sGpXzYuZ/87/c/29/yn/////04/5n+A95n57/6XuDfpV/pf7v/jP+v/e/i9/UD4Bftz+KvwM/qX9k/7/+G96T/Q/tV7nv7V/kf+T/lP678gX9T/xfpYewt+6nsDfyz+t+mH+5Pwnf1v/a/+3/X/BD+wv/j/df4AP//6gH//0FP8f4p/jP17+H/Xj/h6B38s+5f5f/Aft//cv3H6Lfk1/XeoR+O/zj/F/lb+ZnrAc6/0CPen63/f/7X+6/999Kb/F9G/s//qvcA/UP/CfmT/hv//71XiZ8ZvcA/kX9n/zP93/KX43P+P/HfmD7pPzf+8/83/J/Ar/MP6h/tv7j+93+b+a/2d/s77Mf68f/ZBRx5BuqQbCSP0g1/TnkPgCU6gwA/yFPE2UophcVPTVp4lG7//9HFb/yCf+ZtmY6Mx0M/mDf7sjelsd1ChPYoWdaFFKaNX9NBAQYk958PHs70pL6vj2Uvr5/aM8vuxpWJksIGzznTHlxNdiondD2yl49CDYhHBEzmfz6Z7flz+R6CKHs3JOnuwqJCa3mgTwWfNpzwydMykxj6fMeXdDZEpG9GantajSwYo9hJaV9cl8w90QphfxFVspugs8MKB2aZWqIVPkHR+jIr2CILZFPEPjgLQlJLP/0i2rlYU/dQJ8aghJO8kpgNjGEhus+4I2bHUFL+JZ/CC0jfhcO6u8FyxKz8NuVl8D9n9vbusE5gegonSgEBIZkrhOTpv+uHWenPdbXKdpNemIAezkry0c/QvpqG37lk7qJAlYagC8LWdGjaRy7ZxeXAPmHfF7Ye1m+iH1fXQHX4aDYXmjY4HVkaKcssKAWBwbJXzRnlb0Ij1xowS1IZW2GoqKYOt9HIoR3gSTKdebmN6hIAzSfRjVKYV2HT3YBX/VwcujskkW/ofS9TWQOCSRxmFSui17ja7xjzbnnxn8bDuw2HYJ4dnEJYg2Fte90zUC4UdQczzMjwl/twyqP6GwbPlI11whTjSFvfCeWcFsBH+Cw/niV2EEqzTAzUXs3wOkpk+G5+X1xyV6zo3EL1/RF5rgkN61IH9Sdtk1GVd+CUzSXoS35qgCbIcr/OPKfgSUM7+Hl43PGmMlNV4gW8U4OERveUM/uvOv56HWHlEarBulm+IADi6qKGOYCX/QH82Cdg6FX4uafxR4gOkG03qGw8YnFbB+yOP+z3Ojb6bvfto3DR1ZUMcbZCCYAAA/v7NGXvr/+R5l4GAZ86Q3vUvPkgnRn2L+kz6nEoQiRNoFvTYAtq3tROML1vu230qphsJhIYDl1ytcwKsCPlVXL5/f+nts3WcIeJGK3+GnWej1RNjpADfPUyngJlT2Ix0XdT8QYFTxeyzGOtGyVuPpOhzo1puFrD65jZqaneclrPcTJu00IkeIOExbye/vSXIIfZiS8eA0SyEyxMVgO/0syogkOBAnj8abmriGPYGo+9geNI9+04XbVs5dHyxxNvB8KRZR+7O2ZwNfbqK2uVs1fnqKSIeQLplLT8hLOwgQV5eoUt4QC91b4prWYESL0kPXGT41vpeR1qs+D16Q3L+f+jwKVzzdJc27FYHaZAC8JG6Ts6FkrGJdTECBilwc5GbaXR/zFBZNGuflS/88f3E8hHUnCDptoYlqU2Nlw16I6whtiKo+XWO6lWvSFKuJuQ6fo+clxcyzzD2dO8gfKJcvhCI/EJ/xd/2a1GG54bvNsbP5x5JEnKghJCDQM0S/M1D9ghytDDtyavteQtmTBRaYa5p8TwqwJKRsUqEcuzTHltFlrM8a8qht3WjeY6rhM7J47ldDzYW+Mlss2TrHD7shEaEFvlLLeSUYkuz+Obpsy6qb72J/3cypZ2dFsl5yGJS7dYW/4VsBXPtbo5zwf7EP2hl4qzFr3WxMjG6kvdkNaL6kvdyHt9I8I0tr5MOoVNCu91rLH6S4LH+N7D0ZyUsy9Dk1AQ8QQaFPHavLNFbpNX2EOza0/SmyNbk7q1RKwgdxZSe62jTP/48DDy5rt3nxZVF6Y4fURQ2YU6qlSVwTw7YlGvXuJvXYCjXrRrDsAQvwNVw8tJdJA1JrNT8nWZ0adNFqwM7S9Ts70Wh/11TU6Fwye5VCEL0n1co7W+eCxJPrbmtDcHjherGNlXF0tdft/eenJK4Tvxoa8N66LVi1q1T3k6WVI49thGA7rHcHeN33iKTTaR7jjAQsB1gHYDFfsD9xFW0+T75dYumVKJVSJuTm4SUyp1GJfsQZaB6jxwgOpfqFtKZuqwnmarm+kk7aEULLiljA3Fr3JytJIac80ZVYxMFPDCzZm0FFK2VH7tWH5d+zusd7E64+m3IUA1g1cGqXYIfaP39d4Jt6TKOAzV8tHesS+cHc2IDl0uKfDbqFGXsjkiXi24tp/KfJb/lr/8CAQ7aZ+ZC4DhH+oeW/aEj4ezBzX1c1bSLVIzE6r4KIEXc3KIi7+crH7x/SN0sMEgvMDVKBQ9gq3F+TfiajsDSsGTybdJQlRTF8mkd14yDzm4Y82Q/uaXfd6Dwids/UWxZoXqI/pvZEdNiO0BjiVI2QTAFy6ildMvovh8eVZ5uREhqVGxMzqev1dmeFpxPy2q8B8EZQGjhj7zCtuZuEs8as6Kq/uls2J2aNXdsrUvjQGnK5vrnmRtXaLHTNp4v8O38sw/iviAR7lgZc57zOUK8PVpBlYD/nu0i2tgLIzhjCXol7eKNqvFU93PwoV3qUN9uyzlG4zzSqBp5PoAkudGJ0xdwhIlwj7nby01pEcsC09eDrhHSME+FGZ8GjF4wD//Ws2tzUHTqfg0Hk9RXSY4sk2ERLCL3GThDmaRgpndTehUrADSLHhkb9veoSX4/WwdqMdddYfWbhYlXQOy7sEZmgPNK3q3b31aeXypxWEBIit0/fqQgNm6/V3Ci0Gr7qJ/p7bZDRqyB4Af/R44fmjIOo/gaT5sn8Z5gg7QQZVL/QFWxt2RI20eeVHEPgB/OGVLU2D7ZkmsElDbIOIJQbcf0c4r/UdXT3K2NYv+VKqMzX7qErje/8ZMFPpPuJhCRfx7z+H0mK2v886tMVmi2y46uSU9cwxKMrb9f+ePdNanl4pZ4ENyuc/a29LrCyLQLBLFXDi6os4TZDqhZP7Bdv8GetZdypwpxS9th+TD1mkIZ6mFQuaHnC/puP9JDrbeHpr4Pzfcvu3Zr/4Fbe8p0s1kItpLYOnrvnY1CyKvqFL6P7oiAc42N2lVSLTIuJIvoq3z8TXWgJieQqVt0UaxsxqS2NLoMHw+MFETGFkguauyHng+fuaN35chY6DeekbzMu8CmD3CkaYHJtxV0fohHqUZuPkVLAaiHNm/ObkEt5dZZ4SA1PpHeWHdw2FJCiPrQkf04/ZUdO4lt8RaRy4P/DFTHFLmZgNOIP+CXO2KNPSGI/Oyng6v2dA2URAP4zErcyhLwPd3ghB9aG0bLh5sI1vY1JpXwGTtjctSThHolt1xwdwpub8FgX7P5QHroY9QcVFeBcH+642PjZT/JNXiMBSMxfGFxCYkFGq+jIz8MBZFmaJKCV5ctnxA/m/GlDO37C8XJ1DzzM0lP0bND5W5W3yAYitw1UNQt0jFu8owfcM2lpBFtOm6AvmR4noid4YCoF74d4lzZC7gaI8mkKt09evcFDbvXnWTAHVbyVi7DumvKkYskM0e98vR19OYee4jabyyPTBtPwrp02kGQUwBRH3VTjoTyrfN2Dne7zNFpkMsGqw8Y4PnvSX7tR4EOhOnh740nwp/lrstpBGAdXdTT8P53mUEk5nDPHSoXZ/DbZ0apOQRCWb/XiYO6rCCy+QJHztZeEw33Xn1DGzT5OMHf+VfFM4N+2iGsHiutyw8aXN6MEVZnFaFdZ3ljDNebxvgtODMobow6BBZ5PMj7jAMZMZYaWh68yxHyr0UE3f78eeZt5MpgN+HesQH0TjvuPrPsvFJju7tPGYk8w0l/ddvXJ5zJjnZVlXwh3wGORz4t4dD9DYOjM9+CtOkT8iZxqhS/L5NJpjR8csqciwcCBqDdiodjvvIdf95ZTSXJugmhz4YD5haWv+Vz1rUCZ6juk40aXjrE6/DGSHLuib1/TS4YTKsxunpogqvlzdT7N2A2jzeQqOxSM3rjg6wdKx+MDV3xBZh7y0DBjH9CQCG4aIZWdtidU99iVrX12PLvewXMvn0XxS61/4CnT5Uc+vcI9iLe7IjG6oGXj+GwCS0zy7x3boJb5UO2uoVQOYsJxP+1OKT4e7weVwNLf6Legfs2J1lh/u/Y8GMvWinJL96MgkL4HepwgeEIS+TtMuXoe/AG/5yzuNdKUQc2dIRnXEhrnaycvv0eyOAImyF8XkjsHXURgX7tk5Cddnk8LcljnU/c6DEPGXTnTpIuXc5jlfKmRplQzuYOFNIoqdgvU/cxtBbQuOSY+fj8jzIIwQUNs1hnA4oAet8KkdNBsAhNbhdRoEQjCf2i0VBq21weQD3PIJ7keLhwAF65d///lDnvnf7WYM/u/8TPanU4mCkobTRr9gbJceXBj5NiLHcGWC8NVvvxAJ+GoZ4Ml0sSXa6N4HZFTFmHJwcyqtp9aR0Zu31OmfvrBKNZryC0H/Spb6ZqFdo3pL8KO1eGLI/6GfOJoMIIpvMMqZqg8bG+VnJ2dA7h46eFOV4su1UrKRiGwtZ2fuSK2TBNBtyOVy8LTGa3RCuBnhOutzWX90smeszYnfwO+bN1At6k+7csuYp6wGfXK762ZyhmPiPY4LnL59qCTXVOkkI5ge8g8QNf14cnd5wz0kULDJSrD+pTfL/Rsb9gOS3xGbAzUJVkq+qLP5AxS7Qi4+Tkw98JNvzues/oTnVc8N7G9DfSJwKt9AxpUPqvsRb8uxFHb9IS5+OEIbhgvVRql3DHARzo584nVxE3d1WNLGA5Oaq9xFs/CluV+HmKo6qCoPUcFlKzmz3qKhCHHcbcl9wUF7OSTrBs9BbIuhuUaKJdQ0Kg/5nqj0kWyDHHM82YhLNaa2asWO/2GS+Z7V8d/hy1tWjl8o9m6neHn3myzYQTv6DTxKMIfRnbFhs1A+/RnUntsHLSHGOLkyY7i86+DDlAh07X2DHqK4+ZTlUqPh3om8lsWw0qiVDA01dJgpz3XEGjK1mUvtmTbrRC66f9NFAO9dcnqbhkds9aQDYZwPa++fqXkm9Xp8jU3qjfiSDJKYaz4iHhWk24Z2fTtUyugqzW2xYH813eoPnCk/yySBNK8N6kChREW1XGYBQZeVAQ28UzEMFaY4p2eilySLVn7YqWmzR+56CrV24n7EP7EIKRZz8RECWFoB8qy9+xRrW3V/90z8u0VKugUiPsDteyes3Eqep95m1DYvgwwr6KfnArodqcf5FCs/klmt/S9J6l+Fe1XgxzIBCjUqckSiPNKGCoct6LKn7vL8MmwLJZ64Wygyd5V6ka5UqoLFdVkFdww/x8SxKZAt6c1IoDROzCRLCFZbxlQcgOz00UJmc/bcuz/jEOlNPJpcW71W03lXn4wi9NpAQzzWJw+v66HIAu2E9AR2xXgr92SfeGU5xOvj8GYKc47V7fLHHrX0d5gpR3VXuL/31/MTukShpZvB4A2E0PyCB8RWdvVv8DhiLBYWlwaQjqKwFGunYX7qROd3+gEbExsZUW/1JdtWj+eNoAU7N1HBOG+gVlJsNoDG1UPIBE7HuVulXvdTenGeowegkkhtEWIZ0upCAei+OOrN/WqxiUXMdH3q5AQFAc65scgk/vgAspNccnKHtLF6ZFlUBQ+N2cNCWUnuujvVUTz+HiV3ZziMAKxlpvN1MwHYuJ0Pct2qPLghv4mAWMceW/DzIvAwSKv1jTQFGFLCKXb4DHvmJ+tiiGqE12kfHZqGBeF1r5p5d2I/6ZlgV91zK1BUBEeGLjtARoeKBb/kS/rWpBG3pIBX09d1OUA5obGtK0Ce2Mz+gIxmDIyX71atujADN0yKk/ZM5EurhEeKNhky21SZ5MfDuInlVAMVI6pBIqkQZ19TLe/+mFcAJUXPOK+7Dih0XF2HOJX/xv9pFNqVnZvNurv6n27PxE2vpIc9jIKmx11XI2BgM0ZgO/2/KSk4SQrLNH2xwYOyX/bI2yiSIy+WTo5oY68meJcnRHsu8XTRt0Jilq6AVzhtipeNP4tVGAPRuksGZI9RRQqVcBbsL9deikjEnfib/XBAlGxSkp8+f3mKHa+RP9wJ/QYrl2+O59zsgBu/n0ocfPJJ/oTcXJPzJ6+/Ma3nLa44eya9MfB6806aRtcYNAPI4vjXEcE+bAD1fTg6tJnvz1cAii3HmdsqDabcr4uSSrbK23WZhnH0PKguL2i3Yo2pqxFJGPg5QspsFRCvhr+CBeir7taVOSvB2zULiUMKrUFqWoC7XZ4RnUtEJ+A3NgKKckNLCCYKfaO4JSaguQUO7r4iCO0+6z1afDUUsojh+hGzWv8MIFpynXpYJ8+FrcwJfY+kciTAlfFaZPtUP7pCRIBt3YpPuEkAF2/1WrVlRDlRLIGbj9V0L3ExvHb54uBQNdZGrC4IUjk0zNBad/+3FUiatjMnAlvCKk4G4Rybf+uUJiwCGgILpm5SBPPgDJgANUla+6H/jrU7clR8DosB/Ae6GA5sIvm/8fExUCURgPBPx2uz0VxblsDYQgPm4H/J3cvHEraK4MK/sESmS6vIa/fBDZ2wVd7ytpAzLfMYrQdmWdw/ZR71G5a4A4X0+n/9a5rZxhl7JkqpRshUMKv+NWK5IptyU6vrkZZXDHrjKD9o/z5higiZRTLOu9Fvxt0NmsFLn0dtovAI8qZPPVt6ogZvQrS/SWFvnh06lJN5B446DMESzKtxh2bHmY+1+/uFYZIaXbTQctCGN7qSxlwLCBH6mCEPmcBX/9/rxAM5e+rnqCdL7at/38QdQVB89ZUtAF/l0bZinUbh4x8ESp34x9tFtV2XRxug0S5sUT+n8MOtG3W2JQgI1KQ2q6P1emOLGTSMCOA8HeGTljm+/53MJ1zRWy95govZfz3iL2hcV03ljH//5eCYq94C85JM5OC7LX+JnG0oZSm6EyUFirP7EFlFaKvlDYYlGzq6ddJt3Dz0QFesw6kM8SUczl4UodzL8zlXx9DDT6wd2qxNOfh4Wj8zLK29IXCom3c7vddtjraR1H3/7csdmWksrsad2yKlNLaV6eFOCuRStWs8rXPEst4PJKOd+Muu0IcGpofyDGy8cJHdaBp/+2HkLnIZ7kkKZbzRTmoyjbz53CdCdjADAdFlbXbC3gMM9lQO0H4mlSEnwj74pnIH+S7F3WGqnJ1wSTXTvf684CezjZBW371qQQnuPaF+xPnUGUDpHMmfArCdanEZo5ROVRB4KyZCaKG0I5+ur/nxE23R3ThWC3zd6kaTswAOevLe6I5EzUS1Lu8Sq8jrg7c/9bYSUTzzzoJc47AtcsYPbztDjxjxWwdbW+mV7ASRVVqR63EG0k2vUuX0l75PI2+FLmP6/GdSiQdXKVoCQZ7c55xIcb7jFFQg94cIwcg+sz/TSokyh4GYtTjpM3W8bh6HSACwy78bcizLxhFNjW79zAXume2eYuYT5ezZxLmddqe80PQs5Z9FzLK1H0M9lkWGJyfqY/2re3RB7H7Hs8EGFuyILZ8xtekmXYT3DOgRdQNafjt0EzeoElKDT0N4rFPpwTTbodZAxrvuHtMdSAqq49vv9tpQsPdCVOw0B1mhrMuhkzj2bAqPRTWydInYHH91D0kL7Q9Fr+lIWpuiVijX6IhPHQ47t8mI0bqr8J/VdbPalEl5r44M3N2JTecfYUcEj/0Kd7vFhJqEy17Zyq5iQ4DzNDWyWbVi0cw14TjI0n8kBP/f07uZLGP6AyNTgDmmlctbpcMnsibqyESVhVAIaTBdCv07E9zM734rZXjPzWDGa4VYp3Mh/rEh974HJNbjvxq5NMnEVT2RPDDqLbuR+YDFHFPKS6C6w702s1sPwr4lUQsgOTJc7OZ9MR3c99XsF9f4E4L2w0vl6i1LUHVWtRVBAK4QKj4avSHrQo6ieH3KqJr3Wyydn7C2zBV3VkBYmdjwl7286CRkLJSABXrKF4qY3b2H7WUWHPZxCjQmne9GIz41RPbDrcZFIRlVbR5Y0BpNZQgRCEfXVCrbRhAz9CKIAV/H7z7FMsuqK++azQYrxkGASmLY0i8ZiJSSQHhLyIvvnyRK1XXOGPdY1y4iMo/++YViLMpycjic42PPT7VdheOTO7zRJtjWeu0exmcORkPKF0BCAwGtum5YA6AvEj8BXqc0EzOcncmGOJjAj+iuTtOLKm4uALlTFqTa4ROYSXcSqLwiEO2yxFFCN4VMhhM3n6cK5+L3CcCBGpehS8gfZ2NlaaSbeK8QrO3qIJKFsEnF+zG7gQpeTyUb/rPA8/3Q5YL27Or+JM+kFDQ3HHEEw4FA11M8dMNmcqrxS/FZKv6XOWoAqT0WdxYNKSWllcphppxD7DRAinfuGwvheMQfyyIkxhOB7e1X+Xryar3EicNM97Y7TxqGvKqr2VU7vO+Vu/aQ7nefUwxPxXCE5RHiTVF1DE1sAjR7mX9Ow69/uEnVbDu50nVdpymY69dsQPj7Hob3vNmtZrhPZSCMahw7uqGNeqzoY5jvwvmV2LxBzENkNTS5jWYak2d66XzeXxl1zQ1nwiV/Vhh+reHYhaflElYyIktDP4tg7iheVYuJ5QNEtsOydlhpEi6wWapRX9IfIHryzraZhnXa7q8d3gyA/iAFyd3P0KXxzBxOoPKSe7es8bdEKq9oSDL9SdJwUFlMddlnckBMgDkwY29/9rxopjnTVZ8czP2T4ZyqH8+dO5Xlb7PyKjTRo+LtLlnvaO/iyGTZHCF+fdJTMyJwQCVe0VWB9dmfsor9Hs7ImhIC1XmKM0ncAXUXk/wB2BP2pETzIiHaoNKaCFxmdMfVz8IEpAoShlPKG0hoLDz3YB8soGuvZ5ueEon3ZCUcy2UuAJHVzZW/hhQVD5nHGElv6/SkY1EuIq+DyZmexWgSxu6tLE1nAiBk7A5vaG+4PaZR/T46u9bEXEQ/icBbpQc+HNWyMY4NUmcJC7w6tAEZt5ECnf6ON6+xVqNUL/74Qp/RjyR2T/VPziK+8G4okqgF6M5ZyBhdohsD9KQHAg+0eDxYE52Xw/aabrKgn6XvDQzg1QKaWUZvVypucJ3Ms7ln7XIXkBQzfHdCogL9Ho2dgX3QXtemzEf/KofgpFMsPfq8/5Kculhy6FsDjRfebWmRyc4vgXRhDqKIhJ61Px/FFH0cu0iOT6Ufd0foS4+/HUHFlj7v2EAdyBg6lS80mm0bKp2pF+KPA/SgoB5VPv1osf9yQYfWThPeaX8N0QVc/RS6N212gXxf/3GWnyxKBRS8+nF8sm1Gc70ZZj/kr1VD4Mh+0PNdLfGVIeWSUjfneQtl1+BVXrkQIhxttHy9HB/nvtvvfMl5+4tKP9K1KTBz73TuCNgjp/20ZXfsXwoeaDFEwxqq38ikOdeQezCNfLv1cB7AeaBbf4y+l+6TxitZ/n/KO8OKIm+cbDxvN3AQOurC2e65e2TAIFfI/SXWyxzDMXntk7NhbxWiSmgJkJCOaR/iklJ6RP/rzBDiKtDHzW6MwUbVLaeRaTKqR5JdYicYfqPVgwTHkYnws+4cKBAW5Osdj2fxp+oQkJpHLEDllch9MM0TtpEKlMYh94h5g4ugV7ND5yBrRgmWrUB+PNMYfTf0JDzTavm7nUEytVETwmpiSMkMc0ANTu7mhWsC2dGT/WNfA7FGTDQvlVBqcbPHgmS1hkfHMydL4oNEVvtpbAhvObbae0mAFc4Zyjbx5xLMEBCeNpzZEMGUFnB16a+lBcC6RDmdbDIvUxWrjPnI+qjPJMg2OVgIue5V1Rkpjc9bX/tDsAV8SPJUg8+uGfUdPhiJ31SYqfMrmKoY3eyKYeSEhPGMwavjlhntcm9x+DqmjF9DAiKKVfHCce1bCqOPGXMNU6NKKDFthTu8U5m50XF+e1SQpAjKePW7EtpCO2IS4HtBVIqaQtjP3t37I61yJbc5cO1qRTsUrl8ZzsVrWNLXO/X3hWK9JdT2LHKzDI64EoC8bTQRfZCq1f1NEjqEO8q00TuIl8aILvW1yJvvsW/YUpffazkTr6qzm4B4Zwsz9qH+d9n7+fhiaMY4512nt59ngJxVSa5jopVviLPCvlcNEOJprdkd7DqWqX8ZCMXkKFhN7CU1BA3KpnHJNZVBKg4kTUVAcoUdI6Z9ycHabFOAQ5a3U+icA+ddhJNjzhXAHXIHFEcoa3AOmASSZbu6ddN/mfIfXUnWFhjPRDThgxyaePGhiVwbZ+jJWySK7TMWnmFuN1yiiGEa/EW9PJpKuWRdpFjJmNO0IZQ+UpVj4PRPaedij8aongi77VMoWkXHqQxlBATgV8pewAAA==" alt="شعار فهرسة — Link Indexing" width="92" height="74">
    </div>
    <div class="brand-copy">
      <div class="brand-line">
        <h1>فهرسة</h1>
        <span class="brand-en" dir="ltr">Link Indexing</span>
      </div>
      <p class="subtitle">حوِّل قائمة تشغيل يوتيوب أو منشورات تيليجرام — متتالية أو مختارة — إلى قائمة مرقّمة، رابط كل درس فيها داخل عنوانه، ثم انسخها والصقها في تيليجرام.</p>
    </div>
    <button id="theme-btn" class="theme-btn" type="button" aria-label="التبديل إلى الوضع الفاتح" title="الوضع الفاتح" aria-pressed="false">
      <svg class="icon-sun" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.93 4.93l1.41 1.41M17.66 17.66l1.41 1.41M2 12h2M20 12h2M6.34 17.66l-1.41 1.41M19.07 4.93l-1.41 1.41"/></svg>
      <svg class="icon-moon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M21 12.79A9 9 0 1 1 11.21 3 7 7 0 0 0 21 12.79z"/></svg>
    </button>
  </header>

  <main class="layout">

    <section class="panel" aria-labelledby="form-title">
      <h2 id="form-title">مصدر القائمة</h2>

      <div class="segmented" id="mode-seg" role="group" aria-label="اختر مصدر القائمة">
        <button type="button" class="seg active" data-mode="youtube" aria-pressed="true">يوتيوب</button>
        <button type="button" class="seg" data-mode="telegram" aria-pressed="false">تيليجرام</button>
        <button type="button" class="seg" data-mode="links" aria-pressed="false">روابط مختارة</button>
      </div>

      <div id="yt-box">
        <label class="fld" for="yt-url">رابط قائمة التشغيل على يوتيوب</label>
        <input type="text" id="yt-url" dir="ltr" inputmode="url" autocomplete="off" spellcheck="false" placeholder="https://youtube.com/playlist?list=...">
        <label class="fld">لغة عناوين يوتيوب</label>
        <div class="segmented small" id="yt-lang-seg" role="group" aria-label="لغة عناوين يوتيوب">
          <button type="button" class="seg active" data-lang="ar" aria-pressed="true">العربية دائمًا</button>
          <button type="button" class="seg" data-lang="original" aria-pressed="false">اللغة الأصلية</button>
        </div>
        <p class="hint">«العربية دائمًا» تمنع ظهور العناوين المدبلجة بلغة أجنبية، مثل الإنجليزية، في سلسلة عربية.</p>
      </div>

      <div id="tg-box" hidden>
        <label class="fld" for="tg-first">رابط أول منشور في السلسلة</label>
        <input type="text" id="tg-first" dir="ltr" inputmode="url" autocomplete="off" spellcheck="false" placeholder="https://t.me/ChannelName/11175">
        <label class="fld" for="tg-last">رابط آخر منشور في السلسلة</label>
        <input type="text" id="tg-last" dir="ltr" inputmode="url" autocomplete="off" spellcheck="false" placeholder="https://t.me/ChannelName/11204">
        <p class="hint">سيتم جلب المنشورات بينهما بالترتيب، ويُؤخذ النص الأول من كل منشور عنوانًا له، مع تجاهل الهاشتاجات والروابط الواردة بعده.</p>
      </div>

      <div id="links-box" hidden>
        <label class="fld" for="links-input">الصق الروابط هنا — رابط واحد في كل سطر</label>
        <textarea id="links-input" dir="ltr" autocomplete="off" spellcheck="false" placeholder="https://t.me/ChannelName/11175&#10;https://www.youtube.com/watch?v=...&#10;https://t.me/ChannelName/11204"></textarea>
        <div id="links-feedback" class="field-feedback" role="status" aria-live="polite" hidden>
          <div id="links-summary" class="links-summary"></div>
          <ul id="links-errors" class="links-errors"></ul>
        </div>
        <p class="hint">مناسبة عندما لا تكون الدروس متتالية: الصق رابط منشور من هنا ورابط من هنا (منشورات تيليجرام العامة أو فيديوهات يوتيوب). تظهر النتيجة بنفس ترتيب إدخالك، وتُحذف الروابط المكررة تلقائيًا.</p>
      </div>

      <button id="go" class="create" type="button" title="اختصار: Ctrl+Enter">
        <span class="spinner" aria-hidden="true"></span>
        <span id="go-text">إنشاء القائمة</span>
        <kbd class="kbd">Ctrl ↵</kbd>
      </button>
      <p id="go-hint" class="go-hint" role="status" aria-live="polite"></p>
      <div id="status" class="status" role="status" aria-live="polite"></div>
    </section>

    <section class="panel" id="result-panel" aria-labelledby="result-title">
      <div class="result-head">
        <h2 id="result-title">النتيجة</h2>
        <span id="count-badge" class="badge-count" hidden></span>
        <div class="segmented small view-tabs" id="view-seg" role="group" aria-label="طريقة عرض النتيجة" hidden>
          <button type="button" class="seg active" data-view="edit" aria-pressed="true">تحرير القائمة</button>
          <button type="button" class="seg" data-view="tg" aria-pressed="false">معاينة في تيليجرام</button>
        </div>
      </div>

      <div id="empty-state" class="empty">
        <div class="empty-title">كيف تُنشئ القائمة؟</div>
        <div class="steps">
          <div class="step"><span class="step-num">1</span><span>اختر المصدر: يوتيوب أو تيليجرام</span></div>
          <div class="step"><span class="step-num">2</span><span>الصق الرابط أو الروابط: قائمة تشغيل، أو أول وآخر منشور، أو روابط مختارة</span></div>
          <div class="step"><span class="step-num">3</span><span>اضغط «إنشاء القائمة»، ثم عدّل العناوين أو رتّبها أو احذف ما لا تريده، ثم انسخ النتيجة</span></div>
        </div>
      </div>

      <div id="result-body" hidden>
        <div class="toolbar" role="group" aria-label="خيارات تنسيق القائمة">
          <div class="tool-group">
            <span class="tool-label" id="num-label">الترقيم</span>
            <div class="segmented small" id="num-seg" role="group" aria-labelledby="num-label">
              <button type="button" class="seg active" data-num="western" aria-pressed="true" dir="ltr">1.</button>
              <button type="button" class="seg" data-num="arabic" aria-pressed="false">١.</button>
              <button type="button" class="seg" data-num="none" aria-pressed="false">بدون</button>
              <button type="button" class="seg" data-num="custom" aria-pressed="false" title="ترقيم مخصص: إيموجي أو أي نص تكتبه بنفسك">✨ مخصص</button>
            </div>
          </div>
          <div class="tool-group">
            <span class="tool-label" id="sep-label">الفاصل</span>
            <div class="segmented small" id="sep-seg" role="group" aria-labelledby="sep-label">
              <button type="button" class="seg active" data-sep=". " aria-pressed="true" dir="ltr">.</button>
              <button type="button" class="seg" data-sep=" - " aria-pressed="false" dir="ltr">-</button>
              <button type="button" class="seg" data-sep=") " aria-pressed="false" dir="ltr">)</button>
              <button type="button" class="seg" data-sep=": " aria-pressed="false" dir="ltr">:</button>
            </div>
          </div>
        </div>
        <div id="num-custom-box" class="num-custom" hidden>
          <div class="num-custom-row">
            <label class="num-custom-label" for="num-custom-input">الشكل المخصص</label>
            <input id="num-custom-input" class="num-custom-input" type="text" maxlength="48" dir="auto" autocomplete="off" spellcheck="false" placeholder="مثال: 🔹 الدرس {n} -">
          </div>
          <div class="num-emoji-row">
            <span class="num-custom-label">إيموجي سريع</span>
            <div class="num-emoji" id="num-emoji" role="group" aria-label="إضافة إيموجي إلى الشكل">
              <button type="button" class="emoji-btn" data-emoji="📌" aria-label="إضافة إيموجي 📌">📌</button>
              <button type="button" class="emoji-btn" data-emoji="🔹" aria-label="إضافة إيموجي 🔹">🔹</button>
              <button type="button" class="emoji-btn" data-emoji="🔸" aria-label="إضافة إيموجي 🔸">🔸</button>
              <button type="button" class="emoji-btn" data-emoji="✅" aria-label="إضافة إيموجي ✅">✅</button>
              <button type="button" class="emoji-btn" data-emoji="⭐" aria-label="إضافة إيموجي ⭐">⭐</button>
              <button type="button" class="emoji-btn" data-emoji="🎧" aria-label="إضافة إيموجي 🎧">🎧</button>
              <button type="button" class="emoji-btn" data-emoji="📚" aria-label="إضافة إيموجي 📚">📚</button>
              <button type="button" class="emoji-btn" data-emoji="💡" aria-label="إضافة إيموجي 💡">💡</button>
              <button type="button" class="emoji-btn" data-emoji="🎬" aria-label="إضافة إيموجي 🎬">🎬</button>
              <button type="button" class="emoji-btn" data-emoji="➤" aria-label="إضافة إيموجي ➤">➤</button>
            </div>
          </div>
          <div class="num-presets-row">
            <span class="num-custom-label">أشكال جاهزة</span>
            <div class="num-presets" id="num-presets" role="group" aria-label="أشكال ترقيم جاهزة">
              <button type="button" class="chip-btn preset" data-tpl="{keycap} ">1️⃣ 2️⃣ 3️⃣</button>
              <button type="button" class="chip-btn preset" data-tpl="🔹 {n}. ">🔹 1.</button>
              <button type="button" class="chip-btn preset" data-tpl="📌 الدرس {n} - ">📌 الدرس 1 -</button>
              <button type="button" class="chip-btn preset" data-tpl="✅ {n}) ">✅ 1)</button>
              <button type="button" class="chip-btn preset" data-tpl="— ">— بدون رقم</button>
            </div>
          </div>
          <p class="num-custom-example" id="num-custom-example" aria-live="polite"></p>
          <p class="num-custom-hint">اكتب أي شيء تريده: <code>{n}</code> مكان الرقم (1، 2، 3…) · <code>{ar}</code> للأرقام العربية (١، ٢، ٣…) · <code>{keycap}</code> لأرقام إيموجي (1️⃣ 2️⃣ … وبعد 10 يرجع رقم عادي). ولو كتبت شكلًا بدون رموز مثل <code>📌 </code> هيتكرر قبل كل عنوان من غير أرقام.</p>
        </div>
        <p class="edit-hint">اضغط على أي عنوان لتعديله مباشرة · اسحب المقبض <span class="grip" aria-hidden="true">⋮⋮</span> لإعادة الترتيب · استخدم أيقونة الحذف لاستبعاد عنصر.</p>

        <div id="preview" class="preview" aria-label="معاينة القائمة"></div>

        <div id="tg-preview" class="tg-wrap" hidden>
          <div class="tg-chat" aria-label="معاينة شكل القائمة في تيليجرام">
            <div class="tg-bubble">
              <div id="tg-lines" class="tg-lines"></div>
              <div class="tg-meta">
                <span id="tg-time">12:00</span>
                <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M18 6 7 17l-5-5"/><path d="m22 10-7.5 7.5L13 16"/></svg>
              </div>
            </div>
          </div>
          <p class="tg-note">هكذا ستظهر القائمة عند لصقها في تيليجرام: الرقم ثم العنوان الأزرق — والعنوان الأزرق هو الرابط نفسه. هذه المعاينة للعرض فقط؛ للتعديل أو إعادة الترتيب ارجع إلى «تحرير القائمة».</p>
        </div>

        <div id="failed-box" class="failed-box" hidden>
          <div class="failed-head">
            <span class="failed-title">تعذّر جلب <b id="failed-count">0</b> من العناصر</span>
            <button id="retry-failed" class="retry-btn" type="button">
              <span class="spinner" aria-hidden="true"></span>
              <span id="retry-text">إعادة محاولة الفاشل فقط</span>
            </button>
          </div>
          <ul id="failed-list" class="failed-list" aria-label="الروابط التي تعذّر جلبها"></ul>
          <p class="hint">هذه الروابط لم يستطع البرنامج جلب عناوينها الآن (غالبًا بسبب انقطاع مؤقت في الاتصال). يمكنك إعادة محاولتها وحدها دون إعادة القائمة كلها.</p>
        </div>

        <details class="plain-box">
          <summary>عرض النص العادي للقائمة</summary>
          <textarea id="out" readonly dir="ltr"></textarea>
        </details>

        <div class="next-step">الخطوة التالية: انسخ القائمة والصقها في تيليجرام</div>
        <div class="copy-actions">
          <button id="copy-rich" type="button" title="اختصار: Ctrl+C">
            <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="9" y="9" width="12" height="12" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/></svg>
            <span>نسخ للصق في تيليجرام — الرابط داخل العنوان</span>
            <kbd class="kbd">Ctrl C</kbd>
          </button>
          <button id="copy" type="button">
            <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 7V5a2 2 0 0 1 2-2h12a2 2 0 0 1 2 2v2M9 20H7a2 2 0 0 1-2-2v-3M20 9h1a2 2 0 0 1 2 2v9a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2v-1"/></svg>
            نسخ كنص عادي
          </button>
        </div>
        <div class="export-row">
          <span class="export-label">تنزيل كملف:</span>
          <div class="export-btns">
            <button type="button" class="chip-btn" data-export="txt" title="ملف نصي مرقّم"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 3v12"/><path d="m7 11 5 5 5-5"/><path d="M5 21h14"/></svg>TXT</button>
            <button type="button" class="chip-btn" data-export="csv" title="جدول بعناوين وروابط"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 3v12"/><path d="m7 11 5 5 5-5"/><path d="M5 21h14"/></svg>CSV</button>
            <button type="button" class="chip-btn" data-export="md" title="نص Markdown"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 3v12"/><path d="m7 11 5 5 5-5"/><path d="M5 21h14"/></svg>MD</button>
            <button type="button" class="chip-btn" data-export="links" title="ملف بالروابط فقط، رابط في كل سطر"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 3v12"/><path d="m7 11 5 5 5-5"/><path d="M5 21h14"/></svg>الروابط فقط</button>
          </div>
        </div>
        <p class="hint">للصق القائمة في تيليجرام مع بقاء كل رابط داخل عنوانه، استخدم الزر الأول والصق النتيجة في تطبيق تيليجرام على الحاسوب أو في نسخة الويب. اختصارات: Ctrl+Enter لإنشاء القائمة، وCtrl+C لنسخ القائمة عند عدم تحديد نص.</p>
      </div>
      <div id="copy-src" class="copy-src" aria-hidden="true"></div>
    </section>

  </main>

  <p class="footer-note"><b>فهرسة</b> · Link Indexing — يعمل مع الروابط العامة فقط · لا يحتاج إلى تسجيل دخول · لا ينشر البرنامج أي شيء في تيليجرام بنفسه، بل تنسخ أنت النتيجة وتلصقها بنفسك · <b>اترك نافذة فهرسة السوداء مفتوحة أثناء الاستخدام</b> (هي التي تشغّل البرنامج)، وأغلقها عند الانتهاء. <button id="show-note" class="link-btn" type="button"__HIDE_NOTE__>شرح النافذة السوداء</button></p>
</div>

<div id="toast" class="toast" role="status" aria-live="polite">
  <span id="toast-text"></span>
  <button id="toast-action" type="button" hidden></button>
</div>

<script>
const $ = id => document.getElementById(id);
const AR_DIGITS = '٠١٢٣٤٥٦٧٨٩';
const THEME_KEY = 'fahrasa-theme';

let mode = 'youtube';
let ytLang = 'ar';
let numStyle = 'western';   // western | arabic | none | custom
let numSep = '. ';          // '. ' | ' - ' | ') ' | ': '
let numCustomTpl = '{n}. '; // قالب الترقيم المخصص: {n} {ar} {keycap}
let items = [];             // {uid, title, link, order, failed}
let uidSeq = 1;
let lastDeleted = null;     // {item, index}
let progressTimer = null;
let toastTimer = null;
let dragState = null;
let viewMode = 'edit';       // edit | tg
let goState = {ok: false, msg: ''};

/* ---------- أدوات مساعدة ---------- */
function esc(s){
  return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
}
function visibleItems(){ return items.filter(x => !x.failed); }
function fmtNum(n){
  const s = String(n);
  return numStyle === 'arabic' ? s.replace(/\d/g, d => AR_DIGITS[+d]) : s;
}
const KEYCAP = {1:'1️⃣',2:'2️⃣',3:'3️⃣',4:'4️⃣',5:'5️⃣',6:'6️⃣',7:'7️⃣',8:'8️⃣',9:'9️⃣',10:'🔟'};
function customPrefix(n){
  const tpl = numCustomTpl;
  if (!tpl) return '';
  const west = String(n);
  const ar = west.replace(/\d/g, d => AR_DIGITS[+d]);
  return tpl
    .replace(/\{n\}/gi, west)
    .replace(/\{ar\}/gi, ar)
    .replace(/\{keycap\}/gi, n <= 10 ? KEYCAP[n] : west + '.');
}
function numPrefix(n){
  if (numStyle === 'none') return '';
  if (numStyle === 'custom') return customPrefix(n);
  return fmtNum(n) + numSep;
}
function setStatus(kind, text){
  const el = $('status');
  if (!text) { el.className = 'status'; el.textContent = ''; return; }
  el.className = 'status show ' + kind;
  el.textContent = text;
}

/* ---------- التحقق الفوري من المدخلات ---------- */
const TG_LINK_RE = /^(?:https?:\/\/)?(?:t\.me|telegram\.me|telegram\.dog)\/(?:s\/)?([A-Za-z][A-Za-z0-9_]*)\/(\d+)(?:[/?#].*)?$/i;

function parseTgLink(raw){
  const s = (raw || '').trim().replace(/^<+/, '').replace(/>+$/, '').trim();
  const m = TG_LINK_RE.exec(s);
  if (!m) return null;
  return {channel: m[1], post: parseInt(m[2], 10)};
}
function classifyLink(raw){
  const s = (raw || '').trim().replace(/^<+/, '').replace(/>+$/, '').trim();
  if (!s) return {err: 'سطر فارغ'};
  const tg = parseTgLink(s);
  if (tg) return {key: 'tg:' + tg.channel.toLowerCase() + '/' + tg.post};
  let u;
  try { u = new URL(/^https?:\/\//i.test(s) ? s : 'https://' + s); }
  catch (e) { return {err: 'ليس رابطًا صحيحًا'}; }
  const host = (u.hostname || '').toLowerCase();
  if (!(host === 'youtu.be' || host === 'youtube.com' || host.endsWith('.youtube.com')))
    return {err: 'ليس رابط منشور تيليجرام عام أو فيديو يوتيوب'};
  const list = u.searchParams.get('list');
  const v = u.searchParams.get('v');
  if (list && !v) return {err: 'روابط قوائم التشغيل غير مدعومة هنا؛ استخدم وضع «يوتيوب».'};
  let vid = '';
  if (host === 'youtu.be') vid = (u.pathname || '').replace(/^\/+/, '').split('/')[0];
  else if (v && /^[A-Za-z0-9_-]{11}$/.test(v)) vid = v;
  else {
    const m = /^\/(?:shorts|embed|live|v)\/([A-Za-z0-9_-]{11})(?:[/?#]|$)/.exec(u.pathname || '');
    if (m) vid = m[1];
  }
  if (!vid || !/^[A-Za-z0-9_-]{11}$/.test(vid)) return {err: 'رابط يوتيوب غير مكتمل'};
  return {key: 'yt:' + vid};
}
function validateLinksInput(){
  const rawLines = $('links-input').value.split(/\r\n|\r|\n/);
  const errors = [];
  const seen = new Set();
  let total = 0, valid = 0, dups = 0;
  rawLines.forEach((line, i) => {
    const s = line.trim();
    if (!s) return;
    total++;
    const r = classifyLink(s);
    if (r.err){ errors.push({line: i + 1, msg: r.err}); return; }
    if (seen.has(r.key)){ dups++; return; }
    seen.add(r.key);
    valid++;
  });
  return {total, valid, dups, errors};
}
function validateLinksForGo(){
  const v = validateLinksInput();
  if (!v.total) return {ok: false, msg: 'الصق رابطًا واحدًا على الأقل — رابط في كل سطر.', errors: [], total: 0};
  if (v.errors.length){
    const n = v.errors.length;
    return {
      ok: false, errors: v.errors, total: v.total, valid: v.valid,
      msg: 'صحّح ' + (n === 1 ? 'السطر غير الصالح' : 'الأسطر غير الصالحة') + ' أولًا (' + n + ') قبل إنشاء القائمة.'
    };
  }
  let msg = 'جاهز — ' + (v.valid === 1 ? 'رابط واحد صالح' : v.valid + ' روابط صالحة');
  if (v.dups) msg += ' (سيُحذف ' + v.dups + ' رابط مكرر تلقائيًا)';
  return {ok: true, msg: msg + '.', errors: [], total: v.total, valid: v.valid, dups: v.dups};
}
function validateYoutubeInput(){
  const raw = $('yt-url').value.trim().replace(/^["']|["']$/g, '');
  if (!raw) return {ok: false, msg: 'الصق رابط قائمة تشغيل يوتيوب للبدء.'};
  let u;
  try { u = new URL(/^https?:\/\//i.test(raw) ? raw : 'https://' + raw); }
  catch (e) { return {ok: false, msg: 'يرجى إدخال رابط صحيح من يوتيوب (يبدأ بـ youtube.com أو youtu.be).'}; }
  const host = (u.hostname || '').toLowerCase();
  if (!(host === 'youtu.be' || host === 'youtube.com' || host.endsWith('.youtube.com')))
    return {ok: false, msg: 'يرجى إدخال رابط صحيح من يوتيوب (يبدأ بـ youtube.com أو youtu.be).'};
  if (!u.searchParams.get('list'))
    return {ok: false, msg: 'الرابط لا يحتوي على قائمة تشغيل — الصق رابطًا يظهر فيه list= (مثل youtube.com/playlist?list=...).'};
  return {ok: true, msg: 'جاهز — سيتم جلب عناوين فيديوهات قائمة التشغيل.'};
}
function validateTelegramInput(){
  const f = $('tg-first').value.trim();
  const l = $('tg-last').value.trim();
  if (!f && !l) return {ok: false, msg: 'أدخل رابط أول منشور ورابط آخر منشور في السلسلة.'};
  if (!f) return {ok: false, msg: 'أدخل رابط أول منشور في السلسلة.'};
  if (!l) return {ok: false, msg: 'أدخل رابط آخر منشور في السلسلة.'};
  const a = parseTgLink(f), b = parseTgLink(l);
  if (!a) return {ok: false, msg: 'رابط أول منشور غير صحيح — الصيغة: https://t.me/ChannelName/123'};
  if (!b) return {ok: false, msg: 'رابط آخر منشور غير صحيح — الصيغة: https://t.me/ChannelName/123'};
  if (a.channel.toLowerCase() !== b.channel.toLowerCase())
    return {ok: false, msg: 'الرابطان من قناتين مختلفتين — يجب أن يكونا من القناة نفسها.'};
  if (b.post < a.post) return {ok: false, msg: 'رابط آخر منشور يجب أن يكون بعد رابط أول منشور.'};
  const total = b.post - a.post + 1;
  if (total > 500) return {ok: false, msg: 'النطاق ' + total + ' منشورًا — الحد الأقصى 500 منشور في المرة الواحدة.'};
  if (total === 1) return {ok: true, msg: 'جاهز — منشور واحد فقط.'};
  return {ok: true, msg: 'جاهز — عدد المنشورات: ' + total + ' (من ' + a.post + ' إلى ' + b.post + ').'};
}
function renderLinksFeedback(res){
  const box = $('links-feedback');
  const ta = $('links-input');
  if (mode !== 'links' || !res.errors || !res.errors.length){
    box.hidden = true;
    ta.classList.remove('invalid');
    return;
  }
  box.hidden = false;
  ta.classList.add('invalid');
  $('links-summary').textContent = 'يوجد ' + res.errors.length + ' سطر غير صالح — صحّحه أو احذفه:';
  const ul = $('links-errors');
  ul.innerHTML = '';
  res.errors.slice(0, 8).forEach(err => {
    const li = document.createElement('li');
    const b = document.createElement('b');
    b.textContent = 'السطر ' + err.line + ': ';
    li.appendChild(b);
    li.appendChild(document.createTextNode(err.msg));
    ul.appendChild(li);
  });
  if (res.errors.length > 8){
    const li = document.createElement('li');
    li.textContent = 'و' + (res.errors.length - 8) + ' أسطر أخرى غير صالحة.';
    ul.appendChild(li);
  }
}
function refreshGoButton(){
  const btn = $('go');
  btn.disabled = btn.classList.contains('loading') || !goState.ok;
}
function updateGoState(){
  let res;
  if (mode === 'youtube') res = validateYoutubeInput();
  else if (mode === 'telegram') res = validateTelegramInput();
  else res = validateLinksForGo();
  goState = res;
  const hint = $('go-hint');
  hint.textContent = res.msg || '';
  hint.className = 'go-hint' + (res.ok ? '' : ' err');
  renderLinksFeedback(res);
  refreshGoButton();
}

/* ---------- صيغ الإخراج ---------- */
function plainText(){
  return visibleItems().map((e, i) => numPrefix(i + 1) + e.title + '\n' + e.link).join('\n\n');
}
function richHtml(){
  return visibleItems().map((e, i) =>
    esc(numPrefix(i + 1)) + '<a href="' + esc(e.link) + '" target="_blank" rel="noopener">' + esc(e.title) + '</a>'
  ).join('<br>');
}
function mdText(){
  return visibleItems().map((e, i) => {
    const t = e.title.replace(/\[/g, '\\[').replace(/\]/g, '\\]');
    const p = numPrefix(i + 1);
    return (p ? p : '- ') + '[' + t + '](' + e.link + ')';
  }).join('\n');
}
function csvText(){
  const q = v => '"' + String(v).replace(/"/g, '""') + '"';
  const rows = [['#', 'العنوان', 'الرابط'].map(q).join(',')];
  visibleItems().forEach((e, i) => rows.push([i + 1, e.title, e.link].map(q).join(',')));
  return '\uFEFF' + rows.join('\r\n') + '\r\n';
}
function linksText(){
  return visibleItems().map(e => e.link).join('\r\n') + '\r\n';
}
function updateOutputs(){
  $('out').value = plainText();
}
function updateCount(){
  const badge = $('count-badge');
  badge.textContent = 'عدد الدروس: ' + visibleItems().length;
  badge.hidden = false;
}

/* ---------- التوست ---------- */
function showToast(text, actionLabel, actionFn){
  const t = $('toast');
  $('toast-text').textContent = text;
  const b = $('toast-action');
  if (actionLabel){
    b.hidden = false;
    b.textContent = actionLabel;
    b.onclick = () => { actionFn(); };
  } else {
    b.hidden = true;
  }
  t.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(hideToast, 6500);
}
function hideToast(){
  $('toast').classList.remove('show');
  clearTimeout(toastTimer);
}

/* ---------- المعاينة ---------- */
function renderFailed(){
  const failed = items.filter(x => x.failed);
  const box = $('failed-box');
  if (!failed.length){
    box.hidden = true;
    $('failed-list').innerHTML = '';
    return;
  }
  box.hidden = false;
  $('failed-count').textContent = failed.length;
  const ul = $('failed-list');
  ul.innerHTML = '';
  failed.forEach(x => {
    const li = document.createElement('li');
    li.textContent = x.link;
    ul.appendChild(li);
  });
}

/* ---------- معاينة شكل الرسالة في تيليجرام ---------- */
function renderTgPreview(){
  const box = $('tg-lines');
  box.innerHTML = '';
  const vis = visibleItems();
  if (!vis.length){
    const d = document.createElement('div');
    d.className = 'tg-line';
    d.style.color = 'var(--tg-meta)';
    d.textContent = 'لا توجد عناصر لعرضها.';
    box.appendChild(d);
    return;
  }
  vis.forEach((e, i) => {
    const line = document.createElement('div');
    line.className = 'tg-line';
    line.dir = 'auto';
    const p = numPrefix(i + 1);
    if (p){
      const n = document.createElement('span');
      n.className = 'tg-num';
      n.textContent = p;
      line.appendChild(n);
    }
    const t = document.createElement('span');
    t.className = 'tg-link';
    t.textContent = e.title;
    line.appendChild(t);
    box.appendChild(line);
  });
  const d = new Date();
  $('tg-time').textContent = String(d.getHours()).padStart(2, '0') + ':' + String(d.getMinutes()).padStart(2, '0');
}
function syncView(){
  const tg = viewMode === 'tg';
  $('result-body').classList.toggle('tg-mode', tg);
  $('tg-preview').hidden = !tg;
  document.querySelectorAll('#view-seg .seg').forEach(b => {
    const on = b.dataset.view === viewMode;
    b.classList.toggle('active', on);
    b.setAttribute('aria-pressed', on ? 'true' : 'false');
  });
  if (tg) renderTgPreview();
}
document.querySelectorAll('#view-seg .seg').forEach(b => {
  b.addEventListener('click', () => { viewMode = b.dataset.view; syncView(); });
});

function buildRow(e, i){
  const row = document.createElement('div');
  row.className = 'lesson-row';
  row.dataset.uid = e.uid;
  row.setAttribute('role', 'listitem');

  const handle = document.createElement('button');
  handle.type = 'button';
  handle.className = 'drag-handle';
  handle.title = 'اسحب لإعادة الترتيب (أو استخدم السهمين لأعلى/لأسفل)';
  handle.setAttribute('aria-label', 'إعادة ترتيب الدرس: ' + e.title);
  handle.innerHTML = '<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><circle cx="9" cy="6" r="1.7"/><circle cx="15" cy="6" r="1.7"/><circle cx="9" cy="12" r="1.7"/><circle cx="15" cy="12" r="1.7"/><circle cx="9" cy="18" r="1.7"/><circle cx="15" cy="18" r="1.7"/></svg>';
  handle.addEventListener('pointerdown', ev => startDrag(ev, row, handle));
  handle.addEventListener('keydown', ev => onHandleKey(ev, row));

  const num = document.createElement('span');
  num.className = 'lesson-num';
  const pfx = numPrefix(i + 1).trim();
  num.textContent = pfx;
  num.hidden = !pfx;
  num.dir = numStyle === 'custom' ? 'auto' : 'ltr';

  const title = document.createElement('div');
  title.className = 'lesson-title';
  title.contentEditable = 'true';
  title.setAttribute('role', 'textbox');
  title.setAttribute('aria-label', 'عنوان الدرس — اضغط للتعديل');
  title.setAttribute('dir', 'auto');
  title.spellcheck = false;
  title.title = 'اضغط لتعديل العنوان';
  title.textContent = e.title;
  title.addEventListener('focus', () => { title.dataset.orig = e.title; });
  title.addEventListener('input', () => {
    e.title = title.textContent.replace(/[\r\n]+/g, ' ');
    updateOutputs();
  });
  title.addEventListener('keydown', ev => {
    if (ev.key === 'Enter'){ ev.preventDefault(); title.blur(); }
    else if (ev.key === 'Escape'){
      ev.preventDefault();
      e.title = title.dataset.orig || e.title;
      title.textContent = e.title;
      updateOutputs();
      title.blur();
    }
  });
  title.addEventListener('paste', ev => {
    ev.preventDefault();
    const txt = ((ev.clipboardData || window.clipboardData).getData('text/plain') || '').replace(/\s+/g, ' ');
    document.execCommand('insertText', false, txt);
  });
  title.addEventListener('blur', () => {
    const clean = title.textContent.replace(/\s+/g, ' ').trim();
    const fallback = (title.dataset.orig || '').trim();
    e.title = clean || fallback || e.title;
    if (title.textContent !== e.title) title.textContent = e.title;
    updateOutputs();
  });

  const actions = document.createElement('div');
  actions.className = 'row-actions';
  const open = document.createElement('a');
  open.className = 'row-btn';
  open.href = e.link;
  open.target = '_blank';
  open.rel = 'noopener';
  open.title = 'فتح الرابط في تبويب جديد';
  open.setAttribute('aria-label', 'فتح الرابط: ' + e.title);
  open.innerHTML = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M18 13v6a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h6"/><path d="M15 3h6v6"/><path d="M10 14 21 3"/></svg>';
  const del = document.createElement('button');
  del.type = 'button';
  del.className = 'row-btn del';
  del.title = 'حذف العنصر';
  del.setAttribute('aria-label', 'حذف العنصر: ' + e.title);
  del.innerHTML = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 6h18"/><path d="M8 6V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6M14 11v6"/></svg>';
  del.addEventListener('click', () => deleteItem(e.uid));
  actions.appendChild(open);
  actions.appendChild(del);

  row.appendChild(handle);
  row.appendChild(num);
  row.appendChild(title);
  row.appendChild(actions);
  return row;
}

function renderPreview(){
  const box = $('preview');
  const vis = visibleItems();
  box.innerHTML = '';
  if (!vis.length){
    const empty = document.createElement('div');
    empty.className = 'preview-empty';
    empty.textContent = items.some(x => x.failed)
      ? 'لم يُجلب أي عنوان بعد. استخدم زر «إعادة محاولة الفاشل فقط» بالأسفل.'
      : 'لا توجد عناصر في القائمة. أعد إنشاء القائمة أو استرجع العنصر المحذوف.';
    box.appendChild(empty);
  } else {
    const list = document.createElement('div');
    list.className = 'lesson-list';
    list.id = 'lesson-list';
    list.setAttribute('role', 'list');
    vis.forEach((e, i) => list.appendChild(buildRow(e, i)));
    box.appendChild(list);
  }
  updateOutputs();
  updateCount();
  renderFailed();
  if (viewMode === 'tg') renderTgPreview();
}

/* ---------- الحذف مع التراجع ---------- */
function deleteItem(uid){
  const idx = items.findIndex(x => x.uid === uid);
  if (idx < 0) return;
  lastDeleted = {item: items[idx], index: idx};
  items.splice(idx, 1);
  renderPreview();
  showToast('تم حذف الدرس من القائمة', 'تراجع', undoDelete);
}
function undoDelete(){
  if (!lastDeleted) return;
  const {item, index} = lastDeleted;
  lastDeleted = null;
  items.splice(Math.min(index, items.length), 0, item);
  renderPreview();
  hideToast();
  setStatus('ok', 'تم استرجاع الدرس المحذوف.');
}

/* ---------- السحب وإعادة الترتيب ---------- */
function startDrag(ev, row, handle){
  if (ev.pointerType === 'mouse' && ev.button !== 0) return;
  ev.preventDefault();
  dragState = {row, handle, pointerId: ev.pointerId, startY: ev.clientY, moved: false};
  try { handle.setPointerCapture(ev.pointerId); } catch (err) {}
  row.classList.add('dragging');
  document.body.classList.add('dragging-row');
}
function onDragMove(ev){
  if (!dragState || ev.pointerId !== dragState.pointerId) return;
  const y = ev.clientY;
  if (Math.abs(y - dragState.startY) > 4) dragState.moved = true;
  const box = $('preview');
  const list = $('lesson-list');
  if (!list) return;
  ev.preventDefault();
  const br = box.getBoundingClientRect();
  if (y < br.top + 46) box.scrollTop -= 12;
  else if (y > br.bottom - 46) box.scrollTop += 12;
  const rows = Array.from(list.querySelectorAll('.lesson-row:not(.dragging)'));
  let before = null;
  for (const r of rows){
    const rc = r.getBoundingClientRect();
    if (y < rc.top + rc.height / 2){ before = r; break; }
  }
  if (before) list.insertBefore(dragState.row, before);
  else list.appendChild(dragState.row);
}
function onDragEnd(ev){
  if (!dragState) return;
  if (ev && ev.pointerId !== undefined && ev.pointerId !== dragState.pointerId) return;
  const {row, handle, moved, pointerId} = dragState;
  dragState = null;
  row.classList.remove('dragging');
  document.body.classList.remove('dragging-row');
  try { handle.releasePointerCapture(pointerId); } catch (err) {}
  if (moved) commitOrderFromDom();
}
function onHandleKey(ev, row){
  if (ev.key !== 'ArrowUp' && ev.key !== 'ArrowDown') return;
  ev.preventDefault();
  const list = $('lesson-list');
  if (!list) return;
  if (ev.key === 'ArrowUp' && row.previousElementSibling) list.insertBefore(row, row.previousElementSibling);
  else if (ev.key === 'ArrowDown' && row.nextElementSibling) list.insertBefore(row.nextElementSibling, row);
  else return;
  row.scrollIntoView({block: 'nearest'});
  commitOrderFromDom();
}
function commitOrderFromDom(){
  const list = $('lesson-list');
  if (!list) return;
  const uids = Array.from(list.querySelectorAll('.lesson-row')).map(r => Number(r.dataset.uid));
  const byUid = new Map(items.map(x => [x.uid, x]));
  const vis = uids.map(u => byUid.get(u)).filter(Boolean);
  if (!vis.length) return;
  let k = 0;
  items = items.map(x => (x.failed ? x : vis[k++]));
  updateOutputs();
}
document.addEventListener('pointermove', onDragMove);
document.addEventListener('pointerup', onDragEnd);
document.addEventListener('pointercancel', onDragEnd);

/* ---------- الترقيم والفاصل ---------- */
function updateCustomExample(){
  const ex = $('num-custom-example');
  const first = visibleItems()[0];
  const sample = first ? first.title : 'عنوان الدرس';
  const p = numPrefix(1).trim();
  ex.textContent = '';
  if (!numCustomTpl){
    ex.textContent = 'اكتب شكلًا في الخانة أعلاه (أو اختر شكلًا جاهزًا) — لو تركتها فاضية مش هيتحط أي ترقيم.';
    return;
  }
  ex.appendChild(document.createTextNode('هيظهر بهذا الشكل: '));
  const b = document.createElement('b');
  b.textContent = p ? p + ' ' + sample : sample;
  ex.appendChild(b);
}
function syncNumberUI(){
  document.querySelectorAll('#num-seg .seg').forEach(b => {
    const on = b.dataset.num === numStyle;
    b.classList.toggle('active', on);
    b.setAttribute('aria-pressed', on ? 'true' : 'false');
  });
  const none = numStyle === 'none';
  const custom = numStyle === 'custom';
  const sepOff = none || custom;
  document.querySelectorAll('#sep-seg .seg').forEach(b => {
    const on = b.dataset.sep === numSep;
    b.classList.toggle('active', on && !sepOff);
    b.setAttribute('aria-pressed', on && !sepOff ? 'true' : 'false');
    b.disabled = sepOff;
  });
  $('sep-seg').style.opacity = sepOff ? '.45' : '';
  $('sep-seg').title = none ? 'الفاصل يُستخدم مع الترقيم فقط'
    : (custom ? 'الفاصل جزء من الشكل المخصص — اكتبه داخل الخانة' : '');
  $('num-custom-box').hidden = !custom;
  $('result-body').classList.toggle('custom-num', custom);
  const input = $('num-custom-input');
  if (input.value !== numCustomTpl) input.value = numCustomTpl;
  document.querySelectorAll('#num-presets .preset').forEach(b => {
    b.classList.toggle('active', b.dataset.tpl === numCustomTpl);
  });
  if (custom) updateCustomExample();
}
document.querySelectorAll('#num-seg .seg').forEach(b => {
  b.addEventListener('click', () => {
    numStyle = b.dataset.num;
    syncNumberUI();
    if (numStyle === 'custom'){
      const input = $('num-custom-input');
      input.focus();
      input.select();
    }
    if (items.length) renderPreview();
  });
});
document.querySelectorAll('#sep-seg .seg').forEach(b => {
  b.addEventListener('click', () => {
    if (b.disabled) return;
    numSep = b.dataset.sep;
    syncNumberUI();
    if (items.length) renderPreview();
  });
});
$('num-custom-input').addEventListener('input', () => {
  numCustomTpl = $('num-custom-input').value.replace(/[\r\n]+/g, ' ').slice(0, 48);
  syncNumberUI();
  if (items.length) renderPreview();
});
function insertAtCaret(input, text){
  const start = input.selectionStart == null ? input.value.length : input.selectionStart;
  const end = input.selectionEnd == null ? input.value.length : input.selectionEnd;
  input.value = input.value.slice(0, start) + text + input.value.slice(end);
  const pos = start + text.length;
  input.focus();
  try { input.setSelectionRange(pos, pos); } catch (e) {}
  input.dispatchEvent(new Event('input', {bubbles: true}));
}
document.querySelectorAll('#num-emoji .emoji-btn').forEach(b => {
  b.addEventListener('click', () => insertAtCaret($('num-custom-input'), b.dataset.emoji + ' '));
});
document.querySelectorAll('#num-presets .preset').forEach(b => {
  b.addEventListener('click', () => {
    numCustomTpl = b.dataset.tpl;
    numStyle = 'custom';
    syncNumberUI();
    if (items.length) renderPreview();
    const input = $('num-custom-input');
    input.focus();
    try { input.setSelectionRange(input.value.length, input.value.length); } catch (e) {}
  });
});

/* ---------- الوضع الفاتح/الداكن ---------- */
function applyTheme(t){
  document.documentElement.dataset.theme = t;
  const meta = document.querySelector('meta[name="theme-color"]');
  if (meta) meta.setAttribute('content', t === 'light' ? '#f7f4ee' : '#070b22');
  const btn = $('theme-btn');
  if (btn){
    const light = t === 'light';
    btn.setAttribute('aria-label', light ? 'التبديل إلى الوضع الداكن' : 'التبديل إلى الوضع الفاتح');
    btn.title = light ? 'الوضع الداكن' : 'الوضع الفاتح';
    btn.setAttribute('aria-pressed', light ? 'true' : 'false');
  }
}
$('theme-btn').addEventListener('click', () => {
  const next = document.documentElement.dataset.theme === 'light' ? 'dark' : 'light';
  applyTheme(next);
  try { localStorage.setItem(THEME_KEY, next); } catch (e) {}
});
applyTheme(document.documentElement.dataset.theme === 'light' ? 'light' : 'dark');

/* ---------- ملاحظة النافذة السوداء ---------- */
const NOTE_KEY = 'fahrasa-console-note-v2';
(function initConsoleNote(){
  const note = $('console-note');
  function setNote(show, persist){
    note.hidden = !show;
    if (!persist) return;
    try {
      if (show) localStorage.removeItem(NOTE_KEY);
      else localStorage.setItem(NOTE_KEY, 'hidden');
    } catch (e) {}
  }
  try { if (localStorage.getItem(NOTE_KEY) === 'hidden') setNote(false, false); } catch (e) {}
  $('console-note-close').addEventListener('click', () => {
    setNote(false, true);
    showToast('أُخفيت الملاحظة. لإظهارها مرة أخرى اضغط «شرح النافذة السوداء» أسفل الصفحة.', 'تراجع', () => {
      setNote(true, true);
      hideToast();
    });
  });
  $('show-note').addEventListener('click', () => {
    setNote(true, true);
    hideToast();
    note.scrollIntoView({behavior: 'smooth', block: 'center'});
  });
  window.addEventListener('storage', ev => {
    if (ev.key === NOTE_KEY) setNote(ev.newValue !== 'hidden', false);
  });
})();

/* ---------- المصدر والنتيجة ---------- */
function resetResult(msg){
  items = [];
  lastDeleted = null;
  hideToast();
  viewMode = 'edit';
  syncView();
  $('view-seg').hidden = true;
  $('result-body').hidden = true;
  $('empty-state').hidden = false;
  $('count-badge').hidden = true;
  $('preview').innerHTML = '';
  $('out').value = '';
  $('failed-box').hidden = true;
  setStatus(msg ? 'info' : '', msg || '');
}

function syncMode(){
  document.querySelectorAll('#mode-seg .seg').forEach(b => {
    const on = b.dataset.mode === mode;
    b.classList.toggle('active', on);
    b.setAttribute('aria-pressed', on ? 'true' : 'false');
  });
  $('yt-box').hidden = mode !== 'youtube';
  $('tg-box').hidden = mode !== 'telegram';
  $('links-box').hidden = mode !== 'links';
}

document.querySelectorAll('#mode-seg .seg').forEach(b => {
  b.addEventListener('click', () => { mode = b.dataset.mode; syncMode(); updateGoState(); resetResult(); });
});

document.querySelectorAll('#yt-lang-seg .seg').forEach(b => {
  b.addEventListener('click', () => {
    ytLang = b.dataset.lang;
    document.querySelectorAll('#yt-lang-seg .seg').forEach(x => {
      const on = x === b;
      x.classList.toggle('active', on);
      x.setAttribute('aria-pressed', on ? 'true' : 'false');
    });
    resetResult();
  });
});

['yt-url', 'tg-first', 'tg-last', 'links-input'].forEach(id => {
  $(id).addEventListener('input', () => {
    updateGoState();
    if (items.length) resetResult('تم تعديل المدخلات؛ أعد إنشاء القائمة لتحديث النتيجة.');
  });
});
['yt-url', 'tg-first', 'tg-last'].forEach(id => {
  $(id).addEventListener('keydown', e => { if (e.key === 'Enter'){ e.preventDefault(); $('go').click(); } });
});
syncMode();
syncNumberUI();
syncView();
updateGoState();

async function pollProgress(){
  try {
    const r = await fetch('/api/progress');
    const p = await r.json();
    if (!p.active) return;
    if (p.total > 0 && p.stage === 'telegram'){
      setStatus('info', 'جارٍ جلب المنشورات من تيليجرام: ' + p.done + ' من ' + p.total + '...');
    } else if (p.total > 0 && p.stage === 'links'){
      setStatus('info', 'جارٍ جلب عناوين الروابط: ' + p.done + ' من ' + p.total + '...');
    }
  } catch (e) {}
}

/* ---------- استدعاء الخادم ---------- */
async function postGenerate(body){
  let r;
  try {
    r = await fetch('/api/generate', {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body)});
  } catch (err) {
    throw new Error('NETWORK');
  }
  let j;
  try { j = await r.json(); }
  catch (err) { throw new Error('حدثت مشكلة غير متوقعة. يرجى المحاولة مرة أخرى.'); }
  if (!j.ok) throw new Error(j.error || 'حدثت مشكلة غير متوقعة. يرجى المحاولة مرة أخرى.');
  return j;
}
function errorText(e){
  const m = (e && e.message) ? e.message : '';
  if (m === 'NETWORK') return 'تعذّر الاتصال بالبرنامج. تأكد من أن نافذة البرنامج ما زالت مفتوحة ثم أعد المحاولة.';
  return m || 'حدثت مشكلة غير متوقعة. يرجى المحاولة مرة أخرى.';
}
function setGoBusy(busy, label){
  const btn = $('go');
  btn.classList.toggle('loading', busy);
  if (busy) btn.disabled = true;
  $('go-text').textContent = label || 'إنشاء القائمة';
  refreshGoButton();
}

/* ---------- إنشاء القائمة ---------- */
$('go').addEventListener('click', async () => {
  if ($('go').disabled) return;
  const body = {mode, fmt: 'plain'};
  if (mode === 'youtube'){
    body.url = $('yt-url').value.trim();
    body.yt_lang = ytLang;
    if (!body.url){ setStatus('error', 'يرجى إدخال رابط قائمة التشغيل على يوتيوب أولًا.'); $('yt-url').focus(); return; }
  } else if (mode === 'telegram'){
    body.first = $('tg-first').value.trim();
    body.last = $('tg-last').value.trim();
    if (!body.first || !body.last){ setStatus('error', 'يرجى إدخال رابطي أول منشور وآخر منشور في السلسلة.'); return; }
  } else {
    body.links = $('links-input').value.trim();
    if (!body.links){ setStatus('error', 'يرجى لصق رابط واحد على الأقل (رابط في كل سطر).'); $('links-input').focus(); return; }
  }

  setGoBusy(true, 'جارٍ إنشاء القائمة...');
  setStatus('info', 'جارٍ جلب العناوين وإنشاء القائمة، يرجى الانتظار...');
  progressTimer = setInterval(pollProgress, 350);

  try {
    const j = await postGenerate(body);
    items = [];
    (j.entries || []).forEach(e => items.push({
      uid: uidSeq++, title: e.title, link: e.link, order: Number(e.order || 0), failed: false
    }));
    (j.failed || []).forEach(f => items.push({
      uid: uidSeq++, title: '', link: f.link, order: Number(f.order || 0), failed: true
    }));
    items.sort((a, b) => a.order - b.order);
    lastDeleted = null;
    hideToast();

    $('empty-state').hidden = true;
    $('result-body').hidden = false;
    $('view-seg').hidden = false;
    viewMode = 'edit';
    syncView();
    renderPreview();

    let msg = 'تم إنشاء القائمة بنجاح — اضغط «نسخ للصق في تيليجرام» ثم الصقها في تيليجرام.';
    if (j.skipped) msg += ' تم تخطي ' + j.skipped + ' عنصر لعدم وجود عنوان له أو لكونه خاصًا.';
    if ((j.failed || []).length) msg += ' تعذّر جلب ' + j.failed.length + ' من العناصر — يمكنك إعادة محاولة الفاشل فقط.';
    setStatus('ok', msg);

    if (window.matchMedia('(max-width: 920px)').matches){
      $('result-panel').scrollIntoView({behavior: 'smooth', block: 'start'});
    }
  } catch (e) {
    resetResult();
    setStatus('error', errorText(e));
  } finally {
    clearInterval(progressTimer);
    progressTimer = null;
    setGoBusy(false);
  }
});

/* ---------- إعادة محاولة العناصر الفاشلة فقط ---------- */
$('retry-failed').addEventListener('click', async () => {
  const failed = items.filter(x => x.failed);
  if (!failed.length) return;
  const btn = $('retry-failed');
  if (btn.disabled) return;
  btn.disabled = true;
  btn.classList.add('loading');
  $('retry-text').textContent = 'جارٍ إعادة المحاولة...';
  setStatus('info', 'جارٍ إعادة محاولة جلب ' + failed.length + ' عنصر...');
  progressTimer = setInterval(pollProgress, 350);
  try {
    const j = await postGenerate({mode: 'links', fmt: 'plain', links: failed.map(x => x.link).join('\n')});
    const map = new Map();
    (j.entries || []).forEach(e => map.set(e.link, e.title));
    let fixed = 0;
    failed.forEach(x => {
      if (map.has(x.link)){ x.title = map.get(x.link); x.failed = false; fixed++; }
    });
    renderPreview();
    const rest = items.filter(x => x.failed).length;
    if (!rest) setStatus('ok', 'تم جلب جميع العناصر الفاشلة (' + fixed + ') وإضافتها إلى القائمة بنفس ترتيبها.');
    else if (fixed) setStatus('ok', 'تم جلب ' + fixed + ' عنصر من الفاشلة، وما زال ' + rest + ' عنصر تعذّر جلبه.');
    else setStatus('error', 'لم يتمكن البرنامج من جلب أي من العناصر الفاشلة. تأكد من اتصالك بالإنترنت وأن الروابط ما زالت متاحة، ثم أعد المحاولة.');
  } catch (e) {
    setStatus('error', errorText(e));
  } finally {
    clearInterval(progressTimer);
    progressTimer = null;
    btn.disabled = false;
    btn.classList.remove('loading');
    $('retry-text').textContent = 'إعادة محاولة الفاشل فقط';
  }
});

/* ---------- النسخ ---------- */
$('copy-rich').addEventListener('click', async () => {
  if (!visibleItems().length){ setStatus('info', 'أنشئ القائمة أولًا، ثم انسخ النتيجة من هنا.'); return; }
  try {
    const item = new ClipboardItem({
      'text/html': new Blob([richHtml()], {type: 'text/html'}),
      'text/plain': new Blob([plainText()], {type: 'text/plain'})
    });
    await navigator.clipboard.write([item]);
    setStatus('ok', 'تم النسخ بنجاح مع بقاء كل رابط داخل عنوانه. الصق النتيجة الآن في تطبيق تيليجرام على الحاسوب أو في نسخة الويب.');
  } catch (e) {
    const src = $('copy-src');
    src.innerHTML = richHtml();
    const range = document.createRange();
    range.selectNodeContents(src);
    const sel = window.getSelection();
    sel.removeAllRanges();
    sel.addRange(range);
    let ok = false;
    try { ok = document.execCommand('copy'); } catch (err) {}
    sel.removeAllRanges();
    src.innerHTML = '';
    if (ok){
      setStatus('ok', 'تم النسخ بنجاح مع بقاء كل رابط داخل عنوانه. الصق النتيجة الآن في تطبيق تيليجرام على الحاسوب أو في نسخة الويب.');
    } else {
      setStatus('error', 'تعذّر النسخ التلقائي. يمكنك تحديد عناوين القائمة من المعاينة ونسخها يدويًا.');
    }
  }
});

$('copy').addEventListener('click', async () => {
  if (!visibleItems().length){ setStatus('info', 'أنشئ القائمة أولًا، ثم انسخ النتيجة من هنا.'); return; }
  const text = plainText();
  try { await navigator.clipboard.writeText(text); }
  catch (e) {
    const out = $('out');
    out.value = text;
    out.select();
    document.execCommand('copy');
  }
  setStatus('ok', 'تم نسخ القائمة كنص عادي بنجاح، بحيث يظهر كل عنوان وتحته رابطه.');
});

/* ---------- التصدير كملف ---------- */
function download(name, text, mime){
  const blob = new Blob([text], {type: mime + ';charset=utf-8'});
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = name;
  a.style.display = 'none';
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 2000);
}
document.querySelectorAll('[data-export]').forEach(btn => {
  btn.addEventListener('click', () => {
    if (!visibleItems().length){ setStatus('info', 'أنشئ القائمة أولًا، ثم صدّرها كملف.'); return; }
    const files = {
      txt:  {name: 'قائمة-فهرسة.txt', mime: 'text/plain', text: plainText() + '\r\n', label: 'TXT'},
      csv:  {name: 'قائمة-فهرسة.csv', mime: 'text/csv', text: csvText(), label: 'CSV'},
      md:   {name: 'قائمة-فهرسة.md', mime: 'text/markdown', text: mdText() + '\r\n', label: 'Markdown'},
      links:{name: 'روابط-فهرسة.txt', mime: 'text/plain', text: linksText(), label: 'الروابط فقط'}
    };
    const f = files[btn.dataset.export];
    if (!f) return;
    download(f.name, f.text, f.mime);
    setStatus('ok', 'تم تنزيل الملف: ' + f.name + ' — ' + f.label + '.');
  });
});

/* ---------- اختصارات لوحة المفاتيح ---------- */
document.addEventListener('keydown', e => {
  const mod = e.ctrlKey || e.metaKey;
  if (!mod || e.altKey) return;
  if (e.key === 'Enter'){
    e.preventDefault();
    $('go').click();
    return;
  }
  if ((e.key === 'c' || e.key === 'C') && !e.shiftKey){
    const ae = document.activeElement;
    const editing = ae && (ae.tagName === 'INPUT' || ae.tagName === 'TEXTAREA' || ae.isContentEditable);
    const sel = window.getSelection();
    const hasSelection = sel && !sel.isCollapsed && String(sel).length > 0;
    if (editing || hasSelection) return; // اترك النسخ الطبيعي للنص المحدد
    if (!visibleItems().length) return;
    e.preventDefault();
    $('copy-rich').click();
  }
});
</script>
</body>
</html>
"""

# نسخة ماك المبنية كتطبيق (windowed) لا تعرض نافذة سوداء، فلا داعي لشريط شرحها
_NO_CONSOLE = sys.platform == "darwin" and bool(getattr(sys, "frozen", False))


def page_html():
    return PAGE.replace("__HIDE_NOTE__", " hidden" if _NO_CONSOLE else "")


# ------------------------- سيرفر محلي -------------------------

class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        path = urlparse(self.path).path
        if path in ("/", "/index.html"):
            body = page_html().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(body)
        elif path == "/api/progress":
            self._json(get_progress())
        elif path == "/api/ping":
            self._json({"ok": True, "app": "fahrasa"})
        else:
            self.send_response(404)
            self.end_headers()

    def do_POST(self):
        if urlparse(self.path).path != "/api/generate":
            self._json({"ok": False, "error": "الصفحة المطلوبة غير موجودة"}, 404)
            return
        try:
            length = int(self.headers.get("Content-Length") or 0)
            data = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
            fmt = data.get("fmt") if data.get("fmt") in ("md", "plain") else "md"
            if data.get("mode") == "telegram":
                entries, skipped, failed = fetch_telegram(data.get("first", ""), data.get("last", ""))
                empty_msg = (
                    "لم يتم العثور على منشورات ذات نص في هذا النطاق. تأكد من صحة الرابطين "
                    "وأن القناة عامة وتحتوي على منشورات مكتوبة."
                )
            elif data.get("mode") == "links":
                entries, skipped, failed = fetch_links(data.get("links", ""))
                empty_msg = (
                    "لم يتم العثور على عناوين للروابط المدخلة. تأكد من أن المنشورات عامة "
                    "وتحتوي على نص، وأن الفيديوهات متاحة."
                )
            else:
                url = (data.get("url") or "").strip()
                if not url:
                    raise ValueError("يرجى إدخال رابط قائمة التشغيل على يوتيوب أولًا.")
                lang = None if data.get("yt_lang") == "original" else "ar"
                entries, skipped, failed = fetch_youtube(url, lang=lang)
                empty_msg = (
                    "لم يتم العثور على دروس ذات عناوين في هذه القائمة. تأكد من أن القائمة "
                    "عامة وتحتوي على فيديوهات متاحة."
                )
            if not entries:
                raise ValueError(empty_msg)
            self._json({
                "ok": True,
                "text": format_entries([(t, l) for t, l, _ in entries], fmt),
                "entries": [
                    {"title": t, "link": l, "order": o} for t, l, o in entries
                ],
                "failed": failed,
                "count": len(entries),
                "skipped": skipped,
            })
        except (ValueError, RuntimeError) as e:
            self._json({"ok": False, "error": str(e)}, 400)
        except Exception:
            self._json(
                {
                    "ok": False,
                    "error": "حدث خطأ غير متوقع أثناء إنشاء القائمة. يرجى المحاولة مرة أخرى.",
                },
                500,
            )


class _AppServer(ThreadingHTTPServer):
    # بدون السماح بمشاركة المنفذ: على ويندوز قد ينجح فتح نسختين على نفس المنفذ
    allow_reuse_address = False
    daemon_threads = True


APP_PORTS = range(8765, 8776)


def create_server(port=None):
    ports = [port] if port else APP_PORTS
    last_err = None
    for p in ports:
        try:
            return _AppServer(("127.0.0.1", p), Handler)
        except OSError as e:
            last_err = e
    raise last_err


def find_running_instance():
    """يرجع رابط نسخة شغّالة من البرنامج إن وجدت، حتى لا نفتح نسختين."""
    for p in APP_PORTS:
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{p}/api/ping", timeout=0.4) as r:
                data = json.loads(r.read().decode("utf-8"))
                if data.get("app") == "fahrasa":
                    return f"http://127.0.0.1:{p}"
        except Exception:
            continue
    return None


def _set_console_title(title):
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.kernel32.SetConsoleTitleW(title)
        except Exception:
            pass


def _flush_stdout():
    try:
        sys.stdout.flush()
    except Exception:
        pass


def _ensure_stdio():
    """تطبيق ماك (windowed) قد يعمل بدون طرفية فتكون مخرجات النظام فارغة؛ نتجنب الانهيار."""
    try:
        if sys.stdout is None:
            sys.stdout = open(os.devnull, "w", encoding="utf-8")
        if sys.stderr is None:
            sys.stderr = open(os.devnull, "w", encoding="utf-8")
        if sys.stdin is None:
            sys.stdin = open(os.devnull, "r", encoding="utf-8")
    except Exception:
        pass


def _print_welcome(url, existing=False):
    """رسالة واضحة في النافذة السوداء تشرح ما هي ولماذا تبقى مفتوحة.

    تُكتب بالإنجليزية لأن نافذة أوامر ويندوز الكلاسيكية لا تعرض الحروف
    العربية بشكل صحيح (تظهر مقلوبة وغير متصلة)؛ أما الشرح العربي الكامل
    فيظهر داخل صفحة البرنامج نفسها وفي ملف README.
    """
    line = "=" * 60
    print(line)
    print("  Fahrasa - Link Indexing")
    print(line)
    print()
    if existing:
        print("  Fahrasa is already running.")
        print("  Its page has been opened in your browser.")
        print(f"  Address: {url}")
        print()
        print("  This black window is the engine that runs Fahrasa.")
        print("  Another window is already running the app.")
        print("  You can close this window safely now.")
        _flush_stdout()
        return
    print("  Fahrasa is running now and opened in your browser.")
    print(f"  Address: {url}")
    print()
    print("  What is this black window?")
    print("  It is the engine that runs Fahrasa on your computer.")
    print("  The browser is only the interface. This window makes it work.")
    print()
    print("  What should I do?")
    print("  1) Keep this window open while you use Fahrasa.")
    print("  2) Do not close it while a list is being fetched.")
    print("  3) When you finish, close it (or press Ctrl+C) to stop.")
    print()
    print(line)
    _flush_stdout()


def main():
    _ensure_stdio()
    # الطرفية الافتراضية على ويندوز ممكن تبقى cp1252 وبتوقع عند طباعة العربي
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    _set_console_title("فهرسة — Link Indexing")

    running = find_running_instance()
    if running:
        _print_welcome(running, existing=True)
        if not os.environ.get("NO_BROWSER"):
            webbrowser.open(running)
        return

    server = create_server()
    port = server.server_address[1]
    url = f"http://127.0.0.1:{port}"
    _print_welcome(url)
    if not os.environ.get("NO_BROWSER"):
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nFahrasa has stopped. You can close this window now.")
        _flush_stdout()
    finally:
        server.server_close()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
    except Exception as exc:
        print(f"\nCould not start Fahrasa: {exc}")
        print("Make sure no other copy is running, then try again.")
        _flush_stdout()
        if getattr(sys, "frozen", False) and sys.stdin and sys.stdin.isatty():
            try:
                input("Press Enter to close...")
            except Exception:
                pass
