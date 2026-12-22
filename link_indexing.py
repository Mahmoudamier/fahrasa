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
    """من لينك أول بوست لينك آخر بوست في قناة عامة -> (عناوين, عدد اللي اتخطّوا)."""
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
                results[post] = title if state == "ok" else ""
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

    entries, skipped = [], 0
    for post in posts:
        title = (results.get(post) or "").strip()
        if not title:
            skipped += 1
            continue
        entries.append((title, f"https://t.me/{channel1}/{post}"))
    return entries, skipped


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
    """لينك بلاي ليست يوتيوب -> (عناوين, عدد اللي اتخطّوا).

    lang="ar" بتجبر يوتيوب يرجّع العناوين بالعربي، فنتجنب العناوين المترجمة/المدبلجة
    بلغات أجنبية (زي الإنجليزية). مرّر lang=None لعدم فرض أي لغة.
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
        entries.append((title, link))
    return entries, skipped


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
    """روابط مختارة (منشورات تيليجرام متفرقة / فيديوهات يوتيوب) -> (عناوين, عدد اللي اتخطّوا)."""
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
            results[idx] = title if state == "ok" else ""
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

    entries, skipped = [], 0
    for idx, item in enumerate(items):
        title = (results.get(idx) or "").strip()
        if not title:
            skipped += 1
            continue
        entries.append((title, item[3]))
    return entries, skipped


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
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Cairo:wght@600;700;800;900&family=IBM+Plex+Sans+Arabic:wght@400;500;600;700&display=swap" rel="stylesheet">
<style>
  *{box-sizing:border-box}
  html{color-scheme:dark}
  body{
    margin:0;min-height:100vh;color:#eef2ff;
    font-family:"IBM Plex Sans Arabic","Cairo","Segoe UI",Tahoma,sans-serif;
    background:#070b22;padding:30px 18px 22px;position:relative;overflow-x:hidden;
  }
  body::before{
    content:"";position:fixed;inset:0;z-index:-2;pointer-events:none;
    background:
      radial-gradient(900px 520px at 86% -10%, rgba(40,104,255,.30), transparent 62%),
      radial-gradient(820px 480px at 4% 106%, rgba(255,74,62,.15), transparent 60%),
      radial-gradient(720px 420px at 52% 42%, rgba(247,185,62,.07), transparent 66%),
      linear-gradient(180deg,#070b22 0%,#0a1130 55%,#060a1c 100%);
  }
  body::after{
    content:"";position:fixed;inset:0;z-index:-1;pointer-events:none;opacity:.22;mix-blend-mode:overlay;
    background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='160' height='160'%3E%3Cfilter id='n'%3E%3CfeTurbulence type='fractalNoise' baseFrequency='.9' numOctaves='2' stitchTiles='stitch'/%3E%3C/filter%3E%3Crect width='100%25' height='100%25' filter='url(%23n)' opacity='.55'/%3E%3C/svg%3E");
  }
  .wrap{max-width:1120px;margin:0 auto;position:relative}
  .app-header{display:flex;gap:18px;align-items:center;margin-bottom:22px}
  .brand-logo{
    flex:0 0 auto;width:92px;height:74px;border-radius:20px;padding:2px;
    background:linear-gradient(140deg,rgba(255,213,120,.8),rgba(242,169,30,.28) 45%,rgba(56,168,245,.5));
    box-shadow:0 14px 34px rgba(2,6,22,.6), 0 0 36px rgba(247,185,62,.15);
  }
  .brand-logo img{display:block;width:100%;height:100%;object-fit:cover;border-radius:18px;background:#070b22}
  .brand-copy{min-width:0}
  .brand-line{display:flex;align-items:center;gap:12px;flex-wrap:wrap;margin:0 0 7px}
  h1{font-family:"Cairo",sans-serif;font-size:34px;font-weight:900;line-height:1.25;margin:0;color:#fff}
  .brand-en{
    font-family:"Cairo",sans-serif;font-size:12px;font-weight:700;letter-spacing:.16em;text-transform:uppercase;
    color:#ffd36a;background:rgba(247,185,62,.10);border:1px solid rgba(247,185,62,.38);
    padding:5px 12px 4px;border-radius:999px;direction:ltr;line-height:1.4;white-space:nowrap;
    box-shadow:inset 0 1px 0 rgba(255,255,255,.06);
  }
  .subtitle{margin:0;font-size:15.5px;line-height:1.95;color:#a7b4d8;max-width:740px}
  .layout{display:grid;grid-template-columns:400px 1fr;gap:18px;align-items:start}
  @media (max-width:920px){
    .layout{grid-template-columns:1fr}
    .app-header{gap:14px;align-items:flex-start}
    h1{font-size:28px}
    .brand-logo{width:76px;height:62px;border-radius:17px}
    .brand-logo img{border-radius:15px}
    .brand-en{font-size:11px;padding:4px 10px 3px}
  }
  .panel{
    background:linear-gradient(180deg,rgba(22,33,78,.92),rgba(13,21,52,.94));
    border:1px solid rgba(126,148,220,.17);border-radius:20px;padding:24px;
    box-shadow:0 26px 60px rgba(2,6,20,.55), inset 0 1px 0 rgba(255,255,255,.045);
  }
  .panel h2{font-family:"Cairo",sans-serif;font-size:19px;font-weight:700;margin:0 0 16px;color:#f4f7ff}
  label.fld{display:block;font-weight:600;font-size:14.5px;margin:18px 0 8px;color:#cfd9f7}
  label.fld:first-of-type{margin-top:0}
  input[type=text],textarea{
    width:100%;border:1.5px solid rgba(126,148,220,.24);border-radius:12px;padding:12px 13px;font-size:15px;
    font-family:inherit;background:rgba(6,10,30,.62);color:#f2f5ff;
    transition:border-color .16s, box-shadow .16s, background .16s;
  }
  input[type=text]:hover,textarea:hover{border-color:rgba(126,148,220,.4)}
  input[type=text]:focus,textarea:focus{outline:none;border-color:#f7b93e;background:rgba(6,10,30,.84);box-shadow:0 0 0 3px rgba(247,185,62,.18)}
  input::placeholder{color:#7584b0}
  .hint{color:#8d9bc4;font-size:13px;line-height:1.9;margin:9px 0 0}
  .segmented{display:flex;background:rgba(6,10,30,.66);border:1px solid rgba(126,148,220,.16);border-radius:14px;padding:4px;gap:4px}
  .segmented .seg{
    flex:1;border:0;background:transparent;color:#a9b6da;font-family:inherit;font-weight:600;font-size:15px;
    padding:10px 8px;border-radius:10px;cursor:pointer;line-height:1.5;
    transition:background .16s,color .16s,box-shadow .16s;
  }
  .segmented .seg:hover:not(.active){color:#fff;background:rgba(255,255,255,.05)}
  .segmented .seg.active{
    background:linear-gradient(180deg,#ffd766,#f2a91e);color:#201503;font-weight:700;
    box-shadow:0 6px 18px rgba(242,169,30,.28), inset 0 1px 0 rgba(255,255,255,.4);
  }
  .segmented.small .seg{font-size:13.5px;padding:8px 6px}
  #links-input{min-height:122px;resize:vertical;direction:ltr;text-align:left;line-height:1.85;font-size:13.5px;font-family:Consolas,"Courier New",monospace;padding:11px 12px}
  @media (max-width:400px){ .segmented .seg{font-size:14px;padding:10px 4px} }
  button.create{
    width:100%;margin-top:22px;border:0;border-radius:13px;padding:14px;cursor:pointer;
    font-family:"Cairo",sans-serif;font-size:18px;font-weight:800;color:#1d1403;
    background:linear-gradient(180deg,#ffd766 0%,#f5b12a 55%,#ea9d12 100%);
    box-shadow:0 12px 26px rgba(242,169,30,.30), inset 0 1px 0 rgba(255,255,255,.45);
    display:flex;align-items:center;justify-content:center;gap:10px;
    transition:filter .16s, transform .16s, box-shadow .16s;
  }
  button.create:hover:not(:disabled){filter:brightness(1.06);transform:translateY(-1px);box-shadow:0 16px 30px rgba(242,169,30,.36), inset 0 1px 0 rgba(255,255,255,.45)}
  button.create:active:not(:disabled){transform:translateY(0)}
  button.create:disabled{opacity:.65;cursor:wait;transform:none}
  .spinner{width:18px;height:18px;border:2.5px solid rgba(29,20,3,.25);border-top-color:#1d1403;border-radius:50%;animation:spin .7s linear infinite;display:none}
  button.create.loading .spinner{display:block}
  @keyframes spin{to{transform:rotate(360deg)}}
  .status{margin-top:14px;border-radius:12px;padding:11px 14px;font-size:14px;line-height:1.85;display:none;overflow-wrap:anywhere;white-space:pre-line}
  .status.show{display:block}
  .status.info{background:rgba(56,168,245,.10);color:#a6d6ff;border:1px solid rgba(56,168,245,.30)}
  .status.ok{background:rgba(61,220,151,.10);color:#8ff0c4;border:1px solid rgba(61,220,151,.30)}
  .status.error{background:rgba(255,75,62,.10);color:#ffb3ab;border:1px solid rgba(255,75,62,.32)}
  .result-head{display:flex;align-items:center;gap:10px;margin-bottom:14px}
  .result-head h2{margin:0}
  .badge-count{background:rgba(247,185,62,.12);color:#ffd578;border:1px solid rgba(247,185,62,.32);border-radius:999px;padding:3px 12px;font-size:13px;font-weight:600}
  .empty{
    border:1.5px dashed rgba(126,148,220,.28);border-radius:16px;padding:26px 22px;text-align:center;color:#8d9bc4;
    font-size:15px;line-height:1.95;background:rgba(6,10,30,.35);
  }
  .empty-title{font-family:"Cairo",sans-serif;font-weight:700;font-size:17px;color:#e8edff;margin-bottom:16px}
  .steps{display:grid;gap:10px;max-width:370px;margin:0 auto;text-align:start}
  .step{display:flex;align-items:center;gap:11px;background:rgba(255,255,255,.03);border:1px solid rgba(126,148,220,.14);border-radius:12px;padding:10px 12px;font-size:14px;line-height:1.7;color:#c3cdea}
  .step-num{flex:0 0 26px;width:26px;height:26px;border-radius:50%;display:grid;place-items:center;font-family:"Cairo",sans-serif;font-weight:800;font-size:13px;color:#201503;background:linear-gradient(180deg,#ffd766,#f2a91e);box-shadow:0 4px 10px rgba(242,169,30,.25)}
  .preview{
    border:1px solid rgba(126,148,220,.17);border-radius:14px;background:rgba(6,10,30,.55);padding:14px 18px;
    max-height:410px;overflow:auto;line-height:2;font-size:15.5px;
  }
  .preview a{color:#7cc4ff;font-weight:600;text-decoration:none}
  .preview a:hover{text-decoration:underline;color:#a9d9ff}
  .preview .lesson-list{display:grid;gap:3px}
  .preview .lesson-row{display:flex;align-items:baseline;gap:8px;line-height:1.9}
  .preview .lesson-num{flex:0 0 auto;min-width:2.4em;text-align:right;color:#e9b04a;font-weight:700;font-size:14px;font-variant-numeric:tabular-nums;direction:ltr;user-select:none}
  .preview .lesson-row a{min-width:0;overflow-wrap:anywhere}
  .copy-src{position:fixed;left:-10000px;top:0;width:1px;height:1px;overflow:hidden;opacity:0;pointer-events:none}
  details.plain-box{margin-top:14px;border:1px solid rgba(126,148,220,.17);border-radius:14px;padding:10px 14px;background:rgba(6,10,30,.42)}
  details.plain-box summary{cursor:pointer;font-weight:600;font-size:14.5px;color:#c7d2f2;padding:4px 0}
  details.plain-box summary:hover{color:#fff}
  details.plain-box textarea{
    margin-top:10px;height:170px;direction:ltr;text-align:left;font-size:12.5px;line-height:1.7;
    font-family:Consolas,"Courier New",monospace;background:rgba(4,7,22,.8);color:#cfd8f5;
  }
  .next-step{margin:16px 0 0;font-family:"Cairo",sans-serif;font-weight:700;font-size:14.5px;color:#ffd578}
  .copy-actions{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-top:10px}
  @media (max-width:560px){ .copy-actions{grid-template-columns:1fr} }
  .copy-actions button{
    border-radius:13px;padding:13px 10px;font-family:"Cairo",sans-serif;font-size:15.5px;font-weight:700;cursor:pointer;
    display:flex;align-items:center;justify-content:center;gap:8px;line-height:1.6;
    transition:filter .16s, background .16s, transform .16s, border-color .16s;
  }
  .copy-actions button:active{transform:translateY(1px)}
  .copy-actions button svg{width:18px;height:18px;flex:0 0 18px}
  #copy-rich{border:0;color:#fff;background:linear-gradient(180deg,#3bb3f7,#1f8fe0);box-shadow:0 10px 24px rgba(42,171,238,.30), inset 0 1px 0 rgba(255,255,255,.25)}
  #copy-rich:hover{filter:brightness(1.07)}
  #copy{border:1.5px solid rgba(126,148,220,.30);background:rgba(255,255,255,.04);color:#dbe3ff}
  #copy:hover{background:rgba(255,255,255,.09);border-color:rgba(126,148,220,.5)}
  .footer-note{text-align:center;color:#7483ad;font-size:13px;line-height:1.95;margin:20px 0 4px}
  .footer-note b{color:#e9b04a;font-weight:700}
  button:focus-visible,summary:focus-visible{outline:2px solid #f7b93e;outline-offset:2px}
  input:focus-visible{outline:none}
  .preview{scrollbar-width:thin;scrollbar-color:#2c3b70 rgba(6,10,30,.4)}
  .preview::-webkit-scrollbar{width:10px}
  .preview::-webkit-scrollbar-track{background:rgba(6,10,30,.4);border-radius:8px}
  .preview::-webkit-scrollbar-thumb{background:#2c3b70;border-radius:8px;border:2px solid rgba(6,10,30,.4)}
  .preview::-webkit-scrollbar-thumb:hover{background:#3d5093}
  @media (prefers-reduced-motion:reduce){*{animation-duration:.01ms !important;transition-duration:.01ms !important}}
  [hidden]{display:none !important}
</style>
</head>
<body>
<div class="wrap">

  <header class="app-header">
    <div class="brand-logo">
      <img src="data:image/webp;base64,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" alt="شعار فهرسة — Link Indexing" width="92" height="74">
    </div>
    <div class="brand-copy">
      <div class="brand-line">
        <h1>فهرسة</h1>
        <span class="brand-en" dir="ltr">Link Indexing</span>
      </div>
      <p class="subtitle">حوِّل قائمة تشغيل يوتيوب أو منشورات تيليجرام — متتالية أو مختارة — إلى قائمة مرقّمة، رابط كل درس فيها داخل عنوانه، ثم انسخها والصقها في تيليجرام.</p>
    </div>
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
        <p class="hint">مناسبة عندما لا تكون الدروس متتالية: الصق رابط منشور من هنا ورابط من هنا (منشورات تيليجرام العامة أو فيديوهات يوتيوب). تظهر النتيجة بنفس ترتيب إدخالك، وتُحذف الروابط المكررة تلقائيًا.</p>
      </div>

      <button id="go" class="create" type="button">
        <span class="spinner" aria-hidden="true"></span>
        <span id="go-text">إنشاء القائمة</span>
      </button>
      <div id="status" class="status" role="status" aria-live="polite"></div>
    </section>

    <section class="panel" id="result-panel" aria-labelledby="result-title">
      <div class="result-head">
        <h2 id="result-title">النتيجة</h2>
        <span id="count-badge" class="badge-count" hidden></span>
      </div>

      <div id="empty-state" class="empty">
        <div class="empty-title">كيف تُنشئ القائمة؟</div>
        <div class="steps">
          <div class="step"><span class="step-num">1</span><span>اختر المصدر: يوتيوب أو تيليجرام</span></div>
          <div class="step"><span class="step-num">2</span><span>الصق الرابط أو الروابط: قائمة تشغيل، أو أول وآخر منشور، أو روابط مختارة</span></div>
          <div class="step"><span class="step-num">3</span><span>اضغط «إنشاء القائمة» ثم انسخ النتيجة</span></div>
        </div>
      </div>

      <div id="result-body" hidden>
        <div id="preview" class="preview"></div>

        <details class="plain-box">
          <summary>عرض النص العادي للقائمة</summary>
          <textarea id="out" readonly dir="ltr"></textarea>
        </details>

        <div class="next-step">الخطوة التالية: انسخ القائمة والصقها في تيليجرام</div>
        <div class="copy-actions">
          <button id="copy-rich" type="button">
            <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="9" y="9" width="12" height="12" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/></svg>
            نسخ للصق في تيليجرام — الرابط داخل العنوان
          </button>
          <button id="copy" type="button">
            <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 7V5a2 2 0 0 1 2-2h12a2 2 0 0 1 2 2v2M9 20H7a2 2 0 0 1-2-2v-3M20 9h1a2 2 0 0 1 2 2v9a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2v-1"/></svg>
            نسخ كنص عادي
          </button>
        </div>
        <p class="hint">للصق القائمة في تيليجرام مع بقاء كل رابط داخل عنوانه، استخدم الزر الأول والصق النتيجة في تطبيق تيليجرام على الحاسوب أو في نسخة الويب. أما الزر الثاني فينسخ القائمة كنص فقط.</p>
      </div>
      <div id="copy-src" class="copy-src" aria-hidden="true"></div>
    </section>

  </main>

  <p class="footer-note"><b>فهرسة</b> · Link Indexing — يعمل مع الروابط العامة فقط · لا يحتاج إلى تسجيل دخول · لا ينشر البرنامج أي شيء في تيليجرام بنفسه، بل تنسخ أنت النتيجة وتلصقها بنفسك.</p>
</div>

<script>
const $ = id => document.getElementById(id);
let mode = 'youtube';
let ytLang = 'ar';
let lastEntries = [];

function esc(s){ return s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;'); }

function previewHtml(){
  return lastEntries.map((e,i) => (i+1) + '. <a href="' + esc(e.link) + '" target="_blank" rel="noopener">' + esc(e.title) + '</a>').join('<br>');
}

function renderPreview(){
  const list = document.createElement('div');
  list.className = 'lesson-list';
  lastEntries.forEach((e, i) => {
    const row = document.createElement('div');
    row.className = 'lesson-row';
    const num = document.createElement('span');
    num.className = 'lesson-num';
    num.dir = 'ltr';
    num.textContent = (i + 1) + '.';
    const a = document.createElement('a');
    a.href = e.link;
    a.target = '_blank';
    a.rel = 'noopener';
    a.dir = 'auto';
    a.textContent = e.title;
    row.appendChild(num);
    row.appendChild(a);
    list.appendChild(row);
  });
  const box = $('preview');
  box.innerHTML = '';
  box.appendChild(list);
}

function plainText(){
  return lastEntries.map((e,i) => (i+1) + '. ' + e.title + '\n' + e.link).join('\n\n');
}

function setStatus(kind, text){
  const el = $('status');
  if (!text) { el.className = 'status'; el.textContent = ''; return; }
  el.className = 'status show ' + kind;
  el.textContent = text;
}

function resetResult(msg){
  lastEntries = [];
  $('result-body').hidden = true;
  $('empty-state').hidden = false;
  $('count-badge').hidden = true;
  $('preview').innerHTML = '';
  $('out').value = '';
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
  b.addEventListener('click', () => { mode = b.dataset.mode; syncMode(); resetResult(); });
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

['yt-url','tg-first','tg-last','links-input'].forEach(id => {
  $(id).addEventListener('input', () => { if (lastEntries.length) resetResult('تم تعديل المدخلات؛ أعد إنشاء القائمة لتحديث النتيجة.'); });
});
['yt-url','tg-first','tg-last'].forEach(id => {
  $(id).addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); $('go').click(); } });
});
syncMode();

let progressTimer = null;

async function pollProgress(){
  try {
    const r = await fetch('/api/progress');
    const p = await r.json();
    if (!p.active) return;
    if (p.total > 0 && p.stage === 'telegram') {
      setStatus('info', 'جارٍ جلب المنشورات من تيليجرام: ' + p.done + ' من ' + p.total + '...');
    } else if (p.total > 0 && p.stage === 'links') {
      setStatus('info', 'جارٍ جلب عناوين الروابط: ' + p.done + ' من ' + p.total + '...');
    }
  } catch (e) {}
}

$('go').addEventListener('click', async () => {
  const body = {mode, fmt: 'plain'};
  if (mode === 'youtube') {
    body.url = $('yt-url').value.trim();
    body.yt_lang = ytLang;
    if (!body.url) { setStatus('error', 'يرجى إدخال رابط قائمة التشغيل على يوتيوب أولًا.'); $('yt-url').focus(); return; }
  } else if (mode === 'telegram') {
    body.first = $('tg-first').value.trim();
    body.last = $('tg-last').value.trim();
    if (!body.first || !body.last) { setStatus('error', 'يرجى إدخال رابطي أول منشور وآخر منشور في السلسلة.'); return; }
  } else {
    body.links = $('links-input').value.trim();
    if (!body.links) { setStatus('error', 'يرجى لصق رابط واحد على الأقل (رابط في كل سطر).'); $('links-input').focus(); return; }
  }

  const btn = $('go');
  btn.disabled = true;
  btn.classList.add('loading');
  $('go-text').textContent = 'جارٍ إنشاء القائمة...';
  setStatus('info', 'جارٍ جلب العناوين وإنشاء القائمة، يرجى الانتظار...');
  progressTimer = setInterval(pollProgress, 350);

  try {
    const r = await fetch('/api/generate', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify(body)});
    const j = await r.json();
    if (!j.ok) throw new Error(j.error || 'حدثت مشكلة غير متوقعة. يرجى المحاولة مرة أخرى.');

    lastEntries = j.entries || [];
    renderPreview();
    $('out').value = plainText();
    $('empty-state').hidden = true;
    $('result-body').hidden = false;
    const badge = $('count-badge');
    badge.textContent = 'عدد الدروس: ' + j.count;
    badge.hidden = false;

    let msg = 'تم إنشاء القائمة بنجاح — اضغط «نسخ للصق في تيليجرام» ثم الصقها في تيليجرام.';
    if (j.skipped) msg += ' تم تخطي ' + j.skipped + ' عنصر لعدم وجود عنوان له أو لكونه خاصًا.';
    setStatus('ok', msg);

    if (window.matchMedia('(max-width: 920px)').matches) {
      $('result-panel').scrollIntoView({behavior: 'smooth', block: 'start'});
    }
  } catch (e) {
    resetResult();
    const m = (e && e.message) ? e.message : '';
    setStatus('error', /failed to fetch|networkerror|load failed/i.test(m)
      ? 'تعذّر الاتصال بالبرنامج. تأكد من أن نافذة البرنامج ما زالت مفتوحة ثم أعد المحاولة.'
      : (m || 'حدثت مشكلة غير متوقعة. يرجى المحاولة مرة أخرى.'));
  } finally {
    clearInterval(progressTimer);
    progressTimer = null;
    btn.disabled = false;
    btn.classList.remove('loading');
    $('go-text').textContent = 'إنشاء القائمة';
  }
});

$('copy-rich').addEventListener('click', async () => {
  if (!lastEntries.length) { setStatus('info', 'أنشئ القائمة أولًا، ثم انسخ النتيجة من هنا.'); return; }
  try {
    const item = new ClipboardItem({
      'text/html': new Blob([previewHtml()], {type: 'text/html'}),
      'text/plain': new Blob([$('out').value], {type: 'text/plain'})
    });
    await navigator.clipboard.write([item]);
    setStatus('ok', 'تم النسخ بنجاح مع بقاء كل رابط داخل عنوانه. الصق النتيجة الآن في تطبيق تيليجرام على الحاسوب أو في نسخة الويب.');
  } catch (e) {
    const src = $('copy-src');
    src.innerHTML = previewHtml();
    const range = document.createRange();
    range.selectNodeContents(src);
    const sel = window.getSelection();
    sel.removeAllRanges();
    sel.addRange(range);
    let ok = false;
    try { ok = document.execCommand('copy'); } catch (err) {}
    sel.removeAllRanges();
    src.innerHTML = '';
    if (ok) {
      setStatus('ok', 'تم النسخ بنجاح مع بقاء كل رابط داخل عنوانه. الصق النتيجة الآن في تطبيق تيليجرام على الحاسوب أو في نسخة الويب.');
    } else {
      setStatus('error', 'تعذّر النسخ التلقائي. يمكنك تحديد عناوين القائمة من المعاينة ونسخها يدويًا.');
    }
  }
});

$('copy').addEventListener('click', async () => {
  if (!lastEntries.length) { setStatus('info', 'أنشئ القائمة أولًا، ثم انسخ النتيجة من هنا.'); return; }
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
</script>
</body>
</html>
"""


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
            body = PAGE.encode("utf-8")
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
                entries, skipped = fetch_telegram(data.get("first", ""), data.get("last", ""))
                empty_msg = (
                    "لم يتم العثور على منشورات ذات نص في هذا النطاق. تأكد من صحة الرابطين "
                    "وأن القناة عامة وتحتوي على منشورات مكتوبة."
                )
            elif data.get("mode") == "links":
                entries, skipped = fetch_links(data.get("links", ""))
                empty_msg = (
                    "لم يتم العثور على عناوين للروابط المدخلة. تأكد من أن المنشورات عامة "
                    "وتحتوي على نص، وأن الفيديوهات متاحة."
                )
            else:
                url = (data.get("url") or "").strip()
                if not url:
                    raise ValueError("يرجى إدخال رابط قائمة التشغيل على يوتيوب أولًا.")
                lang = None if data.get("yt_lang") == "original" else "ar"
                entries, skipped = fetch_youtube(url, lang=lang)
                empty_msg = (
                    "لم يتم العثور على دروس ذات عناوين في هذه القائمة. تأكد من أن القائمة "
                    "عامة وتحتوي على فيديوهات متاحة."
                )
            if not entries:
                raise ValueError(empty_msg)
            self._json({
                "ok": True,
                "text": format_entries(entries, fmt),
                "entries": [{"title": t, "link": l} for t, l in entries],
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


def main():
    # الطرفية الافتراضية على ويندوز ممكن تبقى cp1252 وبتوقع عند طباعة العربي
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    _set_console_title("فهرسة — Link Indexing")

    running = find_running_instance()
    if running:
        print(f"البرنامج يعمل بالفعل على الرابط التالي: {running}")
        print("تم فتح الصفحة في المتصفح. يمكنك إغلاق هذه النافذة.")
        if not os.environ.get("NO_BROWSER"):
            webbrowser.open(running)
        return

    server = create_server()
    port = server.server_address[1]
    url = f"http://127.0.0.1:{port}"
    print(f"يعمل البرنامج الآن على الرابط التالي: {url}")
    print("تم فتح البرنامج في المتصفح تلقائيًا.")
    print("اترك هذه النافذة مفتوحة أثناء الاستخدام، وأغلقها بالضغط على Ctrl+C عند الانتهاء.")
    if not os.environ.get("NO_BROWSER"):
        threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nتم إغلاق البرنامج.")
    finally:
        server.server_close()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
    except Exception as exc:
        print(f"\nتعذّر تشغيل البرنامج: {exc}")
        print("تأكد من عدم وجود نسخة أخرى تعمل، ثم أعد المحاولة.")
        if getattr(sys, "frozen", False) and sys.stdin and sys.stdin.isatty():
            try:
                input("اضغط Enter للإغلاق...")
            except Exception:
                pass
