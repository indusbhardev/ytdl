import asyncio
import logging
import os
import random
import re
import secrets
import shutil
import time
import uuid
from collections import defaultdict, deque
from pathlib import Path
from typing import Any, Deque, Dict, List, Optional, Set, Tuple
from urllib.parse import quote, urlsplit

import yt_dlp
from aiohttp import web
from pyrogram import Client, filters
from pyrogram.errors import FloodWait, MessageNotModified
from pyrogram.handlers import CallbackQueryHandler, MessageHandler
from pyrogram.types import (
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
)

# --- Logging ---
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
)
logger = logging.getLogger("yt-bot")

# --- Environment Config ---
BOT_TOKEN = os.environ["BOT_TOKEN"]
API_ID = int(os.environ["API_ID"])
API_HASH = os.environ["API_HASH"]
BASE_URL = os.getenv("BASE_URL", os.getenv("RENDER_EXTERNAL_URL", "")).rstrip("/")
PORT = int(os.getenv("PORT", "10000"))


# Proxy Config (Option B: Residential Proxy, no Google cookies needed)
# Supports a single rotating gateway via PROXY_URL, or multiple comma-separated proxies via PROXY_URLS.
# Formats: http://user:pass@host:port  or  socks5://user:pass@host:port
def parse_proxies() -> List[str]:
    proxies: List[str] = []
    single = os.getenv("PROXY_URL", "").strip()
    if single:
        proxies.append(single)
    multi = os.getenv("PROXY_URLS", "").strip()
    if multi:
        for item in multi.split(","):
            cleaned = item.strip()
            if cleaned and cleaned not in proxies:
                proxies.append(cleaned)
    return proxies


def mask_proxy_url(proxy_url: str) -> str:
    try:
        parsed = urlsplit(proxy_url)
        host = parsed.hostname or "unknown-host"
        port = f":{parsed.port}" if parsed.port else ""
        auth = "***@" if parsed.username or parsed.password else ""
        return f"{parsed.scheme}://{auth}{host}{port}"
    except Exception:
        return "configured-proxy"


PROXY_URLS: List[str] = parse_proxies()


# Optional Access Control: leave ALLOWED_USERS empty for PUBLIC mode (anyone can use the bot).
def parse_allowed_users(raw: str) -> Set[int]:
    ids: Set[int] = set()
    for part in (raw or "").split(","):
        cleaned = part.strip()
        if not cleaned:
            continue
        if cleaned.isdigit():
            ids.add(int(cleaned))
        else:
            logger.warning("Ignoring invalid user ID in ALLOWED_USERS: %r", cleaned)
    return ids


ALLOWED_USERS: Set[int] = parse_allowed_users(os.getenv("ALLOWED_USERS", ""))

# Rate Limiting Config
RATE_LIMIT_MAX_REQUESTS = int(os.getenv("RATE_LIMIT_MAX_REQUESTS", "5"))
RATE_LIMIT_WINDOW_SECONDS = int(os.getenv("RATE_LIMIT_WINDOW_SECONDS", "3600"))
MAX_CONCURRENT_JOBS = int(os.getenv("MAX_CONCURRENT_JOBS", "1"))
LINK_COOLDOWN_SECONDS = int(os.getenv("LINK_COOLDOWN_SECONDS", "5"))

# Telegram MTProto upload limit is ~2000 MB
TELEGRAM_MAX_BYTES = 2000 * 1024 * 1024
MAX_FILE_SIZE_MB = int(os.getenv("MAX_FILE_SIZE_MB", "1950"))
MAX_FILE_SIZE_BYTES = MAX_FILE_SIZE_MB * 1024 * 1024
FILE_TTL_SECONDS = int(os.getenv("FILE_TTL_SECONDS", "1800"))  # 30 minutes

DOWNLOAD_DIR = Path("downloads")
DOWNLOAD_DIR.mkdir(parents=True, exist_ok=True)

# Matches youtube.com/watch?v=, m.youtube.com, shorts, youtu.be, www.youtu.be/...?si=...
YOUTUBE_REGEX = re.compile(
    r"(?:https?://)?(?:www\.|m\.)?"
    r"(?:youtube\.com/(?:watch\?(?:[^#\s]*&)?v=|shorts/|embed/)|youtu\.be/)"
    r"([A-Za-z0-9_-]{11})"
)

QUALITIES: List[Tuple[str, int]] = [
    ("144p", 144),
    ("240p", 240),
    ("360p", 360),
    ("480p", 480),
    ("720p", 720),
    ("1080p", 1080),
    ("2K", 1440),
    ("4K", 2160),
]

# In-memory registries
PENDING_REQUESTS: Dict[str, Dict[str, Any]] = {}
FILE_REGISTRY: Dict[str, Dict[str, Any]] = {}
USER_DOWNLOAD_TIMESTAMPS: Dict[int, Deque[float]] = defaultdict(deque)
USER_ACTIVE_JOBS: Dict[int, int] = defaultdict(int)
USER_LAST_LINK_TIME: Dict[int, float] = {}
BOT_USERNAME: str = ""


# --- Access Control & Rate Limiting Helpers ---
def is_authorized(user_id: Optional[int]) -> bool:
    if user_id is None:
        return False
    if not ALLOWED_USERS:
        return True  # Public mode: anyone can use the bot
    return user_id in ALLOWED_USERS


def unauthorized_message(user_id: Optional[int]) -> str:
    id_line = f"\nYour Telegram User ID: `{user_id}`" if user_id is not None else ""
    return (
        "⛔ **Access Denied**\n"
        "This bot is currently restricted to approved users."
        f"{id_line}"
    )


def format_wait_time(seconds: int) -> str:
    seconds = max(1, seconds)
    mins, secs = divmod(seconds, 60)
    if mins > 0:
        return f"{mins}m {secs}s"
    return f"{secs}s"


def check_link_cooldown(user_id: int) -> Optional[int]:
    now = time.monotonic()
    last = USER_LAST_LINK_TIME.get(user_id, 0.0)
    elapsed = now - last
    if elapsed < LINK_COOLDOWN_SECONDS:
        return int(LINK_COOLDOWN_SECONDS - elapsed) + 1
    USER_LAST_LINK_TIME[user_id] = now
    return None


def check_download_rate_limit(user_id: int) -> Tuple[bool, str]:
    if USER_ACTIVE_JOBS[user_id] >= MAX_CONCURRENT_JOBS:
        return (
            False,
            f"You already have {USER_ACTIVE_JOBS[user_id]} active download in progress. "
            "Wait for it to finish before starting another.",
        )

    now = time.monotonic()
    timestamps = USER_DOWNLOAD_TIMESTAMPS[user_id]
    while timestamps and (now - timestamps[0]) >= RATE_LIMIT_WINDOW_SECONDS:
        timestamps.popleft()

    if len(timestamps) >= RATE_LIMIT_MAX_REQUESTS:
        retry_after = int(RATE_LIMIT_WINDOW_SECONDS - (now - timestamps[0])) + 1
        return (
            False,
            f"Rate limit reached ({RATE_LIMIT_MAX_REQUESTS} downloads per "
            f"{RATE_LIMIT_WINDOW_SECONDS // 60} min). Try again in `{format_wait_time(retry_after)}`.",
        )

    return True, ""


def record_download_attempt(user_id: int) -> None:
    USER_DOWNLOAD_TIMESTAMPS[user_id].append(time.monotonic())


# --- General & Proxy Helpers ---
def pick_proxy() -> Optional[str]:
    if not PROXY_URLS:
        return None
    return random.choice(PROXY_URLS)


def extract_youtube_url(text: str) -> Optional[str]:
    match = YOUTUBE_REGEX.search(text or "")
    if not match:
        return None
    video_id = match.group(1)
    return f"https://www.youtube.com/watch?v={video_id}"


def human_size(num_bytes: float) -> str:
    for unit in ("B", "KB", "MB", "GB"):
        if num_bytes < 1024.0:
            return f"{num_bytes:.2f} {unit}"
        num_bytes /= 1024.0
    return f"{num_bytes:.2f} TB"


def format_error(category: str, message: str, link: str = "") -> str:
    lines = [
        f"❌ **{category}**",
        f"**Details:** `{message}`",
    ]
    if link:
        lines.append(f"**Link:** {link}")
    return "\n".join(lines)


def sanitize_error_text(raw: str) -> str:
    """Strip any accidental proxy credentials from error output before showing to users."""
    return re.sub(r"(https?|socks5h?|socks4a?)://[^/\s@]+@", r"\1://***@", raw)


def classify_ytdlp_error(err: Exception) -> Tuple[str, str]:
    raw = sanitize_error_text(str(err).strip())
    lower = raw.lower()

    if any(
        k in lower
        for k in (
            "proxy",
            "407",
            "tunnel connection failed",
            "socks",
            "cannot connect to proxy",
            "connection refused",
            "timed out",
        )
    ):
        return (
            "Server Error (Proxy Connection Failed)",
            "Could not connect through PROXY_URL. Verify host, port, username, password, and active bandwidth. "
            f"Raw: {raw[:220]}",
        )

    if any(k in lower for k in ("private video", "unavailable", "removed", "copyright", "age", "not a valid url")):
        return "Link Error", raw[:300]

    if any(k in lower for k in ("sign in to confirm", "bot", "cookies", "429", "too many requests")):
        if not PROXY_URLS:
            return (
                "Server Error (YouTube Verification)",
                "PROXY_URL is not set. Render's datacenter IP is blocked by YouTube. "
                "Add a residential PROXY_URL in Render Environment Variables.",
            )
        return (
            "Server Error (Proxy IP Flagged by YouTube)",
            "YouTube challenged the current proxy IP. Make sure you are using a rotating residential proxy "
            f"(not a datacenter proxy) and retry. Raw: {raw[:200]}",
        )

    if any(k in lower for k in ("no space left", "memory", "ffmpeg", "postprocessing")):
        return "Server Error", raw[:300]

    return "Download / Server Error", raw[:300]


def base_ydl_opts(proxy: Optional[str] = None) -> Dict[str, Any]:
    opts: Dict[str, Any] = {
        "quiet": True,
        "no_warnings": True,
        "noplaylist": True,
        "socket_timeout": 30,
        "retries": 3,
        "fragment_retries": 3,
    }
    selected_proxy = proxy or pick_proxy()
    if selected_proxy:
        opts["proxy"] = selected_proxy
    return opts


async def safe_edit(msg: Message, text: str, reply_markup: Optional[InlineKeyboardMarkup] = None) -> None:
    try:
        await msg.edit_text(text, reply_markup=reply_markup, disable_web_page_preview=True)
    except MessageNotModified:
        pass
    except FloodWait as fw:
        await asyncio.sleep(fw.value)
        try:
            await msg.edit_text(text, reply_markup=reply_markup, disable_web_page_preview=True)
        except Exception:
            pass
    except Exception as exc:
        logger.debug("safe_edit skipped: %s", exc)


def check_disk_space_mb() -> float:
    usage = shutil.disk_usage(DOWNLOAD_DIR)
    return usage.free / (1024 * 1024)


def fetch_video_metadata(url: str) -> Dict[str, Any]:
    proxy = pick_proxy()
    opts = base_ydl_opts(proxy=proxy)
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(url, download=False)
        available_heights = sorted(
            {
                int(f["height"])
                for f in info.get("formats", [])
                if f.get("vcodec") != "none" and f.get("height")
            }
        )
        return {
            "url": url,
            "title": info.get("title") or "YouTube Media",
            "duration": int(info.get("duration") or 0),
            "uploader": info.get("uploader") or "Unknown",
            "available_heights": available_heights,
        }


def download_media_sync(
    url: str,
    mode: str,
    target_height: Optional[int],
    job_dir: Path,
    loop: asyncio.AbstractEventLoop,
    status_msg: Message,
) -> Path:
    last_update = [0.0]

    def emit_status(text: str, force: bool = False) -> None:
        now = time.monotonic()
        if force or (now - last_update[0] >= 3.5):
            last_update[0] = now
            asyncio.run_coroutine_threadsafe(safe_edit(status_msg, text), loop)

    def progress_hook(d: Dict[str, Any]) -> None:
        st = d.get("status")
        if st == "downloading":
            downloaded = d.get("downloaded_bytes") or 0
            total = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
            speed = d.get("speed") or 0
            if total > MAX_FILE_SIZE_BYTES:
                raise ValueError(
                    f"SIZE_ERROR: Estimated file size ({human_size(total)}) exceeds server limit ({MAX_FILE_SIZE_MB} MB)."
                )
            pct = f"{(downloaded / total) * 100:.1f}%" if total else "..."
            speed_str = f"{human_size(speed)}/s" if speed else "..."
            emit_status(
                f"📥 **Downloading {mode}...**\n"
                f"Progress: `{pct}` ({human_size(downloaded)}"
                + (f" / {human_size(total)}" if total else "")
                + f")\nSpeed: `{speed_str}`"
            )
        elif st == "finished":
            if mode == "audio":
                emit_status("⚙️ **Extracting audio to MP3...**", force=True)
            else:
                emit_status("⚙️ **Merging video & audio streams (FFmpeg)...**", force=True)

    def postprocessor_hook(d: Dict[str, Any]) -> None:
        if d.get("status") == "started":
            label = "Extracting MP3 audio..." if mode == "audio" else "Merging final MP4 file..."
            emit_status(f"⚙️ **{label}**", force=True)

    proxy = pick_proxy()
    opts = base_ydl_opts(proxy=proxy)
    opts.update(
        {
            "outtmpl": str(job_dir / "%(title).80B.%(ext)s"),
            "progress_hooks": [progress_hook],
            "postprocessor_hooks": [postprocessor_hook],
            "max_filesize": MAX_FILE_SIZE_BYTES,
        }
    )

    if mode == "audio":
        opts["format"] = "bestaudio/best"
        opts["postprocessors"] = [
            {
                "key": "FFmpegExtractAudio",
                "preferredcodec": "mp3",
                "preferredquality": "192",
            }
        ]
    else:
        assert target_height is not None
        opts["format"] = (
            f"bestvideo[height<={target_height}]+bestaudio/"
            f"best[height<={target_height}]"
        )
        opts["merge_output_format"] = "mp4"

    with yt_dlp.YoutubeDL(opts) as ydl:
        ydl.download([url])

    files = [p for p in job_dir.iterdir() if p.is_file()]
    if not files:
        raise RuntimeError("Output file was not created by yt-dlp / FFmpeg.")
    return max(files, key=lambda p: p.stat().st_size)


# --- Telegram Handlers ---
async def id_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not ALLOWED_USERS:
        status = "Public Mode (Open to everyone)"
    else:
        status = "Approved" if is_authorized(user_id) else "Not in ALLOWED_USERS"
    await message.reply_text(
        f"🆔 **Your Telegram User ID:** `{user_id}`\n"
        f"**Access Status:** `{status}`"
    )


async def start_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        logger.warning("Blocked unauthorized /start from user_id=%s", user_id)
        await message.reply_text(unauthorized_message(user_id))
        return

    parts = (message.text or "").split(maxsplit=1)
    if len(parts) == 2 and parts[1].startswith("file_"):
        token = parts[1].removeprefix("file_").strip()
        record = FILE_REGISTRY.get(token)
        if not record or not record.get("tg_file_id"):
            await message.reply_text(
                format_error(
                    "Link Error",
                    "This bot file link has expired or the server restarted. Please send the YouTube URL again.",
                )
            )
            return

        status = await message.reply_text("📤 **Sending cached file...**")
        try:
            direct_url = f"{BASE_URL}/download/{token}" if BASE_URL else "Not configured (set BASE_URL)"
            bot_link = f"https://t.me/{BOT_USERNAME}?start=file_{token}"
            caption = (
                f"**{record['title']}**\n"
                f"📦 Size: `{human_size(record['size'])}`\n\n"
                f"🤖 **Bot File Link:** {bot_link}\n"
                f"🌐 **Direct Browser Link:** {direct_url}"
            )
            if record["media_type"] == "audio":
                await client.send_audio(message.chat.id, record["tg_file_id"], caption=caption)
            else:
                await client.send_video(message.chat.id, record["tg_file_id"], caption=caption)
            await status.delete()
        except Exception as exc:
            await safe_edit(status, format_error("Server Error", f"Failed to resend file: {exc}"))
        return

    await message.reply_text(
        "👋 **YouTube Downloader Bot**\n\n"
        "Send any YouTube link (`youtube.com/watch?v=...`, `youtu.be/...`, `www.youtu.be/...?si=...`, or Shorts) "
        "to choose **Audio (MP3)** or **Video (144p–4K)**.\n\n"
        f"⏱️ Limit: `{RATE_LIMIT_MAX_REQUESTS}` downloads per `{RATE_LIMIT_WINDOW_SECONDS // 60}` min "
        f"(max `{MAX_CONCURRENT_JOBS}` active at once)."
    )


async def link_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        logger.warning("Blocked unauthorized message from user_id=%s", user_id)
        await message.reply_text(unauthorized_message(user_id))
        return

    text = message.text or ""
    url = extract_youtube_url(text)
    if not url:
        if "http://" in text or "https://" in text or "youtu" in text.lower():
            await message.reply_text(
                format_error(
                    "Link Error",
                    "Unsupported or malformed YouTube link. Please send a valid youtube.com or youtu.be URL.",
                    text.strip()[:120],
                )
            )
        return

    cooldown_wait = check_link_cooldown(user_id)
    if cooldown_wait is not None:
        await message.reply_text(
            format_error("Rate Limit", f"Please wait {cooldown_wait}s before sending another link.", url)
        )
        return

    status = await message.reply_text("🔍 **Fetching video details...**")
    try:
        meta = await asyncio.to_thread(fetch_video_metadata, url)
    except Exception as exc:
        logger.error("Metadata fetch failed for %s: %s", url, sanitize_error_text(str(exc)))
        cat, err_msg = classify_ytdlp_error(exc)
        await safe_edit(status, format_error(cat, err_msg, url))
        return

    req_id = uuid.uuid4().hex[:10]
    PENDING_REQUESTS[req_id] = {**meta, "user_id": user_id, "created_at": time.time()}

    keyboard = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton("🎵 Audio (MP3)", callback_data=f"mode:audio:{req_id}"),
                InlineKeyboardButton("🎬 Video", callback_data=f"mode:video:{req_id}"),
            ]
        ]
    )
    await safe_edit(
        status,
        f"🎬 **{meta['title']}**\n"
        f"👤 Channel: `{meta['uploader']}`\n"
        f"🔗 {url}\n\n"
        "Choose download format:",
        reply_markup=keyboard,
    )


async def callback_handler(client: Client, query: CallbackQuery) -> None:
    user_id = query.from_user.id if query.from_user else None
    if not is_authorized(user_id):
        logger.warning("Blocked unauthorized callback from user_id=%s", user_id)
        await query.answer("Access denied. This bot is restricted.", show_alert=True)
        return

    data = query.data or ""
    parts = data.split(":")
    if len(parts) != 3:
        await query.answer("Invalid action.", show_alert=True)
        return

    action, value, req_id = parts
    req = PENDING_REQUESTS.get(req_id)
    if not req:
        await query.answer("Session expired. Send the link again.", show_alert=True)
        await safe_edit(
            query.message,
            format_error("Link Error", "This selection session expired. Please resend the YouTube link."),
        )
        return

    if req.get("user_id") != user_id:
        await query.answer("This menu belongs to another user.", show_alert=True)
        return

    if action == "mode" and value == "video":
        await query.answer()
        avail = req["available_heights"]
        max_avail = max(avail) if avail else 0

        rows: List[List[InlineKeyboardButton]] = []
        row: List[InlineKeyboardButton] = []
        for label, height in QUALITIES:
            tag = "✅" if height <= max_avail else "❌"
            row.append(InlineKeyboardButton(f"{tag} {label}", callback_data=f"qual:{height}:{req_id}"))
            if len(row) == 4:
                rows.append(row)
                row = []
        if row:
            rows.append(row)
        rows.append([InlineKeyboardButton("⬅️ Back", callback_data=f"back:menu:{req_id}")])

        await safe_edit(
            query.message,
            f"🎬 **{req['title']}**\n"
            f"Max available resolution: `{max_avail}p`\n\n"
            "Select video quality (✅ available, ❌ unavailable on source):",
            reply_markup=InlineKeyboardMarkup(rows),
        )
        return

    if action == "back":
        await query.answer()
        keyboard = InlineKeyboardMarkup(
            [
                [
                    InlineKeyboardButton("🎵 Audio (MP3)", callback_data=f"mode:audio:{req_id}"),
                    InlineKeyboardButton("🎬 Video", callback_data=f"mode:video:{req_id}"),
                ]
            ]
        )
        await safe_edit(
            query.message,
            f"🎬 **{req['title']}**\nChoose download format:",
            reply_markup=keyboard,
        )
        return

    allowed, reason = check_download_rate_limit(user_id)
    if not allowed:
        await query.answer(reason[:190], show_alert=True)
        return

    if action == "mode" and value == "audio":
        await query.answer("Starting audio extraction...")
        await process_download(client, query.message, user_id, req, mode="audio", target_height=None)
    elif action == "qual":
        target_height = int(value)
        avail = req["available_heights"]
        max_avail = max(avail) if avail else 0
        if max_avail and target_height > max_avail:
            await query.answer(f"{target_height}p is not available (max is {max_avail}p).", show_alert=True)
            return
        await query.answer(f"Starting {target_height}p download...")
        await process_download(client, query.message, user_id, req, mode="video", target_height=target_height)


async def process_download(
    client: Client,
    status_msg: Message,
    user_id: int,
    req: Dict[str, Any],
    mode: str,
    target_height: Optional[int],
) -> None:
    url = req["url"]
    title = req["title"]

    USER_ACTIVE_JOBS[user_id] += 1
    record_download_attempt(user_id)

    try:
        free_mb = check_disk_space_mb()
        if free_mb < 150:
            await safe_edit(
                status_msg,
                format_error(
                    "Server Error (Low Disk Space)",
                    f"Only {free_mb:.1f} MB free on server disk. Please retry shortly.",
                    url,
                ),
            )
            return

        token = secrets.token_urlsafe(16)
        job_dir = DOWNLOAD_DIR / token
        job_dir.mkdir(parents=True, exist_ok=True)
        loop = asyncio.get_running_loop()

        label = "Audio (MP3)" if mode == "audio" else f"Video ({target_height}p)"
        await safe_edit(status_msg, f"⏳ **Initializing {label} download...**")

        try:
            file_path = await asyncio.to_thread(
                download_media_sync, url, mode, target_height, job_dir, loop, status_msg
            )
        except ValueError as ve:
            shutil.rmtree(job_dir, ignore_errors=True)
            if str(ve).startswith("SIZE_ERROR:"):
                await safe_edit(status_msg, format_error("Size Error", str(ve).replace("SIZE_ERROR: ", ""), url))
            else:
                await safe_edit(status_msg, format_error("Link / Format Error", str(ve), url))
            return
        except Exception as exc:
            shutil.rmtree(job_dir, ignore_errors=True)
            logger.error("Download failed for %s: %s", url, sanitize_error_text(str(exc)))
            cat, err_msg = classify_ytdlp_error(exc)
            await safe_edit(status_msg, format_error(cat, err_msg, url))
            return

        file_size = file_path.stat().st_size
        direct_url = (
            f"{BASE_URL}/download/{token}"
            if BASE_URL
            else "Set BASE_URL env var on Render to enable direct links"
        )
        bot_link = f"https://t.me/{BOT_USERNAME}?start=file_{token}"

        FILE_REGISTRY[token] = {
            "path": file_path,
            "dir": job_dir,
            "filename": file_path.name,
            "title": title,
            "size": file_size,
            "media_type": mode,
            "tg_file_id": None,
            "expires_at": time.time() + FILE_TTL_SECONDS,
        }

        if file_size > TELEGRAM_MAX_BYTES:
            await safe_edit(
                status_msg,
                format_error(
                    "Size Error (Telegram Limit)",
                    f"File is {human_size(file_size)}, which exceeds Telegram's 2 GB upload limit.",
                    url,
                )
                + f"\n\n🌐 **Direct Browser Download Link (valid {FILE_TTL_SECONDS // 60} mins):**\n{direct_url}",
            )
            return

        last_upload_edit = [0.0]

        async def upload_progress(current: int, total: int) -> None:
            now = time.monotonic()
            if now - last_upload_edit[0] >= 3.5 or current == total:
                last_upload_edit[0] = now
                pct = (current / total) * 100 if total else 0
                await safe_edit(
                    status_msg,
                    f"📤 **Uploading {label} to Telegram...**\n"
                    f"Progress: `{pct:.1f}%` ({human_size(current)} / {human_size(total)})",
                )

        await safe_edit(status_msg, f"📤 **Uploading {label} to Telegram...**")

        caption = (
            f"✅ **{title}**\n"
            f"🎞️ Format: `{label}` | 📦 Size: `{human_size(file_size)}`\n\n"
            f"🤖 **Bot File Link:** {bot_link}\n"
            f"🌐 **Direct Browser Link:** {direct_url}\n"
            f"_(Direct link expires in {FILE_TTL_SECONDS // 60} minutes)_"
        )

        try:
            if mode == "audio":
                sent = await client.send_audio(
                    chat_id=status_msg.chat.id,
                    audio=str(file_path),
                    title=title,
                    duration=req.get("duration", 0),
                    caption=caption,
                    progress=upload_progress,
                )
                FILE_REGISTRY[token]["tg_file_id"] = sent.audio.file_id
            else:
                sent = await client.send_video(
                    chat_id=status_msg.chat.id,
                    video=str(file_path),
                    duration=req.get("duration", 0),
                    supports_streaming=True,
                    caption=caption,
                    progress=upload_progress,
                )
                FILE_REGISTRY[token]["tg_file_id"] = sent.video.file_id

            await safe_edit(
                status_msg,
                f"✅ **Done!** Uploaded `{label}`.\n\n"
                f"🤖 **Bot File Link:** {bot_link}\n"
                f"🌐 **Direct Browser Link:** {direct_url}",
            )
        except Exception as exc:
            logger.error("Telegram upload failed for %s: %s", url, exc)
            await safe_edit(
                status_msg,
                format_error("Server / Telegram Upload Error", str(exc), url)
                + f"\n\n🌐 **Direct Browser Download Link:**\n{direct_url}",
            )
    finally:
        USER_ACTIVE_JOBS[user_id] = max(0, USER_ACTIVE_JOBS[user_id] - 1)


# --- HTTP Server for Render Health Check & Direct Browser Downloads ---
async def health_handler(request: web.Request) -> web.Response:
    return web.json_response(
        {
            "status": "ok",
            "bot": f"@{BOT_USERNAME}",
            "proxy_configured": bool(PROXY_URLS),
            "proxy_count": len(PROXY_URLS),
            "public_mode": not bool(ALLOWED_USERS),
        }
    )


async def direct_download_handler(request: web.Request) -> web.StreamResponse:
    token = request.match_info["token"]
    record = FILE_REGISTRY.get(token)
    if not record:
        return web.Response(status=404, text="Error: Download link not found or expired.")

    file_path: Path = record["path"]
    if not file_path.exists():
        return web.Response(status=410, text="Error: File was already cleaned up from the server.")

    safe_ascii = re.sub(r"[^A-Za-z0-9._-]", "_", record["filename"]) or "download"
    utf8_name = quote(record["filename"])
    headers = {
        "Content-Disposition": f'attachment; filename="{safe_ascii}"; filename*=UTF-8\'\'{utf8_name}'
    }
    return web.FileResponse(path=file_path, headers=headers)


async def cleanup_loop() -> None:
    while True:
        await asyncio.sleep(300)
        now = time.time()
        for rid in [k for k, v in PENDING_REQUESTS.items() if now - v["created_at"] > 1800]:
            PENDING_REQUESTS.pop(rid, None)
        for token, rec in list(FILE_REGISTRY.items()):
            if now > rec["expires_at"] and rec["dir"].exists():
                shutil.rmtree(rec["dir"], ignore_errors=True)
                logger.info("Cleaned up expired local file for token %s", token)


async def main() -> None:
    global BOT_USERNAME

    if not ALLOWED_USERS:
        logger.info("ALLOWED_USERS is empty: running in PUBLIC mode (anyone can use the bot).")
    else:
        logger.info("Allowlist active with %d authorized user(s).", len(ALLOWED_USERS))

    if PROXY_URLS:
        masked = ", ".join(mask_proxy_url(p) for p in PROXY_URLS)
        logger.info("Proxy mode active (%d endpoint(s)): %s", len(PROXY_URLS), masked)
    else:
        logger.warning("PROXY_URL is not set! YouTube will likely block Render's datacenter IP.")

    # 1. Start aiohttp web server (required by Render + serves direct download links)
    app = web.Application()
    app.router.add_get("/", health_handler)
    app.router.add_get("/health", health_handler)
    app.router.add_get("/download/{token}", direct_download_handler)

    runner = web.AppRunner(app)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", PORT)
    await site.start()
    logger.info("HTTP server listening on port %s", PORT)

    # 2. Initialize and start Telegram bot inside the active event loop
    bot = Client(
        name="yt_downloader_bot",
        api_id=API_ID,
        api_hash=API_HASH,
        bot_token=BOT_TOKEN,
        in_memory=True,
    )
    bot.add_handler(MessageHandler(id_handler, filters.command("id") & filters.private))
    bot.add_handler(MessageHandler(start_handler, filters.command("start") & filters.private))
    bot.add_handler(
        MessageHandler(link_handler, filters.text & filters.private & ~filters.command(["start", "id"]))
    )
    bot.add_handler(CallbackQueryHandler(callback_handler))

    await bot.start()
    me = await bot.get_me()
    BOT_USERNAME = me.username
    logger.info("Bot running as @%s", BOT_USERNAME)

    cleanup_task = asyncio.create_task(cleanup_loop())
    try:
        await asyncio.Event().wait()
    finally:
        cleanup_task.cancel()
        await bot.stop()
        await runner.cleanup()


if __name__ == "__main__":
    asyncio.run(main())
