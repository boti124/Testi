import os
import re
import time
import asyncio
import inspect
import logging
import secrets
from dataclasses import dataclass, field
from time import monotonic
from datetime import timezone, datetime, timedelta, UTC

import aiosqlite
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, CopyTextButton
from telegram.ext import Application, MessageHandler, ChatMemberHandler, ContextTypes, filters, CommandHandler, CallbackQueryHandler

try:
    from telethon import TelegramClient, errors as tl_errors, functions as tl_functions, types as tl_types
except ImportError:
    TelegramClient = None
    tl_errors = tl_functions = tl_types = None

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
OWNER_ID = int(os.getenv("OWNER_ID", "8801803105"))
API_ID = os.getenv("TELETHON_API_ID", "12010248").strip()
API_HASH = os.getenv("TELETHON_API_HASH", "25692897cdcab37afe96cf89e18b8f8d").strip()
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(BASE_DIR, "data")
DB_PATH = os.path.join(DATA_DIR, "moderation.sqlite3")
SESSION_PATH = os.path.join(DATA_DIR, "owner_user.session")
DUPLICATE_WARNING = "الیوت ننتو بگاد اینجا مگه جای الصاقه؟"
DUPLICATE_MIN_LENGTH = 200
DUPLICATE_MIN_MATCH = 80
EDIT_POLL_SECONDS = 5
logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("group-moderation")
owner_client = None
session_login_flow = {}
extra_session_clients = {}
watcher_tasks = {}
group_locks = {}

async def init_db():
    os.makedirs(DATA_DIR, exist_ok=True)
    async with aiosqlite.connect(DB_PATH) as db:
        await db.executescript("""
        CREATE TABLE IF NOT EXISTS group_settings(
            group_id INTEGER PRIMARY KEY,
            duplicate_enabled INTEGER NOT NULL DEFAULT 0,
            edit_lock_enabled INTEGER NOT NULL DEFAULT 0,
            auto_demote_enabled INTEGER NOT NULL DEFAULT 1,
            ban_limit INTEGER NOT NULL DEFAULT 5
        );
        CREATE TABLE IF NOT EXISTS duplicate_alerts(
            group_id INTEGER NOT NULL,
            message_id INTEGER NOT NULL,
            PRIMARY KEY(group_id,message_id)
        );
        CREATE TABLE IF NOT EXISTS message_cache(
            group_id INTEGER NOT NULL,
            message_id INTEGER NOT NULL,
            user_id INTEGER,
            body TEXT NOT NULL,
            PRIMARY KEY(group_id,message_id)
        );
        CREATE TABLE IF NOT EXISTS selected_admins(
            group_id INTEGER NOT NULL,
            admin_id INTEGER NOT NULL,
            PRIMARY KEY(group_id,admin_id)
        );
        CREATE TABLE IF NOT EXISTS edit_cursors(
            group_id INTEGER PRIMARY KEY,
            last_event_id INTEGER NOT NULL DEFAULT 0
        );
        CREATE TABLE IF NOT EXISTS ban_events(
            event_id INTEGER PRIMARY KEY,
            group_id INTEGER NOT NULL,
            admin_id INTEGER NOT NULL,
            target_id INTEGER NOT NULL,
            action_at REAL NOT NULL
        );
        CREATE TABLE IF NOT EXISTS demotion_claims(
            group_id INTEGER NOT NULL,
            admin_id INTEGER NOT NULL,
            reason TEXT NOT NULL DEFAULT '',
            PRIMARY KEY(group_id,admin_id)
        );
        """)
        await db.execute("UPDATE group_settings SET ban_limit=5")
        await db.commit()

async def ensure_group(group_id):
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute("INSERT OR IGNORE INTO group_settings(group_id) VALUES(?)", (int(group_id),))
        await db.commit()

async def group_settings(group_id):
    await ensure_group(group_id)
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("SELECT duplicate_enabled,edit_lock_enabled,auto_demote_enabled,ban_limit FROM group_settings WHERE group_id=?", (int(group_id),))
        row = await cur.fetchone()
    return {"duplicate": bool(row[0]), "edit": bool(row[1]), "guard": bool(row[2]), "limit": int(row[3])}

async def owner_only(update):
    return bool(update.effective_user and update.effective_user.id == OWNER_ID)

async def send_owner(context, text):
    try:
        await context.bot.send_message(OWNER_ID, text)
    except Exception:
        log.exception("Could not notify owner")

def longest_common_run(a, b, minimum=DUPLICATE_MIN_MATCH):
    if not a or not b:
        return None
    best = None
    best_len = 0
    checked = 0
    for width in range(min(len(a), len(b)), minimum - 1, -1):
        if width < best_len:
            break
        positions = {}
        for i in range(0, len(b) - width + 1):
            positions.setdefault(b[i:i + width], []).append(i)
        for j in range(0, len(a) - width + 1):
            needle = a[j:j + width]
            for i in positions.get(needle, ()):
                left_a, left_b = j, i
                right_a, right_b = j + width, i + width
                while left_a and left_b and a[left_a - 1] == b[left_b - 1]:
                    left_a -= 1
                    left_b -= 1
                while right_a < len(a) and right_b < len(b) and a[right_a] == b[right_b]:
                    right_a += 1
                    right_b += 1
                size = right_a - left_a
                if size > best_len:
                    best_len = size
                    best = (a[left_a:right_a], left_a, left_b)
                    if size == min(len(a), len(b)):
                        return best
                checked += 1
                if checked > 12000:
                    return best if best_len >= minimum else None
    return best if best_len >= minimum else None

async def cache_message(group_id, message, user_id, body):
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute("INSERT OR REPLACE INTO message_cache(group_id,message_id,user_id,body) VALUES(?,?,?,?)",
                         (int(group_id), int(message.message_id), int(user_id), body))
        await db.execute("""DELETE FROM message_cache WHERE group_id=? AND message_id NOT IN
                         (SELECT message_id FROM message_cache WHERE group_id=? ORDER BY message_id DESC LIMIT 500)""",
                         (int(group_id), int(group_id)))
        await db.commit()

async def duplicate_guard(update, context, message, group_id):
    body = message.text or message.caption or ""
    if len(body) <= DUPLICATE_MIN_LENGTH:
        return
    try:
        member = await context.bot.get_chat_member(group_id, update.effective_user.id)
        if str(member.status).lower() in ("creator", "administrator"):
            return
    except Exception:
        return
    lock = group_locks.setdefault(group_id, asyncio.Lock())
    async with lock:
        await cache_message(group_id, message, update.effective_user.id, body)
        async with aiosqlite.connect(DB_PATH) as db:
            cur = await db.execute("SELECT message_id,body FROM message_cache WHERE group_id=? AND message_id<? ORDER BY message_id DESC",
                                   (group_id, int(message.message_id)))
            previous = await cur.fetchall()
        match = None
        for old_id, old_body in previous:
            found = longest_common_run(body, old_body)
            if found:
                match = (int(old_id), old_body, found)
                break
        if not match:
            return
        old_id, old_body, (snippet, _, _) = match
        async with aiosqlite.connect(DB_PATH) as db:
            cur = await db.execute("INSERT OR IGNORE INTO duplicate_alerts(group_id,message_id) VALUES(?,?)",
                                   (group_id, int(message.message_id)))
            await db.commit()
            if cur.rowcount == 0:
                return
        quote = snippet[:200]
        for target_id in (old_id, int(message.message_id)):
            try:
                await context.bot.send_message(group_id, f"«{quote}»\n{DUPLICATE_WARNING}", reply_to_message_id=target_id)
            except Exception:
                log.exception("Duplicate alert failed")
        for target_id in (old_id, int(message.message_id)):
            try:
                await context.bot.pin_chat_message(group_id, target_id, disable_notification=True)
            except Exception:
                log.exception("Could not pin duplicate")

def telethon_signature(message):
    media = getattr(message, "media", None)
    if media is None:
        return ("none", "")
    document = getattr(media, "document", None)
    photo = getattr(media, "photo", None)
    if document is not None:
        return (type(document).__name__, str(getattr(document, "id", "")))
    if photo is not None:
        return ("photo", str(getattr(photo, "id", "")))
    return (type(media).__name__, str(getattr(media, "id", "")))

def edited_messages(event):
    action = getattr(event, "action", None)
    old = getattr(action, "prev_message", None) or getattr(event, "old", None)
    new = getattr(action, "new_message", None) or getattr(event, "new", None)
    if old is None or new is None or not hasattr(old, "id") or not hasattr(new, "id"):
        return None, None
    return old, new

async def process_edit_event(client, group_id, event):
    old, new = edited_messages(event)
    if old is None or telethon_signature(old) == telethon_signature(new):
        return
    try:
        await client.delete_messages(int(group_id), [int(new.id)], revoke=True)
        log.info("Removed changed-media edit in %s/%s", group_id, new.id)
    except Exception:
        log.exception("Failed to remove edited media")

async def get_cursor(group_id):
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("SELECT last_event_id FROM edit_cursors WHERE group_id=?", (group_id,))
        row = await cur.fetchone()
    return int(row[0]) if row else None

async def set_cursor(group_id, value):
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute("""INSERT INTO edit_cursors(group_id,last_event_id) VALUES(?,?)
                         ON CONFLICT(group_id) DO UPDATE SET last_event_id=MAX(last_event_id,excluded.last_event_id)""",
                         (group_id, int(value)))
        await db.commit()

async def start_edit_watcher(group_id):
    global owner_client
    if owner_client is None or not owner_client.is_connected() or not await owner_client.is_user_authorized():
        raise RuntimeError("سشن Telethon آماده نیست؛ ابتدا !session را در پیوی مین‌بات اجرا کنید.")
    current = watcher_tasks.get(group_id)
    if current and not current.done():
        return
    entity = await owner_client.get_entity(group_id)
    cursor = await get_cursor(group_id)
    if cursor is None:
        cursor = 0
        await set_cursor(group_id, cursor)
    async def watcher():
        nonlocal cursor
        while True:
            settings = await group_settings(group_id)
            if not settings["edit"]:
                return
            try:
                events = []
                async for event in owner_client.iter_admin_log(entity, limit=None, edit=True, min_id=cursor):
                    events.append(event)
                current_cursor = cursor
                for event in sorted(events, key=lambda item: int(getattr(item, "id", 0) or 0)):
                    event_id = int(getattr(event, "id", 0) or 0)
                    if event_id > current_cursor:
                        await process_edit_event(owner_client, group_id, event)
                        current_cursor = event_id
                        await set_cursor(group_id, event_id)
                cursor = current_cursor
                await asyncio.sleep(EDIT_POLL_SECONDS)
            except asyncio.CancelledError:
                raise
            except Exception:
                log.exception("Recent Actions watcher failed for %s", group_id)
                await asyncio.sleep(10)
    watcher_tasks[group_id] = asyncio.create_task(watcher(), name=f"edit-lock-{group_id}")

async def connect_owner_session():
    global owner_client
    if TelegramClient is None:
        raise RuntimeError("Telethon نصب نیست.")
    if not os.path.exists(SESSION_PATH):
        raise RuntimeError("سشن ساخته نشده است؛ از پنل، گزینه ساخت سشن با شماره تلفن را اجرا کن.")
    if owner_client is None:
        owner_client = TelegramClient(SESSION_PATH, int(API_ID), API_HASH)
    if not owner_client.is_connected():
        await owner_client.connect()
    if not await owner_client.is_user_authorized():
        raise RuntimeError("سشن مجاز نیست؛ از پنل دوباره با شماره تلفن وارد شو.")
    me = await owner_client.get_me()
    if not me or int(me.id) != OWNER_ID:
        raise RuntimeError("فایل سشن متعلق به OWNER_ID تنظیم‌شده نیست.")
    return owner_client

async def install_command(update, context, message):
    raw = (message.text or "").strip().lower()
    mapping = {
        "install_edit_lock!": ("edit_lock_enabled", True),
        "delete_edit_lock!": ("edit_lock_enabled", False),
    }
    if raw not in mapping:
        return False
    if not await owner_only(update):
        return True
    chat = update.effective_chat
    if not chat or chat.type not in ("group", "supergroup"):
        await message.reply_text("این دستور فقط داخل گروه اجرا می‌شود.")
        return True
    column, enabled = mapping[raw]
    await ensure_group(chat.id)
    if enabled and column == "duplicate_enabled":
        bot_member = await context.bot.get_chat_member(chat.id, context.bot.id)
        if str(bot_member.status).lower() != "administrator" or not getattr(bot_member, "can_pin_messages", False):
            await message.reply_text("مین‌بات باید ادمین و دارای دسترسی پین‌کردن پیام باشد.")
            return True
    if enabled and column == "edit_lock_enabled":
        try:
            client = await connect_owner_session()
            entity = await client.get_entity(chat.id)
            me = await client.get_me()
            permissions = await client.get_permissions(entity, me)
            if not getattr(permissions, "is_admin", False) or not getattr(permissions, "delete_messages", False):
                await message.reply_text("سشن مالک باید در گروه ادمین و دارای دسترسی حذف پیام باشد.")
                return True
        except Exception as exc:
            await message.reply_text(f"سشن آماده نیست: {type(exc).__name__}: {exc}")
            return True
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute(f"UPDATE group_settings SET {column}=? WHERE group_id=?", (int(enabled), chat.id))
        await db.commit()
    if enabled and column == "edit_lock_enabled":
        await start_edit_watcher(chat.id)
    if not enabled and column == "edit_lock_enabled":
        task = watcher_tasks.pop(chat.id, None)
        if task:
            task.cancel()
    await message.reply_text(" قابلیت فعال شد." if enabled else " قابلیت غیرفعال شد.")
    return True

async def admin_ban_guard(update, context):
    change = update.chat_member
    chat = update.effective_chat
    if not change or not chat or chat.type not in ("group", "supergroup"):
        return
    old = change.old_chat_member
    new = change.new_chat_member
    if str(old.status).lower() == "kicked" or str(new.status).lower() != "kicked":
        return
    settings = await group_settings(chat.id)
    if not settings["guard"]:
        return
    actor = change.from_user
    target = new.user
    if not actor or actor.id in (OWNER_ID, context.bot.id):
        return
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("SELECT 1 FROM selected_admins WHERE group_id=? AND admin_id=?", (chat.id, actor.id))
        if not await cur.fetchone():
            return
    try:
        actor_member = await context.bot.get_chat_member(chat.id, actor.id)
        if str(actor_member.status).lower() != "administrator":
            return
    except Exception:
        return
    event_id = int(update.update_id)
    action_at = change.date.timestamp() if getattr(change, "date", None) else time.time()
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("INSERT OR IGNORE INTO ban_events VALUES(?,?,?,?,?)",
                               (event_id, chat.id, actor.id, target.id, action_at))
        if cur.rowcount == 0:
            return
        await db.execute("DELETE FROM ban_events WHERE action_at<?", (time.time() - 30 * 86400,))
        cur = await db.execute("SELECT COUNT(*) FROM ban_events WHERE group_id=? AND admin_id=? AND action_at>=?",
                               (chat.id, actor.id, time.time() - 86400))
        count = int((await cur.fetchone())[0])
        cur = await db.execute("SELECT 1 FROM demotion_claims WHERE group_id=? AND admin_id=?", (chat.id, actor.id))
        already = await cur.fetchone()
        await db.commit()
    if count <= settings["limit"] or already:
        return
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("INSERT OR IGNORE INTO demotion_claims(group_id,admin_id,reason) VALUES(?,?,?)",
                               (chat.id, actor.id, "guard_pending"))
        await db.commit()
        if cur.rowcount == 0:
            return
    try:
        bot_member = await context.bot.get_chat_member(chat.id, context.bot.id)
        if str(bot_member.status).lower() != "administrator" or not getattr(bot_member, "can_promote_members", False):
            async with aiosqlite.connect(DB_PATH) as db:
                await db.execute("DELETE FROM demotion_claims WHERE group_id=? AND admin_id=?", (chat.id, actor.id))
                await db.commit()
            await send_owner(context, f"سقف بن رد شد ولی مین‌بات دسترسی can_promote_members ندارد. گروه {chat.id}، ادمین {actor.id}، تعداد {count}")
            return
        await context.bot.promote_chat_member(chat.id, actor.id, **{
            "can_change_info": False, "can_delete_messages": False, "can_invite_users": False,
            "can_restrict_members": False, "can_pin_messages": False, "can_promote_members": False,
            "can_manage_chat": False, "can_manage_video_chats": False, "can_post_messages": False,
            "can_edit_messages": False, "can_manage_topics": False
        })
        reason = f"بیش از {settings['limit']} بن در ۲۴ ساعت؛ دسترسی ادمینی برداشته شد. تعداد: {count}"
        async with aiosqlite.connect(DB_PATH) as db:
            await db.execute("UPDATE demotion_claims SET reason=? WHERE group_id=? AND admin_id=?", (reason, chat.id, actor.id))
            await db.commit()
        await send_owner(context, f" ضدتبر اجرا شد\nگروه: {chat.title} ({chat.id})\nادمین: {actor.id}\nبن در ۲۴ ساعت: {count}\nدسترسی ادمینی برداشته شد.")
    except Exception as exc:
        async with aiosqlite.connect(DB_PATH) as db:
            await db.execute("DELETE FROM demotion_claims WHERE group_id=? AND admin_id=?", (chat.id, actor.id))
            await db.commit()
        log.exception("Admin demotion failed")
        await send_owner(context, f"ضدتبر نتوانست ادمین {actor.id} را در گروه {chat.id} تنزل دهد: {type(exc).__name__}: {exc}")




                                                                                
CLEANUP_PREVIEW_SECONDS = 300
CLEANUP_KICK_SECONDS = 120
CLEANUP_BAN_INTERVAL_SECONDS = 0.1
CLEANUP_KICK_INTERVAL_SECONDS = 1.0
cleanup_previews = {}
cleanup_busy = set()

@dataclass
class CleanupPreview:
    chat_id: int
    chat_title: str
    actor_id: int
    targets: list
    basic_group: bool = False
    token: str = field(default_factory=lambda: secrets.token_urlsafe(10))
    action: str | None = None
    running: bool = False
    expires: float = field(default_factory=lambda: monotonic() + CLEANUP_PREVIEW_SECONDS)
    message_id: int | None = None
    stop: asyncio.Event = field(default_factory=asyncio.Event)
    mode: str | None = None

def cleanup_keyboard(preview, stage="choose"):
    if stage == "choose":
        rows = []
        if not preview.basic_group:
            rows.append([InlineKeyboardButton(" مسدودسازی دائمی اعضای عادی", callback_data=f"cl:{preview.token}:ban")])
        rows.append([InlineKeyboardButton(" اخراج موقت", callback_data=f"cl:{preview.token}:kick")])
        rows.append([InlineKeyboardButton("لغو", callback_data=f"cl:{preview.token}:cancel")])
        return InlineKeyboardMarkup(rows)
    if stage == "mode":
        return InlineKeyboardMarkup([
            [InlineKeyboardButton(" فقط سشن اصلی (مستقل)", callback_data=f"cl:{preview.token}:single")],
            [InlineKeyboardButton(" تقسیم ثابت بین همه سشن‌ها", callback_data=f"cl:{preview.token}:shared")],
            [InlineKeyboardButton("لغو", callback_data=f"cl:{preview.token}:cancel")]
        ])
    if stage == "confirm":
        mode_label = "تقسیم ثابت بین سشن‌های فعال" if preview.mode == "shared" else "فقط سشن اصلی"
        return InlineKeyboardMarkup([
            [InlineKeyboardButton(f"تأیید {preview.action}", callback_data=f"cl:{preview.token}:confirm")],
            [InlineKeyboardButton("تغییر نحوه اجرا", callback_data=f"cl:{preview.token}:mode")],
            [InlineKeyboardButton("لغو", callback_data=f"cl:{preview.token}:cancel")]
        ])
    if stage == "running":
        return InlineKeyboardMarkup([[InlineKeyboardButton(" توقف", callback_data=f"cl:{preview.token}:stop")]])
    return None

async def cleanup_command(update, context, group_id_arg=None):
    if not update.effective_user:
        return
    msg = update.effective_message
    chat = update.effective_chat
    if not msg:
        return
    # Cleanup is controlled in the bot's private chat, but all group actions
    # are executed by the owner's Telethon user session. The bot need not be
    # a member/admin of the target group.
    if update.effective_user.id != OWNER_ID:
        await msg.reply_text(" فقط مالک ربات می‌تواند پاک‌سازی را اجرا کند.")
        return
    if not chat or chat.type != "private":
        await msg.reply_text("برای اجرای پاک‌سازی، در پیوی ربات شناسه گروه را وارد کن.")
        return
    args = [str(group_id_arg)] if group_id_arg is not None else context.args
    if not args or len(args) != 1 or not re.fullmatch(r"-[1-9][0-9]{0,15}", args[0]):
        await msg.reply_text("شناسه عددی گروه معتبر نیست.")
        return
    try:
        client = await connect_owner_session()
        target_id = int(args[0])
        entity = await client.get_entity(target_id)
        if not isinstance(entity, (tl_types.Chat, tl_types.Channel)) or getattr(entity, "migrated_to", None):
            raise RuntimeError("گروه یا کانال فعال و معتبری انتخاب نشده است.")
        if isinstance(entity, tl_types.Channel) and getattr(entity, "broadcast", False):
            raise RuntimeError("این قابلیت برای گروه‌هاست، نه کانال پخش.")
        if target_id in cleanup_busy:
            raise RuntimeError("برای این گروه یک بررسی یا عملیات در حال اجراست.")
                                                                                                
        # Do not call Bot API get_chat_member here: the bot may not be in the
        # target group. Authorization is based on the logged-in owner session
        # and its actual Telegram admin rights in that group.
        me = await client.get_me()
        owner_permissions = await client.get_permissions(entity, me)
        if not getattr(owner_permissions, "is_admin", False) or not getattr(owner_permissions, "ban_users", False):
            raise RuntimeError("اکانت سشن مالک باید در گروه ادمین و دارای دسترسی مسدودسازی باشد.")
        participants = await client.get_participants(entity)
        if not participants:
            raise RuntimeError("تلگرام فهرست اعضا را برنگرداند؛ دسترسی سشن را بررسی کن.")
        targets = []
        for user in participants:
            if user.id in (me.id, context.bot.id):
                continue
            role = getattr(user, "participant", None)
            if isinstance(role, (tl_types.ChannelParticipantCreator, tl_types.ChannelParticipantAdmin,
                                 tl_types.ChatParticipantCreator, tl_types.ChatParticipantAdmin)):
                continue
            targets.append((int(user.id), int(getattr(user, "access_hash", 0) or 0)))
        if not targets:
            await msg.reply_text(f"{entity.title}\nعضو واجد شرایطی برای حذف پیدا نشد.")
            return
        preview = CleanupPreview(target_id, entity.title, update.effective_user.id, targets,
                                 basic_group=isinstance(entity, tl_types.Chat))
        cleanup_busy.add(target_id)
        cleanup_previews[preview.token] = preview
        preview_msg = await msg.reply_text(
            f"گروه: {entity.title} ({target_id})\n"
            f"اعضای قابل مشاهده: {len(participants)}\n"
            f"اعضای واجد شرایط: {len(targets)}\n"
            "مالک و ادمین‌ها حذف نمی‌شوند.\n\n"
            "نوع عملیات را انتخاب کن. برای هدف فعلی، مسدودسازی دائمی اعضای عادی را انتخاب کن. مالک و ادمین‌ها مستثنا هستند؛ بررسی تا ۵ دقیقه اعتبار دارد.",
            reply_markup=cleanup_keyboard(preview)
        )
        preview.message_id = preview_msg.message_id
        context.application.create_task(cleanup_expire(preview.token))
    except Exception as exc:
        log.exception("Cleanup preview failed")
        await msg.reply_text(f" بررسی انجام نشد: {type(exc).__name__}: {exc}")

async def cleanup_expire(token):
    await asyncio.sleep(CLEANUP_PREVIEW_SECONDS)
    preview = cleanup_previews.get(token)
    if preview and not preview.running:
        cleanup_previews.pop(token, None)
        cleanup_busy.discard(preview.chat_id)

async def cleanup_callback(update, context):
    query = update.callback_query
    if not query or not query.from_user:
        return
    parts = (query.data or "").split(":")
    if len(parts) != 3 or parts[0] != "cl":
        return
    preview = cleanup_previews.get(parts[1])
    choice = parts[2]
    if (not preview or query.from_user.id != preview.actor_id or
        query.message.chat.type != "private" or query.message.message_id != preview.message_id):
        await query.answer("این بررسی معتبر نیست؛ دوباره /cleanup را اجرا کن.", show_alert=True)
        return
    if monotonic() >= preview.expires and not preview.running:
        cleanup_previews.pop(preview.token, None)
        cleanup_busy.discard(preview.chat_id)
        await query.answer("مهلت بررسی تمام شده است.", show_alert=True)
        return
    if choice == "cancel":
        preview.stop.set()
        cleanup_previews.pop(preview.token, None)
        cleanup_busy.discard(preview.chat_id)
        await query.answer("لغو شد.")
        await query.edit_message_text("عملیات لغو شد؛ هیچ عضوی حذف نشد.")
        return
    if choice == "stop" and preview.running:
        preview.stop.set()
        await query.answer("پس از درخواست جاری متوقف می‌شود.")
        return
    if choice in ("kick", "ban") and not preview.running and preview.action is None:
        if choice == "ban" and preview.basic_group:
            await query.answer("مسدودسازی دائمی در گروه پایه پشتیبانی نمی‌شود.", show_alert=True)
            return
        preview.action = choice
        await query.answer()
        await query.edit_message_text(
            f"گروه: {preview.chat_title}\n"
            f"{'اخراج موقت' if choice == 'kick' else 'مسدودسازی دائمی'}\n"
            "نحوه اجرای عملیات را انتخاب کن:",
            reply_markup=cleanup_keyboard(preview, "mode")
        )
        return
    if choice == "mode" and preview.action and not preview.running:
        await query.answer()
        await query.edit_message_text("نحوه اجرای عملیات را انتخاب کن:", reply_markup=cleanup_keyboard(preview, "mode"))
        return
    if choice in ("single", "shared") and preview.action and not preview.running:
        preview.mode = choice
        await query.answer()
        mode_label = "تقسیم ثابت بین همه سشن‌های فعال" if choice == "shared" else "فقط سشن اصلی"
        await query.edit_message_text(
            f"گروه: {preview.chat_title}\n"
            f"عملیات: {'اخراج موقت' if preview.action == 'kick' else 'مسدودسازی دائمی'}\n"
            f"نحوه اجرا: {mode_label}\n"
            f"تعداد هدف‌ها: {len(preview.targets)}\n"
            "در حالت تقسیم ثابت، سهم هر سشن از ابتدا تعیین می‌شود و در صورت FloodWait سهم آن به حساب دیگری منتقل نمی‌شود.",
            reply_markup=cleanup_keyboard(preview, "confirm")
        )
        return
    if choice != "confirm" or not preview.action or not preview.mode or preview.running:
        await query.answer("از دکمه فعلی استفاده کن.")
        return
    preview.running = True
    await query.answer()
    await query.edit_message_text(" عملیات شروع شد…", reply_markup=cleanup_keyboard(preview, "running"))
    totals = {"removed": 0, "skipped": 0, "failed": 0}
    failure_rows = []
    worker_rows = []
    progress_lock = asyncio.Lock()
    try:
        clients = []
        if preview.mode == "single":
            clients = [("owner", await connect_owner_session())]
        else:
            # Each account receives a fixed, non-overlapping slice before any
            # request is sent. A FloodWait pauses only that account's slice;
            # no other account inherits or retries its unfinished targets.
            try:
                clients.append(("owner", await connect_owner_session()))
            except Exception as exc:
                log.warning("Owner session unavailable for shared cleanup: %s", exc)
            for path, extra in sorted(extra_session_clients.items()):
                try:
                    if extra.is_connected() and await extra.is_user_authorized():
                        me_extra = await extra.get_me()
                        clients.append((f"account-{me_extra.id}", extra))
                except Exception:
                    log.exception("Could not inspect extra session %s", path)
        # Deduplicate clients by Telegram account id.
        unique = []
        seen_ids = set()
        for label, client in clients:
            me = await client.get_me()
            if not me or me.id in seen_ids:
                continue
            seen_ids.add(me.id)
            unique.append((label, client, me))
        if not unique:
            raise RuntimeError("هیچ سشن مجاز و متصلی برای اجرای عملیات وجود ندارد.")
        if preview.mode == "shared":
            shards = [preview.targets[i::len(unique)] for i in range(len(unique))]
        else:
            shards = [preview.targets]
        worker_rows = [{"account": str(me.id), "name": getattr(me, "first_name", ""),
                        "assigned": len(shards[i]), "removed": 0, "skipped": 0,
                        "failed": 0, "status": "در حال بررسی"}
                       for i, (_, _, me) in enumerate(unique)]
        cleanup_rate_lock = asyncio.Lock()
        last_cleanup_action_at = 0.0
        cleanup_action_interval = (CLEANUP_BAN_INTERVAL_SECONDS if preview.action == "ban"
                                   else CLEANUP_KICK_INTERVAL_SECONDS)

        async def perform_cleanup_action(action_call):
            nonlocal last_cleanup_action_at
            async with cleanup_rate_lock:
                wait = cleanup_action_interval - (monotonic() - last_cleanup_action_at)
                if wait > 0:
                    await asyncio.sleep(wait)
                try:
                    return await action_call()
                finally:
                    last_cleanup_action_at = monotonic()

        async def run_account(index, client, me, targets):
            row = worker_rows[index]
            if not targets:
                row["status"] = "سهمی تخصیص نیافت"
                return
            try:
                entity = await client.get_entity(preview.chat_id)
                permissions = await client.get_permissions(entity, me)
                if not getattr(permissions, "is_admin", False) or not getattr(permissions, "ban_users", False):
                    row["status"] = "فاقد دسترسی لازم"
                    row["failed"] += len(targets)
                    return
                account_peers = {}
                for user_id, _owner_access_hash in targets:
                    if preview.stop.is_set():
                        row["status"] = "متوقف‌شده توسط مالک"
                        return
                    try:
                        # Access hashes are account-specific. Resolve in this
                        # account's own cache; if absent, build a lookup from
                        # participants visible to this account.
                        try:
                            peer = await client.get_input_entity(int(user_id))
                        except (ValueError, TypeError):
                            if not account_peers:
                                async for participant in client.iter_participants(entity):
                                    if getattr(participant, "access_hash", None):
                                        account_peers[int(participant.id)] = tl_types.InputPeerUser(
                                            int(participant.id), int(participant.access_hash))
                            peer = account_peers.get(int(user_id))
                            if peer is None:
                                raise ValueError("حساب به اطلاعات این عضو دسترسی ندارد")
                        if isinstance(entity, tl_types.Chat):
                            if preview.action == "ban":
                                row["skipped"] += 1
                                continue
                            await perform_cleanup_action(lambda: client(tl_functions.messages.DeleteChatUserRequest(entity.id, peer)))
                        else:
                            try:
                                result = await client(tl_functions.channels.GetParticipantRequest(entity, peer))
                                role = result.participant
                            except tl_errors.UserNotParticipantError:
                                row["skipped"] += 1
                                continue
                            if isinstance(role, (tl_types.ChannelParticipantCreator, tl_types.ChannelParticipantAdmin)):
                                row["skipped"] += 1
                                continue
                            until = datetime.now(UTC) + timedelta(seconds=CLEANUP_KICK_SECONDS) if preview.action == "kick" else None
                            rights = tl_types.ChatBannedRights(until_date=until, view_messages=True)
                            await perform_cleanup_action(lambda: client(tl_functions.channels.EditBannedRequest(entity, peer, rights)))
                        row["removed"] += 1
                    except tl_errors.FloodWaitError as exc:
                        row["status"] = f"FloodWait؛ توقف همین حساب برای {exc.seconds} ثانیه"
                        log.warning("Account %s hit FloodWait; its fixed shard is left pending", me.id)
                        return
                    except Exception as exc:
                        row["failed"] += 1
                        async with progress_lock:
                            failure_rows.append(f"{me.id}\t{user_id}\t{type(exc).__name__}")
                if row["status"] == "در حال بررسی":
                    row["status"] = "سهم تخصیص‌یافته تمام شد"
            except Exception as exc:
                row["status"] = f"خطای حساب: {type(exc).__name__}"
                row["failed"] += len(targets)
                log.exception("Cleanup worker failed for account %s", me.id)
            finally:
                async with progress_lock:
                    totals["removed"] += row["removed"]
                    totals["skipped"] += row["skipped"]
                    totals["failed"] += row["failed"]

        await asyncio.gather(*(run_account(i, client, me, shards[i])
                               for i, (_, client, me) in enumerate(unique)))
        details = "\n".join(
            f"• {r['name']} ({r['account']}): سهم {r['assigned']} | انجام {r['removed']} | رد {r['skipped']} | خطا {r['failed']} | {r['status']}"
            for r in worker_rows
        )
        status = " متوقف شد." if preview.stop.is_set() else " پردازش سهم‌های تخصیص‌یافته پایان یافت."
        await query.edit_message_text(
            f"{status}\nگروه: {preview.chat_title}\n"
            f"انجام‌شده: {totals['removed']}\nردشده: {totals['skipped']}\nخطا: {totals['failed']}\n\n"
            f"گزارش سشن‌ها:\n{details}"
        )
        if failure_rows:
            data = ("account_id\tuser_id\terror\n" + "\n".join(failure_rows)).encode()
            from io import BytesIO
            file = BytesIO(data); file.name = "cleanup_failures.tsv"
            await context.bot.send_document(chat_id=preview.actor_id, document=file,
                                            caption="فهرست خطاهای عملیات پاک‌سازی")
    except Exception as exc:
        log.exception("Cleanup operation interrupted")
        try:
            await query.edit_message_text(
                f" عملیات کامل نشد: {type(exc).__name__}: {exc}\n"
                f"انجام‌شده: {totals['removed']} | ردشده: {totals['skipped']} | خطا: {totals['failed']}"
            )
        except Exception:
            pass
    finally:
        cleanup_previews.pop(preview.token, None)
        cleanup_busy.discard(preview.chat_id)


                                                                
from zoneinfo import ZoneInfo
from telegram import InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import CommandHandler, CallbackQueryHandler

TEHRAN = ZoneInfo("Asia/Tehran")
UPLOAD_INTERVAL_SECONDS = 1
uploader_task = None
uploader_wakeup = None

async def uploader_init_db():
    async with aiosqlite.connect(DB_PATH) as db:
        await db.executescript("""
        CREATE TABLE IF NOT EXISTS uploader_config(
            id INTEGER PRIMARY KEY CHECK(id=1),
            target_id INTEGER,
            start_time TEXT,
            enabled INTEGER NOT NULL DEFAULT 0,
            enabled_since TEXT
        );
        INSERT OR IGNORE INTO uploader_config(id,enabled) VALUES(1,0);
        CREATE TABLE IF NOT EXISTS uploader_media(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            media_type TEXT NOT NULL,
            file_id TEXT NOT NULL,
            caption TEXT NOT NULL DEFAULT ''
        );
        CREATE TABLE IF NOT EXISTS uploader_daily(
            day TEXT PRIMARY KEY,
            sent INTEGER NOT NULL DEFAULT 0
        );
        CREATE TABLE IF NOT EXISTS uploader_daily_items(
            day TEXT NOT NULL,
            media_id INTEGER NOT NULL,
            PRIMARY KEY(day,media_id)
        );
        """)
        cur = await db.execute("PRAGMA table_info(uploader_config)")
        uploader_columns = {row[1] for row in await cur.fetchall()}
        if "enabled_since" not in uploader_columns:
            await db.execute("ALTER TABLE uploader_config ADD COLUMN enabled_since TEXT")
        await db.commit()

async def uploader_config():
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("SELECT target_id,start_time,enabled,enabled_since FROM uploader_config WHERE id=1")
        row = await cur.fetchone()
    return row or (None, None, 0, None)

def uploader_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("روشن کردن زمان‌بندی", callback_data="up_on"),
         InlineKeyboardButton("خاموش کردن", callback_data="up_off")],
        [InlineKeyboardButton("وضعیت", callback_data="up_status")]
    ])

async def uploader_status_text():
    target, start_time, enabled, enabled_since = await uploader_config()
    async with aiosqlite.connect(DB_PATH) as db:
        cur = await db.execute("SELECT COUNT(*) FROM uploader_media")
        count = int((await cur.fetchone())[0])
        today = datetime.now(TEHRAN).date().isoformat()
        cur = await db.execute("SELECT sent FROM uploader_daily WHERE day=?", (today,))
        row = await cur.fetchone()
    sent = int(row[0]) if row else 0
    return (f"وضعیت: {'روشن' if enabled else 'خاموش'}\n"
            f"گروه مقصد: {target or 'تنظیم نشده'}\n"
            f"ساعت شروع: {start_time or 'تنظیم نشده'} (وقت ایران)\n"
            f"رسانه‌های صف: {count}\n"
            f"ارسال امروز: {sent}\n"
            f"فاصلهٔ ارسال: حداقل {UPLOAD_INTERVAL_SECONDS} ثانیه")

async def uploader_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await owner_only(update):
        return
    msg = update.effective_message
    await uploader_init_db()
    args = context.args
    cmd = (msg.text or "").split()[0].lower()
    if cmd == "/uploader":
        await msg.reply_text(
            "آپلودر زمان‌بندی‌شده\n"
            "تنظیم مقصد: /uploadtarget -1001234567890\n"
            "تنظیم ساعت ایران: /uploadtime 21:30\n"
            "افزودن رسانه: عکس/ویدئو/GIF/استیکر را همین‌جا در پیوی بفرست\n"
            "برای کنترل از دکمه‌های زیر استفاده کن.",
            reply_markup=uploader_keyboard())
    elif cmd == "/uploadtarget":
        if len(args) != 1:
            await msg.reply_text("نمونه: /uploadtarget -1001234567890"); return
        try:
            target = int(args[0])
        except ValueError:
            await msg.reply_text("آیدی گروه باید عددی باشد."); return
        async with aiosqlite.connect(DB_PATH) as db:
            await db.execute("UPDATE uploader_config SET target_id=? WHERE id=1", (target,))
            await db.commit()
        await msg.reply_text(f"آیدی مقصد ثبت شد: {target}")
    elif cmd == "/uploadtime":
        if len(args) != 1 or not re.fullmatch(r"(?:[01]\d|2[0-3]):[0-5]\d", args[0]):
            await msg.reply_text("ساعت را به شکل HH:MM وارد کن؛ مثلاً /uploadtime 21:30"); return
        async with aiosqlite.connect(DB_PATH) as db:
            await db.execute("UPDATE uploader_config SET start_time=? WHERE id=1", (args[0],))
            await db.commit()
        await msg.reply_text(f"زمان شروع روی {args[0]} به وقت ایران تنظیم شد.")
    elif cmd == "/uploadclear":
        async with aiosqlite.connect(DB_PATH) as db:
            await db.execute("DELETE FROM uploader_media")
            await db.commit()
        await msg.reply_text("صف رسانه‌ها پاک شد.")
    elif cmd == "/uploadstatus":
        await msg.reply_text(await uploader_status_text(), reply_markup=uploader_keyboard())

async def handle_panel_media(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await owner_only(update):
        return
    msg = update.effective_message
    if not msg or not msg.chat or msg.chat.type != "private":
        return
    pending = context.user_data.get("panel_pending")
    if pending == "session_upload":
        context.user_data["_skip_uploader_once"] = True
        if not msg.document or not msg.document.file_name or not msg.document.file_name.endswith(".session"):
            await msg.reply_text("فقط فایل معتبر با پسوند .session را به‌صورت Document ارسال کن.")
            return
        os.makedirs(DATA_DIR, exist_ok=True)
        tg_file = await context.bot.get_file(msg.document.file_id)
        temp_path = SESSION_PATH + ".upload"
        await tg_file.download_to_drive(custom_path=temp_path)
        try:
            if os.path.getsize(temp_path) < 1024:
                raise RuntimeError("فایل سشن بیش از حد کوچک یا نامعتبر است.")
            if os.path.exists(SESSION_PATH):
                os.replace(SESSION_PATH, SESSION_PATH + ".bak")
            os.replace(temp_path, SESSION_PATH)
            context.user_data.pop("panel_pending", None)
            await msg.reply_text(" فایل سشن دریافت شد. اکنون پاک‌سازی را از پنل اجرا کن؛ مالکیت و اعتبار سشن هنگام اتصال بررسی می‌شود.", reply_markup=main_panel_keyboard())
        except Exception:
            if os.path.exists(temp_path): os.remove(temp_path)
            raise
        return
    if pending == "upload_collect":
        return
    if not pending or not pending.startswith("direct_media_file_"):
        return
    context.user_data["_skip_uploader_once"] = True
    media_type = pending.removeprefix("direct_media_file_")
    target_id = context.user_data.get("direct_media_target")
    if not target_id:
        context.user_data.pop("panel_pending", None)
        await msg.reply_text("گروه مقصد ثبت نشده؛ از پنل دوباره شروع کن.")
        return
    try:
        if media_type == "photo" and msg.photo:
            await context.bot.send_photo(target_id, msg.photo[-1].file_id)
        elif media_type == "video" and msg.video:
            await context.bot.send_video(target_id, msg.video.file_id)
        elif media_type == "animation" and msg.animation:
            await context.bot.send_animation(target_id, msg.animation.file_id)
        elif media_type == "sticker" and msg.sticker:
            await context.bot.send_sticker(target_id, msg.sticker.file_id)
        else:
            await msg.reply_text(f"لطفاً فقط {media_type} انتخاب‌شده را ارسال کن.")
            return
        context.user_data.pop("panel_pending", None)
        context.user_data.pop("direct_media_target", None)
        context.user_data.pop("direct_media_type", None)
        await msg.reply_text(" رسانه مستقیماً به گروه ارسال شد.", reply_markup=main_panel_keyboard())
    except Exception as exc:
        await msg.reply_text(f"ارسال انجام نشد: {type(exc).__name__}: {exc}")

async def uploader_private_media(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if context.user_data.pop("_skip_uploader_once", False):
        return
    if not await owner_only(update):
        return
    msg = update.effective_message
    if not msg or not msg.chat or msg.chat.type != "private":
        return
    media_type, file_id = None, None
    if msg.photo:
        media_type, file_id = "photo", msg.photo[-1].file_id
    elif msg.video:
        media_type, file_id = "video", msg.video.file_id
    elif msg.animation:
        media_type, file_id = "animation", msg.animation.file_id
    elif msg.sticker:
        media_type, file_id = "sticker", msg.sticker.file_id
    elif msg.document:
        media_type, file_id = "document", msg.document.file_id
    if not file_id:
        return
    await uploader_init_db()
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute("INSERT INTO uploader_media(media_type,file_id,caption) VALUES(?,?, '')",
                         (media_type, file_id))
        await db.commit()
        cur = await db.execute("SELECT COUNT(*) FROM uploader_media")
        count = int((await cur.fetchone())[0])
    context.user_data["upload_added_count"] = context.user_data.get("upload_added_count", 0) + 1
    await msg.reply_text(f"ثبت شد ({count}).")


async def uploader_done(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await owner_only(update) or context.user_data.get("panel_pending") != "upload_collect":
        return
    count = context.user_data.pop("upload_added_count", 0)
    context.user_data.pop("panel_pending", None)
    await update.effective_message.reply_text(f"ثبت شد: {count} محتوا.")

async def uploader_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not query or not query.from_user or query.from_user.id != OWNER_ID:
        if query: await query.answer("دسترسی ندارید.", show_alert=True)
        return
    await uploader_init_db()
    if query.data == "up_on":
        target, start_time, _, _ = await uploader_config()
        if not target or not start_time:
            await query.answer("اول گروه مقصد و ساعت را تنظیم کن.", show_alert=True); return
        async with aiosqlite.connect(DB_PATH) as db:
            enabled_since = datetime.now(TEHRAN).isoformat(timespec="seconds")
            await db.execute("UPDATE uploader_config SET enabled=1,enabled_since=? WHERE id=1", (enabled_since,))
            await db.commit()
        await query.answer("زمان‌بندی روشن شد.")
    elif query.data == "up_off":
        async with aiosqlite.connect(DB_PATH) as db:
            await db.execute("UPDATE uploader_config SET enabled=0,enabled_since=NULL WHERE id=1")
            await db.commit()
        await query.answer("آپلودر خاموش شد.")
    else:
        await query.answer()
    await query.edit_message_text(await uploader_status_text(), reply_markup=uploader_keyboard())

async def uploader_loop(app):
    await uploader_init_db()
    while True:
        try:
            target, start_time, enabled, enabled_since = await uploader_config()
            if not enabled or not target or not start_time:
                await asyncio.sleep(5); continue
            now = datetime.now(TEHRAN)
            hh, mm = map(int, start_time.split(":"))
            scheduled = now.replace(hour=hh, minute=mm, second=0, microsecond=0)
            enabled_date = None
            if enabled_since:
                try:
                    enabled_date = datetime.fromisoformat(enabled_since).astimezone(TEHRAN).date()
                except (TypeError, ValueError):
                    enabled_date = now.date()
            if now < scheduled and enabled_date in (None, now.date()):
                await asyncio.sleep(min((scheduled-now).total_seconds(), 30)); continue
            day = now.date().isoformat()
            async with aiosqlite.connect(DB_PATH) as db:
                cur = await db.execute("""
                    SELECT m.id,m.media_type,m.file_id
                    FROM uploader_media AS m
                    LEFT JOIN uploader_daily_items AS d ON d.day=? AND d.media_id=m.id
                    WHERE d.media_id IS NULL ORDER BY m.id
                """, (day,))
                media = await cur.fetchall()
            if not media:
                await asyncio.sleep(5); continue
            for item_id, media_type, file_id in media:
                target, start_time, enabled, enabled_since = await uploader_config()
                if not enabled: break
                try:
                    if media_type == "photo":
                        await app.bot.send_photo(target, file_id)
                    elif media_type == "video":
                        await app.bot.send_video(target, file_id)
                    elif media_type == "animation":
                        await app.bot.send_animation(target, file_id)
                    elif media_type == "sticker":
                        await app.bot.send_sticker(target, file_id)
                    else:
                        await app.bot.send_document(target, file_id)
                    async with aiosqlite.connect(DB_PATH) as db:
                        await db.execute(
                            "INSERT OR IGNORE INTO uploader_daily_items(day,media_id) VALUES(?,?)",
                            (day, item_id),
                        )
                        await db.execute("""INSERT INTO uploader_daily(day,sent) VALUES(?,1)
                            ON CONFLICT(day) DO UPDATE SET sent=sent+1""", (day,))
                        await db.commit()
                except Exception as exc:
                    log.warning("Uploader send paused: %s", type(exc).__name__)
                    await asyncio.sleep(60)
                    break
                await asyncio.sleep(UPLOAD_INTERVAL_SECONDS)
        except asyncio.CancelledError:
            raise
        except Exception:
            log.exception("Uploader loop error")
            await asyncio.sleep(10)

async def uploader_startup(app):
    await uploader_init_db()
    app.create_task(uploader_loop(app), name="scheduled-media-uploader")


GUARD_RIGHTS = (
    ("can_change_info", "تغییر اطلاعات گروه"),
    ("can_delete_messages", "حذف پیام‌ها"),
    ("can_invite_users", "دعوت اعضا"),
    ("can_restrict_members", "مسدودسازی و محدودکردن اعضا"),
    ("can_pin_messages", "سنجاق‌کردن پیام‌ها"),
    ("can_promote_members", "ارتقای ادمین‌ها"),
    ("can_manage_chat", "مدیریت گروه"),
    ("can_manage_video_chats", "مدیریت گفت‌وگوی صوتی"),
    ("can_manage_topics", "مدیریت موضوع‌ها"),
)


async def available_guard_rights(context, group_id):
    bot_member = await context.bot.get_chat_member(group_id, context.bot.id)
    if str(bot_member.status).lower() != "administrator" or not getattr(bot_member, "can_promote_members", False):
        raise RuntimeError("ربات باید در گروه ادمین و دارای دسترسی ارتقای اعضا باشد.")
    return {right for right, _ in GUARD_RIGHTS if getattr(bot_member, right, False)}


def guard_rights_keyboard(selected, available):
    rows = [
        [InlineKeyboardButton(
            f"{'✅' if right in selected else '▫️'} {label}",
            callback_data=f"guard:toggle:{right}",
        )]
        for right, label in GUARD_RIGHTS if right in available
    ]
    rows.append([InlineKeyboardButton("تأیید و ارتقا", callback_data="guard:confirm")])
    rows.append([InlineKeyboardButton("لغو", callback_data="guard:cancel")])
    return InlineKeyboardMarkup(rows)


async def promote_guarded_admin(context, group_id, admin_id, title="", permissions=None):
    await ensure_group(group_id)
    available = await available_guard_rights(context, group_id)
    target_member = await context.bot.get_chat_member(group_id, admin_id)
    if str(target_member.status).lower() in ("left", "kicked"):
        raise RuntimeError("کاربر باید ابتدا عضو گروه باشد.")
    if str(target_member.status).lower() == "creator":
        raise RuntimeError("مالک گروه را نمی‌توان با ربات ارتقا داد.")
    if title and (await context.bot.get_chat(group_id)).type != "supergroup":
        raise ValueError("عنوان دلخواه ادمین فقط در سوپرگروه قابل ثبت است.")
    selected = available if permissions is None else set(permissions)
    if not selected:
        raise ValueError("حداقل یک دسترسی برای ادمین انتخاب کن.")
    if not selected.issubset(available):
        raise ValueError("ربات اجازهٔ واگذاری یکی از دسترسی‌های انتخاب‌شده را ندارد.")
    promoted = await context.bot.promote_chat_member(
        group_id, admin_id,
        **{right: right in selected for right, _ in GUARD_RIGHTS},
        can_post_messages=False, can_edit_messages=False,
    )
    if not promoted:
        raise RuntimeError("تلگرام ارتقای ادمین را تأیید نکرد.")
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute("INSERT OR IGNORE INTO selected_admins VALUES(?,?)", (group_id, admin_id))
        await db.commit()
    if title:
        try:
            await context.bot.set_chat_administrator_custom_title(group_id, admin_id, title)
        except Exception as exc:
            raise RuntimeError(
                f"ادمین ارتقا یافت و تحت حفاظت ثبت شد، اما ثبت عنوان انجام نشد: {type(exc).__name__}: {exc}"
            ) from exc


async def owner_admin_commands(update, context, message):
    if not await owner_only(update):
        return
    text = (message.text or "").strip().split()
    command = text[0].lower() if text else ""
    chat = update.effective_chat
    if command == "!guardadmin" and chat and chat.type in ("group", "supergroup") and len(text) == 2:
        try:
            admin_id = int(text[1])
            await promote_guarded_admin(context, chat.id, admin_id)
            await message.reply_text(f"ادمین {admin_id} ارتقا یافت و تحت حفاظت ضدتبر قرار گرفت.")
        except ValueError:
            await message.reply_text("شناسهٔ عددی کاربر را وارد کن.")
    elif command == "!unguardadmin" and chat and chat.type in ("group", "supergroup") and len(text) == 2:
        try:
            admin_id = int(text[1])
            async with aiosqlite.connect(DB_PATH) as db:
                await db.execute("DELETE FROM selected_admins WHERE group_id=? AND admin_id=?", (chat.id, admin_id))
                await db.commit()
            await message.reply_text(f" ادمین {admin_id} از حفاظت خارج شد.")
        except ValueError:
            await message.reply_text("شناسهٔ عددی کاربر را وارد کن.")
    elif command == "!guardstatus" and chat and chat.type in ("group", "supergroup"):
        async with aiosqlite.connect(DB_PATH) as db:
            cur = await db.execute("SELECT admin_id FROM selected_admins WHERE group_id=? ORDER BY admin_id", (chat.id,))
            rows = await cur.fetchall()
        await message.reply_text("ادمین‌های تحت حفاظت:\n" + ("\n".join(str(r[0]) for r in rows) if rows else "هیچ‌کدام"))

def main_panel_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(" مدیریت ضدالصاق و قفل ادیت", callback_data="ui:moderation")],
        [InlineKeyboardButton(" حفاظت از ادمین‌ها", callback_data="ui:guard")],
        [InlineKeyboardButton(" آپلودر زمان‌بندی‌شده", callback_data="ui:uploader")],
        [InlineKeyboardButton(" پاک‌سازی گروه", callback_data="ui:cleanup")],
        [InlineKeyboardButton("ارسال عکس / ویدئو / استیکر", callback_data="ui:direct_media")],
        [InlineKeyboardButton(" ساخت سشن اصلی", callback_data="ui:session_login")],
        [InlineKeyboardButton(" افزودن سشن از هر حساب مستقل", callback_data="ui:session_add")],
        [InlineKeyboardButton(" وضعیت نشست‌ها", callback_data="ui:sessions_status")],
        [InlineKeyboardButton(" وضعیت قابلیت‌ها", callback_data="ui:status")],
    ])

def moderation_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(" فعال‌سازی ضدالصاق", callback_data="ui:dup_on"), InlineKeyboardButton(" خاموش‌کردن ضدالصاق", callback_data="ui:dup_off")],
        [InlineKeyboardButton(" فعال‌سازی قفل ادیت", callback_data="ui:edit_on"), InlineKeyboardButton(" خاموش‌کردن قفل ادیت", callback_data="ui:edit_off")],
        [InlineKeyboardButton(" بازگشت", callback_data="ui:home")],
    ])

def guard_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(" افزودن ادمین تحت حفاظت", callback_data="ui:guard_add")],
        [InlineKeyboardButton(" حذف ادمین از حفاظت", callback_data="ui:guard_remove")],
        [InlineKeyboardButton(" فهرست ادمین‌های تحت حفاظت", callback_data="ui:guard_list")],
        [InlineKeyboardButton(" روشن‌کردن ضدتبر", callback_data="ui:guard_on"), InlineKeyboardButton("خاموش‌کردن ضدتبر", callback_data="ui:guard_off")],
        [InlineKeyboardButton(" بازگشت", callback_data="ui:home")],
    ])

def uploader_panel_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(" تنظیم گروه و افزودن محتوا", callback_data="ui:upload_target")],
        [InlineKeyboardButton(" تنظیم ساعت ارسال", callback_data="ui:upload_time")],
        [InlineKeyboardButton(" روشن‌کردن زمان‌بندی", callback_data="ui:upload_on"), InlineKeyboardButton(" خاموش‌کردن", callback_data="ui:upload_off")],
        [InlineKeyboardButton(" وضعیت آپلودر", callback_data="ui:upload_status")],
        [InlineKeyboardButton(" پاک‌کردن صف رسانه‌ها", callback_data="ui:upload_clear")],
        [InlineKeyboardButton(" بازگشت", callback_data="ui:home")],
    ])

async def command_panel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await owner_only(update):
        return
    msg = update.effective_message
    if msg:
        await msg.reply_text("پنل مدیریت ربات\nتمام عملیات از طریق دکمه‌ها انجام می‌شود. برای قابلیت‌های گروهی، شناسه عددی گروه را وارد کن.", reply_markup=main_panel_keyboard())

async def panel_ask(query, context, action, prompt):
    context.user_data["panel_pending"] = action
    await query.answer()
    await query.message.reply_text(prompt)

async def panel_toggle_group(context, group_id, column, enabled):
    await ensure_group(group_id)
    if enabled and column == "duplicate_enabled":
        bot_member = await context.bot.get_chat_member(group_id, context.bot.id)
        if str(bot_member.status).lower() != "administrator" or not getattr(bot_member, "can_pin_messages", False):
            raise RuntimeError("مین‌بات باید در گروه ادمین و دارای دسترسی پین‌کردن پیام باشد.")
    if enabled and column == "edit_lock_enabled":
        client = await connect_owner_session()
        entity = await client.get_entity(group_id)
        me = await client.get_me()
        permissions = await client.get_permissions(entity, me)
        if not getattr(permissions, "is_admin", False) or not getattr(permissions, "delete_messages", False):
            raise RuntimeError("اکانت سشن مالک باید در گروه ادمین و دارای دسترسی حذف پیام باشد.")
    async with aiosqlite.connect(DB_PATH) as db:
        await db.execute(f"UPDATE group_settings SET {column}=? WHERE group_id=?", (int(enabled), group_id))
        await db.commit()
    if column == "edit_lock_enabled":
        if enabled:
            await start_edit_watcher(group_id)
        else:
            task = watcher_tasks.pop(group_id, None)
            if task:
                task.cancel()

async def panel_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not query:
        return
    if query.from_user.id != OWNER_ID:
        await query.answer("دسترسی ندارید.", show_alert=True)
        return
    data = query.data or ""
    if data.startswith("guard:"):
        if context.user_data.get("panel_pending") != "guard_rights":
            await query.answer("این مرحله منقضی شده؛ دوباره از پنل شروع کن.", show_alert=True)
            return
        selected = context.user_data.get("guard_selected_rights", set())
        available = context.user_data.get("guard_available_rights", set())
        if data.startswith("guard:toggle:"):
            right = data.removeprefix("guard:toggle:")
            if right not in available:
                await query.answer("این دسترسی برای ربات مجاز نیست.", show_alert=True)
                return
            if right in selected:
                selected.remove(right)
            else:
                selected.add(right)
            context.user_data["guard_selected_rights"] = selected
            await query.answer()
            await query.edit_message_reply_markup(
                reply_markup=guard_rights_keyboard(selected, available)
            )
            return
        if data == "guard:cancel":
            for key in ("panel_pending", "guard_group_id", "guard_admin_id", "guard_title",
                        "guard_available_rights", "guard_selected_rights"):
                context.user_data.pop(key, None)
            await query.answer("عملیات لغو شد.")
            await query.message.reply_text("افزودن ادمین لغو شد.", reply_markup=guard_keyboard())
            return
        if data == "guard:confirm":
            if not selected:
                await query.answer("حداقل یک دسترسی انتخاب کن.", show_alert=True)
                return
            group_id = context.user_data["guard_group_id"]
            admin_id = context.user_data["guard_admin_id"]
            title = context.user_data["guard_title"]
            try:
                await promote_guarded_admin(context, group_id, admin_id, title, selected)
            except Exception as exc:
                log.exception("Guarded admin promotion failed")
                await query.answer("ارتقا انجام نشد؛ جزئیات در پیام ربات آمده است.", show_alert=True)
                await query.message.reply_text(
                    f"ارتقا انجام نشد: {type(exc).__name__}: {exc}"
                )
                return
            for key in ("panel_pending", "guard_group_id", "guard_admin_id", "guard_title",
                        "guard_available_rights", "guard_selected_rights"):
                context.user_data.pop(key, None)
            await query.answer("ادمین ارتقا یافت.")
            await query.message.reply_text(
                f"ادمین {admin_id} ارتقا یافت و تحت حفاظت ضدتبر قرار گرفت.",
                reply_markup=guard_keyboard(),
            )
            return
        await query.answer()
        return
    if data == "ui:home":
        await query.answer()
        await query.edit_message_text("پنل مدیریت ربات", reply_markup=main_panel_keyboard())
        return
    if data == "ui:moderation":
        await query.answer()
        await query.edit_message_text("مدیریت ضدالصاق و قفل ادیت", reply_markup=moderation_keyboard())
        return
    if data == "ui:guard":
        await query.answer()
        await query.edit_message_text("مدیریت حفاظت از ادمین‌ها", reply_markup=guard_keyboard())
        return
    if data == "ui:uploader":
        await query.answer()
        await uploader_init_db()
        await query.edit_message_text("مدیریت آپلودر زمان‌بندی‌شده", reply_markup=uploader_panel_keyboard())
        return
    if data == "ui:direct_media":
        await query.answer()
        await query.message.reply_text(
            "نوع رسانه‌ای را برای ارسال مستقیم به گروه انتخاب کن:",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton(" عکس", callback_data="ui:direct_photo"), InlineKeyboardButton(" ویدئو", callback_data="ui:direct_video")],
                [InlineKeyboardButton(" استیکر", callback_data="ui:direct_sticker"), InlineKeyboardButton(" GIF", callback_data="ui:direct_animation")],
                [InlineKeyboardButton(" بازگشت", callback_data="ui:home")]
            ])
        )
        return
    if data in ("ui:direct_photo", "ui:direct_video", "ui:direct_sticker", "ui:direct_animation"):
        media_type = data.split("_")[-1]
        context.user_data["direct_media_type"] = media_type
        await query.answer()
        await query.message.reply_text(f"شناسه عددی گروه مقصد را برای ارسال {media_type} بفرست. نمونه: -1001234567890")
        context.user_data["panel_pending"] = "direct_media_group"
        return
    if data in ("ui:session_login", "ui:session_add"):
        if TelegramClient is None:
            await query.answer("Telethon نصب نیست.", show_alert=True)
            return
        await query.answer()
        context.user_data["panel_pending"] = "session_phone" if data == "ui:session_login" else "session_phone_extra"
        label = "سشن اصلی مالک" if data == "ui:session_login" else "سشن مستقل حساب دیگر"
        await query.message.reply_text(
            f"ساخت {label}: شماره تلفن حساب تلگرام را با کد کشور ارسال کن؛ نمونه: +989121234567\n"
            "برای سشن اضافی می‌توانی شماره‌ای غیر از شماره مالک وارد کنی. کد ورود و رمز دومرحله‌ای را فقط در همین گفت‌وگوی خصوصی وارد کن؛ هرگز این اطلاعات را در گروه نفرست.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("لغو", callback_data="ui:session_cancel")]])
        )
        return
    if data == "ui:sessions_status":
        await query.answer()
        files = []
        if os.path.exists(SESSION_PATH):
            files.append("سشن اصلی: موجود")
        else:
            files.append("سشن اصلی: ساخته نشده")
        if os.path.isdir(DATA_DIR):
            extras = sorted(name for name in os.listdir(DATA_DIR) if name.endswith(".session") and name.startswith(("owner_extra_", "account_extra_")))
        else:
            extras = []
        files.append(f"سشن‌های مستقل ثبت‌شده: {len(extras)}")
        files.extend(f"• {name}" for name in extras)
        for name in extras:
            path = os.path.join(DATA_DIR, name[:-len(".session")])
            client = extra_session_clients.get(path)
            try:
                if client and client.is_connected() and await client.is_user_authorized():
                    me = await client.get_me()
                    files.append(f"  حساب فعال: {getattr(me, 'first_name', '')} | شناسه: {me.id}")
                else:
                    files.append("  وضعیت: برای اتصال مجدد در شروع بعدی بررسی می‌شود")
            except Exception:
                files.append("  وضعیت: خطای بررسی اتصال")
        files.append("هر سشن اضافی یک حساب مستقل است. محدودیت هر حساب جداگانه است؛ در صورت FloodWait، همان حساب باید متوقف بماند و زمان انتظارش رعایت شود.")
        await query.message.reply_text("\n".join(files), reply_markup=main_panel_keyboard())
        return
    if data == "ui:session_cancel":
        flow = session_login_flow.pop(OWNER_ID, None)
        if flow:
            try:
                await flow["client"].disconnect()
            except Exception:
                pass
        context.user_data.pop("panel_pending", None)
        await query.answer("فرآیند ورود لغو شد.")
        await query.message.reply_text("ساخت سشن لغو شد.", reply_markup=main_panel_keyboard())
        return
    prompts = {
        "ui:dup_on": ("dup_on", "شناسه عددی گروه را برای فعال‌سازی ضدالصاق ارسال کن. نمونه: -1001234567890"),
        "ui:dup_off": ("dup_off", "شناسه عددی گروه را برای غیرفعال‌سازی ضدالصاق ارسال کن."),
        "ui:edit_on": ("edit_on", "شناسه عددی گروه را برای فعال‌سازی قفل ادیت ارسال کن."),
        "ui:edit_off": ("edit_off", "شناسه عددی گروه را برای غیرفعال‌سازی قفل ادیت ارسال کن."),
        "ui:guard_add": ("guard_add", "ابتدا شناسه عددی گروه را ارسال کن."),
        "ui:guard_remove": ("guard_remove", "ابتدا شناسه عددی گروه را ارسال کن."),
        "ui:guard_list": ("guard_list", "شناسه عددی گروه را ارسال کن تا فهرست ادمین‌های تحت حفاظت نمایش داده شود."),
        "ui:guard_on": ("guard_on", "شناسه عددی گروه را برای روشن‌کردن ضدتبر ارسال کن."),
        "ui:guard_off": ("guard_off", "شناسه عددی گروه را برای خاموش‌کردن ضدتبر ارسال کن."),
        "ui:upload_target": ("upload_target", "شناسه عددی گروه مقصد را ارسال کن."),
        "ui:upload_time": ("upload_time", "ساعت ارسال را به شکل HH:MM و به وقت ایران ارسال کن. نمونه: 21:30"),
        "ui:cleanup": ("cleanup", "شناسه عددی گروه را برای بررسی و پاک‌سازی ارسال کن. نمونه: -1001234567890"),
    }
    if data in prompts:
        action, prompt = prompts[data]
        await panel_ask(query, context, action, prompt)
        return
    if data == "ui:status":
        await query.answer()
        async with aiosqlite.connect(DB_PATH) as db:
            cur = await db.execute("SELECT group_id,duplicate_enabled,edit_lock_enabled,auto_demote_enabled FROM group_settings ORDER BY group_id")
            rows = await cur.fetchall()
        body = "\n".join(f"{r[0]} | ضدالصاق: {'روشن' if r[1] else 'خاموش'} | قفل ادیت: {'روشن' if r[2] else 'خاموش'} | ضدتبر: {'روشن' if r[3] else 'خاموش'}" for r in rows)
        await query.message.reply_text("وضعیت گروه‌ها:\n" + (body or "هنوز گروهی ثبت نشده است."), reply_markup=main_panel_keyboard())
        return
    if data.startswith("ui:upload_"):
        await uploader_init_db()
        if data == "ui:upload_status":
            await query.answer()
            await query.message.reply_text(await uploader_status_text(), reply_markup=uploader_panel_keyboard())
        elif data == "ui:upload_clear":
            async with aiosqlite.connect(DB_PATH) as db:
                await db.execute("DELETE FROM uploader_media")
                await db.commit()
            await query.answer("صف رسانه‌ها پاک شد.")
        elif data in ("ui:upload_on", "ui:upload_off"):
            target, start_time, _, _ = await uploader_config()
            if data == "ui:upload_on" and (not target or not start_time):
                await query.answer("ابتدا گروه مقصد و ساعت ارسال را تنظیم کن.", show_alert=True)
                return
            if data == "ui:upload_on":
                try:
                    bot_member = await context.bot.get_chat_member(int(target), context.bot.id)
                    if str(bot_member.status).lower() in ("left", "kicked") or (str(bot_member.status).lower() == "restricted" and not getattr(bot_member, "can_send_messages", False)):
                        raise RuntimeError("ربات اجازه ارسال در گروه مقصد را ندارد.")
                except Exception as exc:
                    await query.answer(f"آپلودر فعال نشد: {exc}", show_alert=True)
                    return
            enabled = data == "ui:upload_on"
            enabled_since = datetime.now(TEHRAN).isoformat(timespec="seconds") if enabled else None
            async with aiosqlite.connect(DB_PATH) as db:
                await db.execute("UPDATE uploader_config SET enabled=?,enabled_since=? WHERE id=1",
                                 (int(enabled), enabled_since))
                await db.commit()
            await query.answer("آپلودر روشن شد." if enabled else "آپلودر خاموش شد.")
        return
    await query.answer()

async def panel_private_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not msg or not update.effective_user or update.effective_user.id != OWNER_ID:
        return
    action = context.user_data.get("panel_pending")
    if not action or not msg.text:
        return
    value = msg.text.strip()
    # Interactive Telethon login: phone -> Telegram code -> optional 2FA password.
    if action in ("session_phone", "session_phone_extra", "session_code", "session_password"):
        try:
            if action in ("session_phone", "session_phone_extra"):
                if not re.fullmatch(r"\+[1-9][0-9]{7,14}", value):
                    raise ValueError("شماره را با + و کد کشور وارد کن؛ نمونه +989121234567")
                if TelegramClient is None:
                    raise RuntimeError("کتابخانه Telethon نصب نیست.")
                os.makedirs(DATA_DIR, exist_ok=True)
                is_extra = action == "session_phone_extra"
                session_path = (os.path.join(DATA_DIR, f"account_extra_{secrets.token_hex(6)}") if is_extra else SESSION_PATH)
                client = TelegramClient(session_path, int(API_ID), API_HASH)
                await client.connect()
                sent = await client.send_code_request(value)
                session_login_flow[OWNER_ID] = {"client": client, "phone": value, "phone_code_hash": sent.phone_code_hash,
                                                "session_path": session_path, "is_extra": is_extra}
                context.user_data["panel_pending"] = "session_code"
                await msg.reply_text("کد ورود تلگرام ارسال شد. کد را همین‌جا وارد کن. برای امنیت، پیام حاوی شماره حذف می‌شود.")
                try: await msg.delete()
                except Exception: pass
                return
            flow = session_login_flow.get(OWNER_ID)
            if not flow:
                context.user_data["panel_pending"] = "session_phone"
                raise RuntimeError("فرآیند ورود منقضی شده؛ شماره را دوباره وارد کن.")
            client = flow["client"]
            if action == "session_code":
                try:
                    await client.sign_in(phone=flow["phone"], code=value, phone_code_hash=flow["phone_code_hash"])
                except tl_errors.SessionPasswordNeededError:
                    context.user_data["panel_pending"] = "session_password"
                    await msg.reply_text("رمز تأیید دومرحله‌ای حساب تلگرام را وارد کن. پیام رمز پس از دریافت حذف می‌شود.")
                    try: await msg.delete()
                    except Exception: pass
                    return
            else:
                await client.sign_in(password=value)
            me = await client.get_me()
            if not me:
                raise RuntimeError("هویت حساب تلگرام از سرور دریافت نشد.")
            if not flow.get("is_extra") and int(me.id) != OWNER_ID:
                await client.disconnect()
                session_login_flow.pop(OWNER_ID, None)
                context.user_data.pop("panel_pending", None)
                failed_path = flow.get("session_path", SESSION_PATH)
                for suffix in ("", ".session-journal"):
                    candidate = failed_path + suffix
                    if os.path.exists(candidate):
                        os.remove(candidate)
                raise RuntimeError("سشن اصلی باید متعلق به OWNER_ID باشد. برای شماره مستقل از افزودن سشن استفاده کن.")
            global owner_client
            if flow.get("is_extra"):
                extra_session_clients[flow["session_path"]] = client
                success_text = f" حساب مستقل با موفقیت ثبت شد. نام: {getattr(me, 'first_name', '')} | شناسه: {me.id} | محدودیت‌ها و وضعیت اتصال این حساب مستقل ثبت می‌شود."
            else:
                owner_client = client
                success_text = " سشن اصلی حساب مالک ساخته شد. اکنون می‌توانی قابلیت‌های ربات را اجرا کنی."
            session_login_flow.pop(OWNER_ID, None)
            context.user_data.pop("panel_pending", None)
            await msg.reply_text(success_text, reply_markup=main_panel_keyboard())
            try: await msg.delete()
            except Exception: pass
            return
        except Exception as exc:
            await msg.reply_text(f" ورود کامل نشد: {type(exc).__name__}: {exc}")
            return
    try:
        if action.startswith("guard_add_admin:"):
            group_id = int(action.split(":", 1)[1])
            if not value.isdigit() or int(value) <= 0:
                raise ValueError("شناسه ادمین باید یک عدد مثبت باشد.")
            admin_id = int(value)
            available = await available_guard_rights(context, group_id)
            target_member = await context.bot.get_chat_member(group_id, admin_id)
            if str(target_member.status).lower() in ("left", "kicked"):
                raise ValueError("کاربر باید ابتدا عضو گروه باشد.")
            context.user_data.update({
                "guard_group_id": group_id,
                "guard_admin_id": admin_id,
                "guard_available_rights": available,
            })
            context.user_data["panel_pending"] = "guard_add_title"
            await msg.reply_text("عنوان دلخواه ادمین را بفرست (حداکثر ۱۶ نویسه)؛ برای بدون عنوان «-» بفرست.")
            return
        elif action == "guard_add_title":
            title = "" if value == "-" else value
            if len(title) > 16 or any(ord(char) < 32 for char in title):
                raise ValueError("عنوان باید حداکثر ۱۶ نویسه و بدون نویسهٔ کنترلی باشد.")
            available = context.user_data.get("guard_available_rights", set())
            if not available:
                raise RuntimeError("ربات دسترسی قابل واگذاری ندارد.")
            context.user_data["guard_title"] = title
            context.user_data["guard_selected_rights"] = set()
            context.user_data["panel_pending"] = "guard_rights"
            await msg.reply_text(
                "دسترسی‌های موردنیاز را انتخاب کن. فقط دسترسی‌هایی که خود ربات دارد نمایش داده می‌شوند:",
                reply_markup=guard_rights_keyboard(set(), available),
            )
            return
        if action in ("dup_on", "dup_off", "edit_on", "edit_off", "guard_list", "guard_on", "guard_off", "cleanup"):
            if not re.fullmatch(r"-[1-9][0-9]{0,15}", value):
                raise ValueError("شناسه گروه باید به شکل عدد منفی و معتبر باشد.")
            group_id = int(value)
            if action == "guard_list":
                async with aiosqlite.connect(DB_PATH) as db:
                    cur = await db.execute("SELECT admin_id FROM selected_admins WHERE group_id=? ORDER BY admin_id", (group_id,))
                    rows = await cur.fetchall()
                await msg.reply_text("ادمین‌های تحت حفاظت:\n" + ("\n".join(str(r[0]) for r in rows) if rows else "هیچ‌کدام"), reply_markup=guard_keyboard())
            elif action in ("guard_on", "guard_off"):
                await ensure_group(group_id)
                enabled = action == "guard_on"
                async with aiosqlite.connect(DB_PATH) as db:
                    await db.execute("UPDATE group_settings SET auto_demote_enabled=? WHERE group_id=?", (int(enabled), group_id))
                    await db.commit()
                await msg.reply_text(f" ضدتبر برای گروه {group_id} {'روشن' if enabled else 'خاموش'} شد.", reply_markup=guard_keyboard())
            elif action == "cleanup":
                await cleanup_command(update, context, group_id)
            else:
                column = "duplicate_enabled" if action.startswith("dup_") else "edit_lock_enabled"
                enabled = action.endswith("on")
                await panel_toggle_group(context, group_id, column, enabled)
                await msg.reply_text(f" {'فعال' if enabled else 'غیرفعال'} شد.\nگروه: {group_id}")
        elif action in ("guard_add", "guard_remove"):
            parts = value.split()
            if len(parts) == 1:
                if not re.fullmatch(r"-[1-9][0-9]{0,15}", parts[0]):
                    raise ValueError("شناسه گروه باید عددی و منفی باشد.")
                group_id = int(parts[0])
                context.user_data["panel_pending"] = f"{action}_admin:{group_id}"
                await msg.reply_text("اکنون شناسه عددی ادمین را ارسال کن.")
                return
            if len(parts) != 2 or not re.fullmatch(r"-[1-9][0-9]{0,15}", parts[0]) or not parts[1].isdigit():
                raise ValueError("شناسه گروه و شناسه ادمین را جداگانه و به صورت عددی وارد کن.")
            group_id, admin_id = int(parts[0]), int(parts[1])
            if action == "guard_add":
                await promote_guarded_admin(context, group_id, admin_id)
            else:
                async with aiosqlite.connect(DB_PATH) as db:
                    await db.execute("DELETE FROM selected_admins WHERE group_id=? AND admin_id=?", (group_id, admin_id))
                    await db.commit()
            await msg.reply_text(f"ادمین {admin_id} برای گروه {group_id} {'ارتقا یافت و تحت حفاظت ثبت شد' if action == 'guard_add' else 'از حفاظت خارج شد'}.", reply_markup=guard_keyboard())
        elif action.startswith(("guard_add_admin:", "guard_remove_admin:")):
            mode, raw_group_id = action.split(":", 1)
            group_id = int(raw_group_id)
            if not value.isdigit() or int(value) <= 0:
                raise ValueError("شناسه ادمین باید یک عدد مثبت باشد.")
            admin_id = int(value)
            if mode == "guard_add_admin":
                await promote_guarded_admin(context, group_id, admin_id)
            else:
                async with aiosqlite.connect(DB_PATH) as db:
                    await db.execute("DELETE FROM selected_admins WHERE group_id=? AND admin_id=?", (group_id, admin_id))
                    await db.commit()
            await msg.reply_text(f"ادمین {admin_id} برای گروه {group_id} {'ارتقا یافت و تحت حفاظت ثبت شد' if mode == 'guard_add_admin' else 'از حفاظت خارج شد'}.", reply_markup=guard_keyboard())
        elif action == "direct_media_group":
            if not re.fullmatch(r"-[1-9][0-9]{0,15}", value):
                raise ValueError("شناسه گروه باید عددی و منفی باشد.")
            target_id = int(value)
            target_chat = await context.bot.get_chat(target_id)
            if target_chat.type not in ("group", "supergroup"):
                raise ValueError("شناسه واردشده متعلق به گروه نیست.")
            member = await context.bot.get_chat_member(target_id, context.bot.id)
            if str(member.status).lower() in ("left", "kicked"):
                raise ValueError("ربات عضو گروه مقصد نیست.")
            context.user_data["direct_media_target"] = target_id
            media_type = context.user_data.get("direct_media_type", "photo")
            context.user_data["panel_pending"] = f"direct_media_file_{media_type}"
            await msg.reply_text(f"اکنون { {'photo':'عکس','video':'ویدئو','sticker':'استیکر','animation':'GIF'}.get(media_type, media_type) } را ارسال کن.")
        elif action == "upload_target":
            if not re.fullmatch(r"-[1-9][0-9]{0,15}", value):
                raise ValueError("شناسه گروه باید عددی و منفی باشد.")
            target_id = int(value)
            target_chat = await context.bot.get_chat(target_id)
            if target_chat.type not in ("group", "supergroup"):
                raise ValueError("شناسه واردشده متعلق به گروه نیست.")
            bot_member = await context.bot.get_chat_member(target_id, context.bot.id)
            if str(bot_member.status).lower() in ("left", "kicked"):
                raise ValueError("ربات در گروه مقصد عضو نیست؛ ابتدا ربات را به گروه اضافه کن.")
            if str(bot_member.status).lower() == "restricted" and not getattr(bot_member, "can_send_messages", False):
                raise ValueError("ربات در گروه مقصد اجازه ارسال پیام ندارد.")
            async with aiosqlite.connect(DB_PATH) as db:
                await db.execute("UPDATE uploader_config SET target_id=? WHERE id=1", (int(value),))
                await db.commit()
            context.user_data["panel_pending"] = "upload_collect"
            context.user_data["upload_added_count"] = 0
            await msg.reply_text("محتوا را بفرست؛ پایان: /done")
        elif action == "upload_time":
            if not re.fullmatch(r"(?:[01]\d|2[0-3]):[0-5]\d", value):
                raise ValueError("ساعت باید به شکل HH:MM باشد؛ نمونه 21:30")
            async with aiosqlite.connect(DB_PATH) as db:
                await db.execute("UPDATE uploader_config SET start_time=? WHERE id=1", (value,))
                await db.commit()
            await msg.reply_text(f" ساعت ارسال روی {value} به وقت ایران تنظیم شد.", reply_markup=uploader_panel_keyboard())
        context.user_data.pop("panel_pending", None)
    except Exception as exc:
        await msg.reply_text(f" عملیات انجام نشد: {type(exc).__name__}: {exc}\nمقدار معتبر را دوباره ارسال کن.")

async def message_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.effective_message
    chat = update.effective_chat
    if not message or not chat:
        return
    if chat.type in ("group", "supergroup"):
        settings = await group_settings(chat.id)
        if settings["duplicate"] and update.effective_user:
            await duplicate_guard(update, context, message, chat.id)

async def on_startup(app):
    await init_db()
    await uploader_startup(app)
    # Restore independently authenticated extra accounts. They remain separate
    # clients; this code does not switch accounts to bypass a FloodWait.
    if TelegramClient is not None and os.path.isdir(DATA_DIR):
        for filename in sorted(os.listdir(DATA_DIR)):
            if not filename.endswith(".session") or not filename.startswith(("owner_extra_", "account_extra_")):
                continue
            path = os.path.join(DATA_DIR, filename[:-len(".session")])
            try:
                client_extra = TelegramClient(path, int(API_ID), API_HASH)
                await client_extra.connect()
                if await client_extra.is_user_authorized():
                    extra_session_clients[path] = client_extra
                    me_extra = await client_extra.get_me()
                    log.info("Independent session restored: account_id=%s", me_extra.id if me_extra else "unknown")
                else:
                    await client_extra.disconnect()
            except Exception:
                log.exception("Could not restore independent session %s", filename)
    try:
        client = await connect_owner_session()
        async with aiosqlite.connect(DB_PATH) as db:
            cur = await db.execute("SELECT group_id FROM group_settings WHERE edit_lock_enabled=1")
            groups = [int(row[0]) for row in await cur.fetchall()]
        for group_id in groups:
            try:
                await start_edit_watcher(group_id)
            except Exception:
                log.exception("Could not start edit watcher for %s", group_id)
    except Exception as exc:
        log.warning("Owner session unavailable at startup: %s", exc)

def main():
    if not BOT_TOKEN:
        raise SystemExit("BOT_TOKEN environment variable is required.")
    app = Application.builder().token(BOT_TOKEN).post_init(on_startup).build()
    app.add_handler(CommandHandler(["start", "panel", "commands", "help"], command_panel))
    app.add_handler(CommandHandler("cleanup", cleanup_command))
    app.add_handler(CommandHandler("done", uploader_done))
    app.add_handler(CallbackQueryHandler(panel_callback, pattern=r"^(?:ui:|guard:)"))
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & filters.TEXT & ~filters.COMMAND, panel_private_text))
    app.add_handler(MessageHandler(filters.ALL & filters.ChatType.GROUPS, message_handler))
    app.add_handler(CallbackQueryHandler(cleanup_callback, pattern=r"^cl:"))
    app.add_handler(CallbackQueryHandler(uploader_callback, pattern=r"^up_(?:on|off|status)$"))
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & (filters.PHOTO | filters.VIDEO | filters.Sticker.ALL | filters.Document.ALL), handle_panel_media), group=0)
    app.add_handler(MessageHandler(filters.ChatType.PRIVATE & (filters.PHOTO | filters.VIDEO | filters.ANIMATION | filters.Sticker.ALL | filters.Document.ALL), uploader_private_media), group=1)
    app.add_handler(ChatMemberHandler(admin_ban_guard, ChatMemberHandler.CHAT_MEMBER))
    app.run_polling(allowed_updates=Update.ALL_TYPES)

if __name__ == "__main__":
    main()
