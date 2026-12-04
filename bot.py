import os, random, sqlite3, asyncio, time, re, json, base64, inspect, io, zipfile
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from typing import Optional
import aiohttp
import discord
from discord import app_commands
from discord.ext import commands
from showdown_competitive import ShowdownCompetitive

# Read token from the hosting environment first, then fall back to a local .env file.
def _read_env_file_value(key):
    for env_path in (os.path.join(os.path.dirname(os.path.abspath(__file__)), '.env'), os.path.join(os.getcwd(), '.env')):
        try:
            with open(env_path, 'r', encoding='utf-8') as env_file:
                for raw_line in env_file:
                    line = raw_line.strip()
                    if not line or line.startswith('#') or '=' not in line:
                        continue
                    name, value = line.split('=', 1)
                    if name.strip() == key:
                        value = value.strip()
                        if len(value) >= 2 and value[0] == value[-1] and value[0] in ('\"', "'"):
                            value = value[1:-1]
                        return value or None
        except OSError:
            continue
    return None

TOKEN = os.getenv('DISCORD_TOKEN') or os.getenv('TOKEN') or _read_env_file_value('DISCORD_TOKEN') or _read_env_file_value('TOKEN')
PREFIX = '!'
RADIANT_EMOJI = '<:radiant:1567479696525103114>'
# Use one explicit persistent database path on hosting. If the configured file is
# missing, stop instead of letting SQLite silently create a new empty database.
_DB_ENV_PATH = (os.getenv('POKEMON_DB_PATH') or '').strip()
_DB_DATA_DIR = (os.getenv('POKEMON_DATA_DIR') or '').strip()
# Hosting should point POKEMON_DB_PATH at its persistent-volume file. The
# POKEMON_DATA_DIR alternative is useful when the host supplies a mounted
# persistent directory rather than a filename. Local development keeps the
# historical beside-the-script default.
if _DB_ENV_PATH:
    DB = os.path.abspath(os.path.expanduser(_DB_ENV_PATH))
elif _DB_DATA_DIR:
    DB = os.path.abspath(os.path.join(os.path.expanduser(_DB_DATA_DIR), 'pokemon_game.db'))
else:
    DB = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pokemon_game.db'))
ALLOW_NEW_DATABASE = os.getenv('POKEMON_ALLOW_NEW_DATABASE', '').strip() == '1'


def _backup_database_before_migrations():
    """Create a consistent SQLite snapshot before startup schema changes."""
    if not os.path.isfile(DB):
        return
    backup_dir = os.path.join(os.path.dirname(DB), 'pokemon_game_backups')
    os.makedirs(backup_dir, exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')
    backup_path = os.path.join(backup_dir, f'pokemon_game-{stamp}.db')
    source = destination = None
    try:
        source = sqlite3.connect(DB, timeout=15.0)
        destination = sqlite3.connect(backup_path)
        source.backup(destination)
        destination.close(); destination = None
        source.close(); source = None
        # Keep the newest 10 snapshots to avoid filling a small hosting disk.
        snapshots = sorted(
            (os.path.join(backup_dir, name) for name in os.listdir(backup_dir)
             if name.startswith('pokemon_game-') and name.endswith('.db')),
            key=os.path.getmtime,
            reverse=True,
        )
        for stale in snapshots[10:]:
            try: os.remove(stale)
            except OSError: pass
        print(f'[DATABASE BACKUP] Created pre-migration snapshot: {backup_path}')
    except Exception as exc:
        for conn in (destination, source):
            if conn is not None:
                try: conn.close()
                except Exception: pass
        try:
            if os.path.exists(backup_path): os.remove(backup_path)
        except OSError: pass
        print(f'[DATABASE BACKUP WARNING] Snapshot failed; original database was not modified: {exc}')
# Developer/owner Discord user IDs. Supports hosting variables or a local .env,
# and accepts comma-, semicolon-, or whitespace-separated IDs.
def _read_owner_ids():
    raw = (
        os.getenv('DISCORD_OWNER_IDS')
        or os.getenv('OWNER_IDS')
        or _read_env_file_value('DISCORD_OWNER_IDS')
        or _read_env_file_value('OWNER_IDS')
        or ''
    )
    # Allow values such as: 123456789012345678, 234567890123456789
    # Quotes and brackets are tolerated to make common hosting formats work.
    raw = raw.strip().strip('[](){}')
    owner_ids = set()
    for owner_id in re.split(r'[,;\s]+', raw):
        owner_id = owner_id.strip().strip('\"\'')
        if owner_id.isdigit():
            try:
                owner_ids.add(int(owner_id))
            except ValueError:
                pass
    return owner_ids

OWNER_IDS = _read_owner_ids()
# Gameplay maintenance mode is persisted beside the bot file so it survives restarts.
MAINTENANCE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pokemon_game_maintenance.json')
def _load_gameplay_maintenance():
    try:
        with open(MAINTENANCE_FILE, 'r', encoding='utf-8') as maintenance_file:
            data = json.load(maintenance_file)
        return bool(data.get('enabled', False)) if isinstance(data, dict) else False
    except (OSError, ValueError, TypeError):
        return False

def _save_gameplay_maintenance(enabled, changed_by=None):
    temporary_path = MAINTENANCE_FILE + '.tmp'
    with open(temporary_path, 'w', encoding='utf-8') as maintenance_file:
        json.dump({'enabled': bool(enabled), 'changed_by': changed_by, 'updated_at': datetime.now(timezone.utc).isoformat()}, maintenance_file, indent=2)
    os.replace(temporary_path, MAINTENANCE_FILE)

GAMEPLAY_MAINTENANCE_ENABLED = _load_gameplay_maintenance()
API = 'https://pokeapi.co/api/v2'
API_CACHE, TYPE_CACHE, MOVE_CACHE = {}, {}, {}
SESSION: Optional[aiohttp.ClientSession] = None
POKEMON_LIST = []
ACTIVE_VIEWS = {}
BOT_BAN_CACHE = {}
BOT_BAN_CACHE_TTL = 15.0

# Stable product IDs used by !shop buy <id>. This is a curated battle-focused catalogue.
SHOP_ITEMS = {
  15: ('leftovers', 'Leftovers', 1800, 'Held item; restores 1/16 of max HP after surviving an opponent turn', 'lef15'),
  16: ('choice-band', 'Choice Band', 10000, 'Held item; increases physical move damage by 50%', 'cho16'),
  17: ('choice-specs', 'Choice Specs', 10000, 'Held item; increases special move damage by 50%', 'cho17'),
  18: ('choice-scarf', 'Choice Scarf', 10000, 'Held item; boosts PvP turn-order Speed by 50% and damage by 10% (damage bonus is used in NPC battles)', 'cho18'),
  19: ('life-orb', 'Life Orb', 2500, 'Held item; boosts damage by 30% and costs 10% max HP recoil after a damaging move', 'lif19'),
  20: ('expert-belt', 'Expert Belt', 2000, 'Held item; boosts super-effective damage', 'exp20'),
  21: ('focus-sash', 'Focus Sash', 2000, 'Held item; once per battle, survive a knockout hit at full HP with 1 HP remaining', 'foc21'),
  22: ('assault-vest', 'Assault Vest', 1800, 'Held item; reduces incoming special-move damage by 20%', 'ass22'),
  23: ('rocky-helmet', 'Rocky Helmet', 1800, 'Held item; returns 8% of damage dealt back to the attacker', 'roc23'),
  24: ('muscle-band', 'Muscle Band', 1500, 'Held item; boosts physical damage', 'mus24'),
  25: ('wise-glasses', 'Wise Glasses', 1500, 'Held item; boosts special damage', 'wis25'),
  26: ('shell-bell', 'Shell Bell', 1600, 'Held item; restores 1/8 of damage dealt as HP', 'she26'),
  27: ('safety-goggles', 'Safety Goggles', 1200, 'Held item; prevents major status conditions inflicted by moves', 'saf27'),
  28: ('heavy-duty-boots', 'Heavy-Duty Boots', 1300, 'Held item; reduces incoming damage by 10% (entry hazards are not implemented)', 'hea28'),
  29: ('black-belt', 'Black Belt', 1000, 'Held item; boosts Fighting-type move damage', 'bla29'),
  30: ('charcoal', 'Charcoal', 1000, 'Held item; boosts Fire-type move damage', 'cha30'),
  31: ('mystic-water', 'Mystic Water', 1000, 'Held item; boosts Water-type move damage', 'mys31'),
  32: ('magnet', 'Magnet', 1000, 'Held item; boosts Electric-type move damage', 'mag32'),
  33: ('miracle-seed', 'Miracle Seed', 1000, 'Held item; boosts Grass-type move damage', 'mir33'),
  34: ('never-melt-ice', 'Never-Melt Ice', 1000, 'Held item; boosts Ice-type move damage', 'nev34'),
  35: ('spell-tag', 'Spell Tag', 1000, 'Held item; boosts Ghost-type move damage', 'spe35'),
  36: ('dragon-fang', 'Dragon Fang', 1000, 'Held item; boosts Dragon-type move damage', 'dra36'),
  37: ('silk-scarf', 'Silk Scarf', 1000, 'Held item; boosts Normal-type move damage', 'sil37'),
  38: ('sharp-beak', 'Sharp Beak', 1000, 'Held item; boosts Flying-type move damage', 'sha38'),
  39: ('poison-barb', 'Poison Barb', 1000, 'Held item; boosts Poison-type move damage', 'poi39'),
  40: ('soft-sand', 'Soft Sand', 1000, 'Held item; boosts Ground-type move damage', 'sof40'),
  41: ('hard-stone', 'Hard Stone', 1000, 'Held item; boosts Rock-type move damage', 'har41'),
  42: ('silver-powder', 'Silver Powder', 1000, 'Held item; boosts Bug-type move damage', 'sil42'),
  43: ('black-glasses', 'Black Glasses', 1000, 'Held item; boosts Dark-type move damage', 'bla43'),
  44: ('twisted-spoon', 'Twisted Spoon', 1000, 'Held item; boosts Psychic-type move damage', 'twi44'),
  45: ('metal-coat', 'Metal Coat', 1000, 'Held item; boosts Steel-type move damage', 'met45'),
  46: ('pixie-plate', 'Pixie Plate', 1000, 'Held item; boosts Fairy-type move damage', 'pix46'),
  47: ('potion', 'Potion', 300, 'Consumable; restores 20 HP', 'pot47'),
  48: ('super-potion', 'Super Potion', 700, 'Consumable; restores 50 HP', 'sup48'),
  49: ('hyper-potion', 'Hyper Potion', 1500, 'Consumable; restores 120 HP', 'hyp49'),
  50: ('max-potion', 'Max Potion', 2500, 'Consumable; restores all HP', 'max50'),
  51: ('full-restore', 'Full Restore', 3000, 'Consumable; restores all HP and cures status', 'ful51'),
  52: ('fast-tm', 'Fast TM', 5000, 'Changes a Pokémon’s Fast Move randomly', 'ftm52'),
  53: ('charged-tm', 'Charged TM', 10000, 'Changes a Pokémon’s Charged Move randomly', 'ctm53'),
  54: ('elite-charged-tm', 'Elite Charged TM', 25000, 'Choose the Pokémon’s new Charged Move', 'ectm54'),
  55: ('pokemon-storage', 'Pokémon Storage', 50000, 'Permanent upgrade: adds 50 Pokémon storage spaces per purchase. Trainers start with 50 spaces; maximum capacity is 200.', 'pst55'),
}
ITEM_BY_KEY = {v[0]: (k, *v) for k,v in SHOP_ITEMS.items()}
# Display-only emojis; no catalog, pricing, or game mechanics are changed.
ITEM_EMOJI = {
 'leftovers':'🍱','choice-band':'🎗️','choice-specs':'🕶️','choice-scarf':'🧣','life-orb':'🔮',
 'expert-belt':'🥋','focus-sash':'🪢','assault-vest':'🦺','rocky-helmet':'⛑️','muscle-band':'💪',
 'wise-glasses':'👓','shell-bell':'🐚','safety-goggles':'🥽','heavy-duty-boots':'🥾','black-belt':'🏅',
 'charcoal':'🪵','mystic-water':'💧','magnet':'🧲','miracle-seed':'🌱','never-melt-ice':'🧊',
 'spell-tag':'📜','dragon-fang':'🦷','silk-scarf':'🧵','sharp-beak':'🪶','poison-barb':'🦂',
 'soft-sand':'🏜️','hard-stone':'🪨','silver-powder':'✨','black-glasses':'🌑','twisted-spoon':'🥄',
 'metal-coat':'🛡️','pixie-plate':'🧚','pokemon-storage':'','rare-candy':'🍬','raid-pass':'🎟️','potion':'🧪','super-potion':'⚗️','hyper-potion':'💉',
 'max-potion':'','full-restore':'','fast-tm':'⚡','charged-tm':'🔋','elite-charged-tm':'🌟'
}
# Official item sprites are uploaded to this Discord server as custom emojis by
# !setupitememojis. The mapping is persisted beside bot.py so restarts keep working.
ITEM_EMOJI_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'item_emojis.json')
VANTACOIN_EMOJI_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vantacoin_emoji.json')
def get_vantacoin_emoji():
    try:
        with open(VANTACOIN_EMOJI_FILE, 'r', encoding='utf-8') as f:
            value = json.load(f).get('emoji')
            if value: return value
    except (OSError, ValueError, TypeError):
        pass
    return ''  # Do not substitute a generic coin emoji when the custom sprite is unavailable.


def is_server_booster(member):
    """Return whether this guild member is currently boosting this server."""
    return bool(member and getattr(member, 'premium_since', None))

# Actual user-provided VantaCoin artwork, resized to Discord's 128px emoji dimensions.
VANTACOIN_SPRITE_B64 = 'iVBORw0KGgoAAAANSUhEUgAAAIAAAACACAYAAADDPmHLAABPIUlEQVR42u39d7jd13XfCX/2/pXT2+0FlQAbwE6qiyLUZYmWZMmgXJLYcSa249jjMuN5PO+bMQg5ZfImnsRxxhknsWM7tiwBtpotUYUSCJJik1hEEgABEL1e3F5O+/323mv+2L9z7oXt930tsUke7Oc5Dw6AW845a+1Vvuu71oIr58q5cq6cK+fKuXKunCvnyrlyrpwr58q5cq6cK+f/EUf9XX+DAgoB7kXt3b5TDR+4pNjxN3zhA7Bj+4hwYK/cC9y7G1EgV1Tk+0zYsgu9b99doezbFYqIRqnv+m6I7NL79t0V7tt1Vyi70PJ38MJ837+hXbvQO3bcpXfs+Kei1I9YcH/1S8JP/AgjE9uGRgsDAwP5QrERhFFDRbqgkMCKc9LptlNnFpPFzlxzeXl27sTM1L1/xPRBSP66Uvxw8MC9l9QD7He7d//1X3ZFAV6Nmy6oBx7YFezYca9TSvWF8AuQ+4e/OXldYXLDbblq47bCQO36uJhbr6NwLMrF1XwxIgiBQIEWEAvWQJpAmmI7XTqtLiYxy6Zrprqt7umlhZXD7dnmk/PnLnzrp/75wuFT0Fl9Hbs0ew8q7tnrvl/dhfr+EvwuDfcqpbTtfd6P/U9sHtvxgXflh9e9Izc0+LqoFF5VGiwpQgGbQqcJ7TYkXefStpO0K1grOIM4AecQEUAUWimU0kEYaB2HEEcQKkgNy9NNaS80TyzNrzy+cH7uS0995dgDP/OXnF5rGe69d698v1mF7wsFkD07A3bukd5tf/ifMnHVhz92d35s+w/HA5NvLk0MlLzpn8EtXXA0Z620F0TSjiJNFWlXiXNKIatCdw4ERATnBHEO50AciOr9D4JSEuYiwmI+zJXzmnwInYT5i8vLC5eW958/Mf3JP/mNE1/8T4vMeyXd+X2lCOr74MbTE/yZT9z0htqNf++nw6GbP1wYu2oAUsSdwLUOp9I8C50FRdrRuBSsQ4mAs4jtSbYnfItYyUTsLYA4QYTsIThncdbhjMNZiwgorZ0KAolLeQrVQhTWctAxXDq/eG7q5KVPPPYXL/zXn/4sR3qKAHu91l1RgO88sLv3XlFKKQtw8f4ffHdly87/MWy86QNxbauCWUz6ZKq6ByCd1qQtheki1qCsAZOCSRFnvI93DmwmeCdKiRMnXglwgiifQogDJyCIF7oTRHqWwSFWsLanECJhHLtCrUR1uBxRCpg/vdA8d3zuU49/8YV/9z/sSZ/vWS91z157RQH+lmffvl3h29/+cQPCpb983dvKN/zSrxXGdvwAuQkcy9alTzvcEY1bUMpaMC0wbUhbkHa88G2CGAPWgrNeqr2b7xyIRcQh1nnD4ANLEHDiLUNfAZwXeuYQMlfhsq8RnHUopaRQK9r6eCMOG3nmTs53zhyd+q+f+heH/vm/OsGUiKh771Xqe9EtfM8ogOxCc6+IUkoO/Ss2TX7w3+wubvjQPwjKV2NpG0mPiMj5QKkVoAu2ibIrkC564SdtsIkP/NIuYlIwBrEW6SuC65t9xK36fdu7+asK0PMHIj5m7MUMzq26hP5rz2IKpZB8tWTrkwNRWMupi4cuXTz85NldO/7Z6f/srQGBugd7RQH+2q2/K3z72x80IFz42j2/UN/+E/fmR98/YOlYMS86ZDEAgw/0WsAKyi6DWQKzgiRL/vanHSTtoGyCFovWGnSWoCkNzmAzn+6sBaV8TiniPwhxOGOxSUraTXCpxVjBOv81oHCZ4vgvz8xG5uZ7VkGHWkr1sm1MNmJcypEnz913338/8Iu/dD9HRXYGSu11fI+kja+pAniYdo9W6h77xK9y7TU/8c/+Y237j7wLJrHmUCLuYogugxQUSgskIB1gBZy//dJdhGSOQAw60v6nJimtpQ6Ls8ssTq+wMrvI0kKH1vwK7ZUO7VaCiENpjdZQyAfkSzkK5ZhqPUexkqNSy1EqR8ShRqzBdFKSTkqaWpRSXncQFIJS4Jy3GEopUN4qBFEgtdG6KwwXoouHp+ef2Hf6lz/0m9N/qLTi1/830d8LLuE1U4Bdu9Af/w3txDkOf+LOn5i880P/vrTuXXVrFhNJD4QqAFEjoCoocggBCovQBVlB7DzarRBoA87Qnltk5uRFzhw8wfnDp7h0ZoaZi8ustMEY/06VBjQEATh85KcVGAtKQOPDhmIOKlWlGvW8NCaqanJjg/F1NanWc2hnSVsd0m6KAForlFY+k8Bbkr6CZBlGvly0A5P1KFlu8/RjZ37njb9y8ldAdffslOCeva+tS3hNFMBHxn9m34fk/sv9H/4/1r3l/T9Hfhyz+GKqZDaQsIYKqxCUEFVFUUIIs5StQxA7NIpkeZ6Zg09y/LFvcuypA5w8NsdKC8hBrhRRr8ZUqjGloqZUCsjnAuKcRmlFkPl7YwVroduxJF1Hq+toraTMLyQsLKYkHatihTQqsPGqCpuvH2Vi8yDVWg7XadNpdhABHShQqi98xKF0pgjOoaNQqgNVl8ur6NnHz+3/3d8++iO/c5CLe/YQ3PMaxgWvugLs23VX+Pbd+80fvIPJ9/yLH9sz/sZ3vdm1m6ldPKG1FkVUQYIihAVUWEFUFSghEhDEVTRlmhePqfOPfl4OPfAVTrxwhtkViCohg0NFRoZj6o2YWi1HsZwjVyyQK+QI45Ag0ARhgNYKxGGNwxqDWEfaTbHGYFNLu9Wl3eyyspiwtGyYmU+5NJOystxFupaRBmy6bkhdffOkjK2roE1Cd6WNKIUONKD8B6t9KVJpnX3ainwxl5ZLYe7wc1PH7ttz+AO//GUO79tF+PbdmL/zCuCDvf3my782dPttP/qhPxu66fZNdu5CIssXQhXnIcyDjpGwiAqKEJVxEqPzQwRspHXxPGf3/wHP3f9ZdfJEW0xOMzBSYd14jrHxIrWRBoXGAPl6nVypQBgFhIFCIz49dD1MwGAzfGAtEuiDOIexDpNaklaXTrNDa7lNc7nN7HSbC9Mp5y8mLMy0GSzDNddWuf5NVzG2vgrtNkmniwpDbwmy+AAFOtCoIACvEKaY1/HpY/Pn933p1Af/8SdaT75WSqBebeE/uHvinTfu/ME/r19/Xc2cPZqQroSEOVQQQxhDkIOgiKg8xDnCwlW0Z5U698CfyZGvfYJTZxJcMc/k+hKbN5eoj45RnNhMcXSSuJwnUhZsB2cSJEkQm4FC1mRIjwHrwFmcB4Z8Xm9tP7+XPhPAB+rWCUnX0Fpu0ppfYX62w4ULbU5PJWp+uiX1SNh28wA3veN6BgbzdGbmcCiCUPcVQGmNDgO0Uj7ucGIjMdHZk4tzX//qmff+7Cfb33otlOBVUQDZd1eo3r7fPPwvN73nho+++3O1TZvy5uyRVJl2QFwAHUIQeQsQ5HAEROVBrF7HhW98i0Nf/H119PAsFAps216Qa64fobL+ZsKJm4kGRtChge4SrruIJG2lbDdDAC24rmCtWgWFDDgrXuimD/Y45xBncD0IwPh/c72agUMp7URE6LRSFmeXWZhd4eLFDoePd2gvtdVVY0puvOtarrljE7q1SNLuEOZilMoCQ63RSqMDTRBrWm1j3XIzmjq/PPu1+8+/6+f3tp7Zs5NXNTAMXg2fv/kf7jcP7F7/7pvvec/nahvW5dLTh6227YAgWg3PVYAobyKj+iiLFx1P/97v8uieP+PMXMq1Nw3yrncPce2b3kfp1n9CtGUHYbUCto3rNsEk4AxKnFI4lDiUGFFZSYceAOQcIjYDgnoooIeEPQjk4QZxKMm+oPc1zlisdQSholgtUKzkKJUDRhqKMNbq+EXh5HNTpHNzDF63VdXqOUy7jQ5DtNboIEAFGh0q0JpCtaRTCUwxMOX6QHT3lmDhsz/9WTW3axd6//5XByd4RRVgzx6Cu3/+lP3SLw+8/rYfe+8X65vWF9PTh512HY0OvXXQGqU1gkYFmrC2npOPHOMbv/3veeqbpymMD/C2t1a57a47KN3+S0o2f0ipXARmDtJlEIMSA2LAdlEYcFYhVsT1zD6qhwRmeG9m6rXyf2aIILJaM+rHBkrhRGX/pxDBOXDGgYJiKUexWqRUUNSLwnxHc/TIEotHT1KeGGNk8zBuZQkVxQShRgcKHWp0FCJKU6xXdasrphJ0GuVK7r3myNKf/PvP0oFXRwleMQWQXegbfkG5z/2j3NY3/NT77h+8dlPDnD5mtG0HqKAfFSulESfoOIDiBN/+83088J8/xelFuPH2Id76liHWv/WjxDf9JJSGUMksuJaHg6ULLgWXgO2C6/RMvMIa1tx6pVzGAchuuVgHTnrGwufsTjI4eBXYQQQnKAHEihInGQTkkUBrHEopStUChWLEQEnQUcALpxJmXzil4mpdTd6wGdqLqDBER2FmCUJUGOFQFIeHdGulmw7mu6OjE/G2Le9Y+dN7dxD84ferAoig2CGK//Pe0vs//gNfHr99+1Xp6WOpSlpBLxIWvE8UgTCXI43GePA/f1Z9488fUZ1imTe9sc4Nd1zF8J1/j3jTbTizgrItUBZIvNAlw/5tCq6jEKtwxpt7Z/2tFx/wKbEe23eZoD1s6z2E2L759zoj/cfamsBaBZF+wOiVxVlLnA/IlwuU8o5qCU5MCzMHThMVCkzech0qWcQHvCEEIYQRKoxBReRHJ/TSpbl0tGK2vXlDoN//r9tf37eL8A/3v7Jo4SuhAGrHjruCzZv/of2vf/yWT2x+++1vt+cvJLQWQxUG/gPNABPnHFEc09Ij6mv/ca967CsvkBuryl1vLrHldTczeueHCMp1pNtEKQGsF7qY7NanCpcoL3zjr7Kzq1VA6T13a4TvfXtPuM45Jc6uCtnSV5CewFeLRKt8gdX00X+9E7DWoRTkiznyeU2tIJyYgZkXTqtcvqTGb7kRunNIkEOFEQQxhDkkiAjzFcKBCdW5eNoONsJ33DKQPPaR30qP7tlJsPfgK2cJXnYF6KV7T/zOjb904wfe9MtuaSWRhYshQQCi+iRdEYiigHYwzL7f+Yx64sETDGyuy1tfX2bD69/A+Bvuwlnnb3f/mzKfLgbEoiRFSQK2q3ApSizKmVWunzOsBoE+1espni8FrxZxMuVY89ytCj2zGk7WFH0yBeiziLLqRi+GKJTyEoZK1fKGk7NKnf32CUq1ATVxy/W41hxEReWVIEJFeZzOEQ2sV7o4SLxyUhWKuXcNXFz8o//xa7QA9UrFA8HLHvT94Gn76V8eeP0dH3rTn+YrFWcunQ200r0aiS+UADqAbn5cff2/fFE99vUTMrSlxhtuLbLx9XcwdtNNmG67n6eqHrImmRVwGaHTGbBdpcQIziicQbmeS7Ao+i5A+ZTPrbqAXupHFv37f1PibFbylb6g+xZhjen3HJNMkXy5sa/YPo10xIVYRZGmkvNKMH/oMPXJrWr42g3YziIqLkOYg6iMimugC8RjNym3smImKzP1Qj0/tvFtS59+4J/u1Lv3HnxFFEC/rJU9dvITIvnb3nPz79U2jkVm5gJaodABWTLsUz6xUJvkkT0P8/jXjtPYUOX2G3JsuP0WRq/bgmku+ojedsAliOuA7aCkh+YlPu2ziSd3+Ki/FwDS8/1iRfnArc8GWi0HO4sTi7OmTwxxIquxoaiMK9Az83iKmMtMf48gwlq3kH0QooTM0pRqBYbGa9yxLSdT3Vge/G+f5OLJUEWDG3zaG5chqkE8AOEgzlbJ3/BPQqltSG+8uf739/xs/YPqnr12z55XJl7TL9/136nvuWev/Se/fe2ujbdvucHOziWkncCX4MQLXgc4YwiHJnnqSwf45ue/LcXRitx+Y15tuu0Gxq/fTNpayW62VeLSjOTRUWJbCttS3ve3vd93KWsDPZyl5899riZge/w/rZyz/QpdP+p3/WheWeNwzgu+L+yMBNIjifT9fnbTySCGvkvwVUElzqEcghGp1IsMjJS5fmue09NOHvv9P6DZ2aJ0ZRgJ6xA3IBhE9Bi4Icjfhtr0j1VtOJDrbxn5zbvHKe48sEteicaU4OWRPcGNHz9k9/xc7ZbXvf+WPyiUS842l7XSgUJpb8C19kFfvc7JI12+8jt/wZzK85bXldh881Y23LoN00l8PX1t7daDp2QUXp+P4cAlCjGqD+9e9vAgkDhRYo2/5YKP+l3vFnt6mDMoZ0U556SX+omTy/3+mhsufyUYdLKa+ohzfRGpNZQPJ6LiYo7AGRyKo4fmKadLbLjzozjVRQVjiBpCMQFqUmEDRel6LcvfSgfC88PD1aB59b/4wkP37iHYvffljQVeHguwcyciwrY3X/1vGxsGQ9PqiNZaqSBE6RDCEFEhQS7HcrfCo3/4l1xsBdy8vcj45mE23HwNabvjb2/G4BVrEZP5bpuKGIOYFEk7SOo5f2INYroiJu1Tv8R6K+CsqCyyF+es2DRF/K32WUCWHDhEnIi4flzQS//WMoQ9L9ATQiWrIkr2UjPI2LrMG3kKmc1+lkE8pVmE6nCV9RMxxZEyj9/3IOe+8ZQK87coJw0UmxAmgYKPeXWEG/4HQWLFTUwW/+d/fifj7MTt2vUyWm0gfOm1fQJ1z177F7828sGt24bf6TouxRGICrI34n2/GIuur+Op3/8qzz6/yKZtdbZurbLp9psI4pgg6EHC3lWgI18j0BGoSHljpbO4UIGKAZOZeREcCitg8QX+DipZaWcKQd/UizgvJJ8giOvz/Pzfez7dCSityEU5TwrtZwVZ7t8L/sQiTiGi8R0F/v+V89GrKFAieGMY0mlXuGaj5YUXIp74k9/ifdt/kNzgFlxaQakgu94GzFGCoTGVFG43w9X7B7bdNvArSs39quxB7/5eUgB27hLYHV5787rfyNXLYlQMOvFCzI43/Q1OPj/NM195ltJokWs2RUxuv47SyACXjhxn+vQlwjiPk6xoEsZ4GphWUaQFZdH+r0okwDlNmvSCO7CpEcnImqbTplovyIYtQ57A6RE8BCtilRIngvKFnV4/AEqkL1xxoBTdVpcXj5wENEo5JMsqekRRJxrnVPb9ehVG9nwx1c8MAHGWIAq46tohtBhmF4Unn1/gui/9a67/8T3K0vL9KKyIcBHkEtAkd9Xrg7lD97vhhvyjXXfxm+xkahfo3bw8ANFLUoB9u+4KldptvvzPJu7ZfFXtJqfKKVoHBCFKB/28T2NJXI2n936Gs8uKN91YYGLrOGNXT3Du+SM8/bVpipPbcek5RHmwR0sLhSOMtMRxgTiuUShWCIKYJGlJq71It7tMmrQxJsEkvpJn04TS6IR66M8OyOvuXM8b37qJ5YWWiGTlXiNY55Qg4n18drutyyqB3vxb53jioXMMb78dHbTARYiuKE1elMqhXAfsErgltEqxaQdnumRBhY8xJOMLpilhdZiL5xIWHr/Im942wdhMi+mZAt/64l7WveV+KpvehUlfBDULzKFkHteeoTBSVGrgOlNf+lbj6i3ln1FqZfe+XQQvF5/wJSnAjnsfsOxWesNVlf8lLBXE5Kqepx/lvAUQhXOGqDHGC/cd5Lknp5jYVGP9hiIT12+BSHHyyAyLsyl3/+//K5AHjgNLQDsz+SVgPXBd9rwXBL0AHAMuAcseH0i7EFU588xB+cInDjJ8bI4337kxK+mKjwG84JUj89sZlOsthPfbWim6HcOTzy/y9+6+gTt+6B8DTWCTQGPNJ3AOOAWcBubBtlf7FGzi/Q4CUQRi+e1f/DznT6/wtlgzOFrlmg7yzDNtnt27i7f86jUIL6LcskIWBbsM3SV0OE/t6uv0/JGnpF7np/7eKP/2HR+nmQEP8popwJ49BEop+7n/efi96yfLt6a6bpRWATr2zBflK3xBkKPdrHLgSw+Q5gKu3RwxtGGccrUAHcvEZIO//L197PmZt3H3x3+fOH8a17yYUaoCCMuQm4XoHEoPIFiUOYck89Cd9xVBpXCdFrnhIR775AP88f++l5aF8UaZdjPxVTyQXtQuZOZffEDXj+4zNNBpwZmEXM7yyf/3v6V55kXu/NmfwrSfRAdVb91dF9IlSFfAroBt+yA2yy56jSc6DEnjCr/9i7/Dvv0zfPjuGohQqpWo1FpUh8o89fVHuO4Dn2Nw2wSmeU6U7YBtKmWaYjtdaqMFrYqDZqAzs+HOu/I/+Md7Op/adRfB7v0vnTwSfveB/y6B3UxuqPxiqVYkrY76Dqswh+jQ1/cFdG2Ck194VB07PCfjG6uMjBYYvWp91mihKEQJI5tDDj07z8Y//5e84e+/C9N6wVcJFb5wYnIQ51Fhzn/ISRPVbUOa+jp+kpCrlTj+1HE+8W++gOQ0b7hOUa5EpNbhxJf8nA8Y+1F9Dw5em+d7boBCK80tV2se7sDnf++zrLutwZbbK6QzUwRB6JtNrPGoo/j+AmyPZ+DrHS51xOUyX/3j+3nysRlu3q4YH7B0u+Lp6JUCm9YZjhxQvHDff1NvufrnoDstYlOlXFcwvs8hyudobFrH1MxFqg39Y8An730At1u9Rmngrl1opXa7f/fB+NrhgeAdnWjAqWItEB1DWICghAqr6EKDpF3i0Fe/xrLWasN4xOD6CYqVIs4KWENUqnDztRFDYyEH9z3H4nSOsDKMBCVUWEZUATEhdAyy0oJmBzoCJgJVQHQBXaixnNb5k3/3OJdWFJPjmo3rCkxs2ZB18VixGYCzit/3Uju76gKyrzHGEuUiBicGWDcq2EDz5d/9Cs2lPAEFJAnBxiAFUGVQBf8ISxCWUFEJgiJhucLiUo79XzhNVFVsGBfqAyW0VtjUUq4WaNRDCo0Czz38bVk8cVhCOtBdELrLkLRQpgutJQY3DumOC6QQuHf83K1sVAq362VI47+rH7CDuzTArXcM/MjYcBSr2nqjwgKEZVRUQ8VVXFgmKG9i6vnDvPj8lAyPlWV0osjQhjGcsSgFaZIwOD7Chu1bGR6LOHuhw7H9D0Ptak/eDyJPrfZS8YMcLuP3+QAuKOWZOtvm5AszrJ/UbFmvGd28nkotT9JOsGkPAvapnO8MygChrGnUZXm+zbqG0jRhbMMw27aWcKFw+OgMnWaEDgQxWRm6DzzZVcJpD2U0Kbpa4Rv3vcDx4y22bFAMDeQYGGngnG8giWLfkDLQiLkw4zj9zcd9g0J3GdK273ayCbbboVzNqeLgYFqOXen6TbkPAnDXa6UA9z5ggaDRiH5IojKqvlGj86hcA+IaRAMQ1YFJzj7yMCsG1k3EVIcbVGplnPGUNyUK5yyjV21idLxAdVBz/olv0F7Q6NoYEpUgKnqyaOZWfGloNcZQQYRpdtl6y1ZuevPVzM85qkMDbLx6nE67u1qu7QE5xva5fs6uafLs/ZtzWCdYI0RRQHFomGRRePsPv4vByQLp0lLG9c96Dnt9hpngezBhEAcszcPjXzxEqaZYN+wYmxwgnw+xGZvIOUdUyFOvaKJ8wJHHnidtJmhnEZP4/kZrEZMSqJSB9aPKOUelqj4AcO+Ol54JfMcKsGcngVJKfv/HazdXy9yY5CddUJ3UEpYgGoRwBNFD6Ny1dKYTznz7m0SVmJGhgMb46Go5MGPd2qRLqVpiYvM4o2Mx01Nt5p95FF29EQo1pDAIcRWJy0hY8MTRKO+JFWEMQYQEBQgNb9v5DiQR5uZMv8vH9Vq8s5vtXNYPYFdr/m4N2tcjgXpM33H25BJDQzF3fuROmD6E0kEW7Lk1HEPnKeDiAIcYgx4Y4emvvcjxYy02rdcMDhQYGm144dMLQIUoDimWIoZGCpw7Ns/c6fPoKIQ09T+vZ+26HQYmqtoFIXHgXv+j1zCkdnu86lVVgOFt/hdu3Jp7/3ADHQ1vN0SDoEcRNYowgbhNKuAmtfTCNzl/PmFwuES1UaQ2VMOk1kODTvkafQb7jm/ewOSGAp0g4PyTX1ZmqaZUaTvkxpHiBKowgioOQX5Aka8pcg1Fvgb5Oro4gO04brjrTrbfuo6nn5pl6vwCgdZYYzOz7m+8MavP+8WeXt9/X6aC1oqlZcuhZ2a49QPvZnAiJF1aRKnA1xp69f9efUI8xU1EE+RzNJdiHvvck4RlxdiAY3CkQZwLsWvJJs4rTq6Yo1gKWWnD9NFT3tplJe0ewcV2EyrVWIXFQlqMbOOWLcEbAfbufGluQH/n5t+bnUqJd+soR9C4QwkDwARKbQK2groKyHHpuftYSWBsOKRUr5HLRThrRMSJB19E4QSbphQrJcY3jTM8EjN9cVmSY/sE/QbQmyDaCoXNSHGjojQJxTEojeCfTyDFcWw0SFRq8JYf+gidJeHg81MoES9w4/o1fn/7ezGAW/2zh+mL9Jm/Rw5Ok89H6m0f+wDMH4Igf1kDqFrDWEAphAARQQ+t59tfOczRo002rNMMNWIGR6oYk2akEekXkoxxhHFIuagwgeb84XNYC6pX2cziCmcscQjloaoEypHP6x0ABy69ihYge+9u112MFYrcIsVxdGW7xk6C2uqVgCoqDDDNY3Lm4JPYXECtrKgN1vvlWbKCjfSDJl+dG1k3ych4jqVmwOLRvQSpIPpm4GpQ14O+BgmvQeKrIXeVSG495CYhGkHFE1gUN77vH3D11jrPPT3F0sIKSqm+wG0W7K1yAr116E/9yBRCKWF52XLi+Wle//73yPDGAmlzAR0VEK0RvVqz8MWurKchLBJUB2ktj/LUF75BWFWM1y0Dww1yuXCN4LNMJCOthlFIPhdSKkecPzVHa6nlayMmYzeJ6wugPlxTJhXyOV4HcO8DL62H4DtSgL33+K/fsrV6y2BVqkF1qyG+SiF1FIXMJE6pUB+X5TMPcurkEtVGnnItolQrY1KTvQ+HOCu9DxznvBUoFxnbMEKcD7nw4mmY+pRSwbiCIZAJFOsF1gtMijAOahiogyqiVITtTlNs5Lj9Bz7K/JTh2LE5wkBddus9BTyLCcyqK+iRQZ0IQRhw7MgMURDwhnv+ESTnID8AcQGiIioqQlyCuIzkK5BvQHkUqY6gJ+/k8Nee4/iJFYaGNY1GjuHxOiarU/QYxz1eQgYZEEYBxWLEwlzK8swKxDFiU39JepwHY6gMlLVDEyp33bsa1JQvRahXRQF6/n+wkXtTuSAEtW0OdMaMmEPkIOKeFjjP/PGnWViCgYEchWKeOBf1R61If66CT7yd7QnEMDQ2Tm04x7mzmqUDfyShmQZVBWKEPJADIlaHRcyBuwTuEpoV4CDb3vtRRgZDnn3qvM8EYNXEW+mzemyGCZDh/73afrujuHh0mte97/0Mb9lEajqo8jqkOAylMaQ4hpTGkfIkqrYR6luR6tVKD7xBdWY38fwX/xKXV4w37KrvN+7yHkQnl5Wag0hTLgY0O7A4NQc6XpNW+s/LpoZSOVI6F9tAy/Ad13ENwD0vIQ74jr5xx3YfuxeK6jaURvJXa+goOIzwDMgRcBeAGWZOHGDFQKmoKVRKaB30SRb8FW6en+RlMGlKqVJkbMMwXSKOfvMFOPcnQhAj4ieDwBTICXDHwZ5CpVOodAmVLoPpkLaOM3BVjZve9m7On+xw+tQSQRD4Gr31RZ5eSrjaFOL6/x6GmlPHZskFcPtHf8HXJHJbUYX1UFwP5Q1Q2QTlzVDeAsVroXC9kvAGguCdnN+/Vx09uUi1oRmoxwxPNPps4T6NTFZbFjwgJeggIIzAKli8OIdTYUYyUVmnkmBTSz4fkC/mbCEUVSnrawG2XXp1LIDSH8MCOgzspk6aw+WKCE8IcgjsGVQ6gzJz2NYMl06cREdQykFcKHhh2x4tuxcJo5wT5cT1By6JOIbGRqjVQk6dFE7v+y1U9wTocyDPgnsOzHFUchHVXYRkOXssodJFVGcF3CFu+uCPUM7B4YMXccb0LUCP9LGa92d/t57a2enAhRcvcdNdOxi4+s2kqUMF65FgHMJxCEchHPPPg3FEjeLcADoYI5k/wzNf+G+0tWa0bhmZGCSXj7B+qlg/67jcFXg8QGlNFEIUaRYvLWKz2ZXSn2nooetAK3LlHAFCFKqrXzUcoEeU+OlrGAjoTnaSAipeUqRHIJmCZAa68yizQLo0x/ylOeJ8QC6niXP5DG/3LEs/f89gjenn5yIes0+TlFK1zOi6AVo25smHTrJy8BPoYAaS46hkEZWs+EJMMp89FqG7BMkiynawc88xeWOF62+/mVMvLjM1tYJWKmP6rvL6V4ki9H3/udOLlCPH9g/+igcspAAU/J9SyiqWcRb9J8ACuNMS6HlO3f9bPP3silRqino9ZnC0hknTrLnU/27r1vYTsIZkCmGgUWFAc7mDs1miucZaOudrGvlSHmchDLgKYPvId18V/FsrwL27svz/qmgCsTUbFJ0KlhTtC5DMoZIFpLtAYFp0l+ZoLzcJ4og4FxDGETa12S0XnBHlo3Ej4pys5dkb5xWhPjpCuao5P6N49vP/BdOc94OhkgUwC9mtX4GkCUkTSZt9a+Bay2h3RN34gQ+q7gocfmEGlfEBrJU1N0/6AZkCuglcPHGJ7W+5g8Hr30OankBpC6SgWr7kK9Ngz4A5DulR6B4hCC7QvPQMj//5J1kWRaNmGRmtE8c6qzb6eONyqpmPYmxm+XxioVAakm6CMTabXyhZ6uj6AWGcj5WxEAQyAbBz23evAH/rauD2g14BhhvReKystjpntJ3X0pn19CdnfA1cadJmSrudEpXi/kQOa8zl07XWsiZFrVKtEZJuSqlWZnS8xrnzKY8/eIrJtz3OVW+eJF05jVa+Eic2yaaBZi29vuMApTRu+oBc/aYdbLx2nJNHL7Lt+oF+INpv7nBZKRghijTnzqwQOsvV7/1VBQuCnELRRuyCJ3/YDkoSP4AymxomJkXnJ3nus5+Wbz3fpDEZ0KgHDIzVMWlWaMr6BnyTsrussUTWcMsVEAaKTttgUiEXBBjTzZhmmQV1QhwHKvXZwwCg9Me/e0j4b20BeoBDPs+osgZDKIFd9IWLZAVJViBpgU1J221S4/2Z9gNzMpDFeaYMVkR8Xm6NwWQVuZ4vttYrRmNshEY9ZLqleObzX8Qloe8PTLuQdlDZn73n4ucCo0wXu7JILjzGrXe/Qy3NCseOLaK19AVv12QD4geLMXV8imtu20Zj2+2Y5DOo5AA0n4XmEWidg/Ys0pqH9iK0F6A5S+BWWD51lkc+8wDLWtGoOoZHGuQLUYb69TqH1Goc4P56H2I/mdNgnK81oFQ2uMJ43EQczqXEucBbB6gCcdawpF5RBdixI4sERRrGCkoFnrWSNJGkuVq9Ml3SbhcrEEcKrT3TzfQCMVll0Trr+m7BGllt47N+IkdloMLwaJGhIc2BJ45x/MmjhMU8rtME0/XNIWmCmFRhskqhSRWm663CpUPcuGMbteEiR44s0O2YvgVam/trrZia6uBahmve/U+UDp4SWTqAak0hrTloryg6TUVnSanOInR8HCKtBXQc8Mx9j3LoxQ4jI4qBesDASMVjHrJqaXox0GWZQDbCljW9ioFajbd6TaerpWqfLmvVb0Mq3O6DklcPChYnRZtm5IpkBbr+Rqo069ZJuzjTRSnP6BfIEDjbD/rWUqydrOm6yQYw+DE+Dh0EDE0MMzSgWerCY5/eh6OEsl1fkjUpWINyqWANmER6iqDFki4v0xhYktve+zqmzhrOnV327siuIpACWFGcPTrF5DUbGb31erGX9qM6KdKeh84idBaEzhKqs5SRUVpIe5lApSxcXOSBT38Ll1dMDjgGh2vk8gEmNf3ikutXI9d2GvfG1PsmZms8JqGVIgw8vOyDxR4RNcMRsnjBe1OVGx4j5iVww75jBXBOSr4LK/UBWJqs3kbjnytl+nPyrBXEZGQM26vL90gZapVz76x/9HN0h+kmNIbqDA+XyNU03370KKdfmCMs5pCk0x8K7W++8dCpSUVSbxmwFqaPcvv7blPViubI0QVM6smjPR8cBDBzqUt3MWX73R8jlKdxCxe8me8sQ6cF3TZ0muK6HaTbwSUdTLOJzuf45n3PcuR4l8aAYqAaMjBa96//sqEk3sqxxgW4rHNpbUWyF8kopdBar4n+V/sV+p3JnrgUFOKXxuv8zi2AuNA6MCbpV6qUTZE0xaV+Pm+oHYGG1JJRqNfc+N6oHit98KXH0vE/bg1SZy1hHDA0PsDoYECrIzzx+ccgrkCSeP9oUlxqEGNxxioxFpdaXGrAQXrpIuvXK7nhzm2cP50wPd3+Kymh5vgLlxjdOMqmN9yMu/A4KrF+0US3g3QT5bqpsolRNk0xnS6m0yEMhPnpNg/+xSF0UbFu0FEeqFHIR1gjKFGrhNMs6LN9ZVgVvremrt/5ZIwjijVhpLPytSDZ59ZDUY0RP9wSXNh+acTQ78IC+Nefdn3AJzb7wI3BGYdJLGGkiCL6AZ1J1zJu1jyM6zF11GpOvBofiAgmTakOVhgdiqgPaZ7Yf4TTJ5aJ8hG2m+JMFj+kDpdaMYnBJhbbtdjEkibA7HFed/frwMHRowsg/oMNtGJuLmXuYsK2H/gosT6GWZxF0gTb6ZK2u5hugk1SbJLiul2xSUra6hKWijzylRc5fjJhdBgajZDB0RppanvtYGtiHt9v6N/3aqOzc1lmkP3dZG6iXI7RQYBN0syCuFXcwjrSxPYm3th2+6URQ//2CvBAZgGstJyFtN3BJgab+uGKvXYp00kJIz+Z06aWpGsxSdovu9p+DLDK0rHOie21dXmMQDlrMakl7abkciHDY3UadcXMnOXxL78ApTouSX1Bx1issRhjsdkMQJNBy040rXMXuPr6GhtvXMexY22Wl1PCwE8nOXF0hpHJOtfvuBZ78hFcqrFJF5sk2G6KSVKxSSo2SSTtJiSJQQea6emUh754BF1UTA4K9cEaxaKP/KEH+LjLon6f6nlb75zgTJbaQf+zUAjFSoxSBpckfb6C9JZXiNDt+N1Y1tE5vuJ3GKlXWgEy+dM1LBsLSauNTc3qDTRZNJ8YolBTqcakqSVJHN2OVwBr/PaOXhm259esyd5cBhCtWgbrLYixVAdrDDVCagOKpx44zMys77TxwVYvfrB9SNlm5A9rLUnXEK2c5Q133063CWfOrBCFmpk5y9ljbW790HspB6dozcxhU4dJTP97XU+hTIqzFtPpkqsWePSrxzl5OmF0WFGthgyP1voC7E+WWds6vqb2YTOzLmvqEsZ4oMdaodIooHSATdPs+5302Upoul0R5YuDzYO+geLVcwHNrps3FtKVDmnXt167bKiCIBhjCEKh0iiSdA1JYkk6aabxdk0j5ZqiTK9MixOfLdjL+vDT1JIvRIyMVBgd1kxfTHjiwZPEtRqmmylXajNL4DCpw6ZZA6cxOBWwdOo0N71umM1X13jm+WWWW4apM/PkBkrc/M4b6Bz/Nk4iTJpgUpsxiTKLlabY1JImhiD0Vmj/V48TFhUTA47GYIVCMczeD330r7+BxEp/RU1/BqFd04ya/Z4k9Yjk8LqBbNyR733MGl2llzU0l7s4gTRlHt8Z+V03ifytFaCHN7fb6kJiodPq6CQxSH8Cm3jzmxowHeqjJQJxdDqWpJN4omVP4L0RLFkJuDewIaNv+Rpdj8FjV29ObajKaCMgKCoevu8w8x0/eSZNvBsy2cMai0kz15C5p+ZSm7Jb4qZ33URzUXjxxUVOHl3hrR95G7XoIu25BZ8SGoPLFk3gfDBp0xRnDGknoVAt8OjXT3L6bMrYiKJRDRgerWfB6xp4OcM3xLhV1NFkBbFeU0ovG8i6lNodRxwrGqODmE67HwetEa0ImqWFrmTB4NRansYriwRmePPskr3QSZRLmoluNxPQOgvofDCYJhbT7lIbqVGKoNMVOq2OF+5lFCyHM071a+Kmx8tbO39ndS1LmhqK5TyNgTyjw4pTx5s89c1LFOo1TCf15V7j1iiBN+MmUwIhYPHkSe542yQT4zkOHVjCFfPc/t4b6Jw8iOhwdUmUzygwSUra7ZImCWmSEkUwO+946KunyJUUY3VHbbBKvhB6V5QFa8qJ9N5Lv5iTgVy92Kf3fz1GsTGWTtcxOBBTHhogWVzsB4BklVOVBYrLi11RQJJw5qXSwv72xaDdXgFeuMj5bqrmbSp6ea4lgvK5tbX0AKKk2aIxOki9AovLlk4rIU2N7+JdqwD9KVxZStjPAuyaqt1qIAVQH64yXId8AR77ygu0gyJaqb7JXo0hsteTZrGHCCuzS4xUDde+5RounBZed/ebGK4ssTKz4IGXXozivOtIO10f/RuX3f4yj+w7z5nzhqEhRa2qGRypkKa2D/I45zBOlMt4Dz5wVmtSW9dfQdMHopyQGEeSwsatVeJyCdNcgiDof43LRtI3W5al+Q5WQceoo69aOViBKAVfOct8ajmrFSxOL/nJqmZNo4Uo0laXXLXI8HieVjOh3fbbNsimcfdycDTiM4MsLuijZj1wSLBGlDVWiXOY1FAsFxgcyDEyqjh+eJ4Dz81SqJUwiV1l+/R4fj2Ofy8A1QHNs2d5/dsnyTdi3vah2+icfBFU4IXvbL/33yTZ+HhrSVNDGCpm5h0Pfv0U+YrP+wcGqxRLcVb0YQ2ekbkAt+oW1k4dWR1Ts4oQOusHFGy8dsSjw2kbT4RRPeSYIArV/HxKa8XojlGsdNxBgIOvRjkY4FM/TABIYtUhrWFxakF6xAa7xl+bxAMzIxsGCUxCu+NoLrf7CtCLer1/zjKI/odF9rNWFaEHgngcXFFvVBipKVIHT9x/FFUqeVPKGrbNmkdvw1MQhqzMrjA5oPjZf/1h6sEszZn5/vgaj9xZnwamqc8AjCVpJ5QaZR5/6AIXLlkmRhS1SsDAaBVjfZNHr8GkP3Cqj3xm76E/XOLyamCGrtJqGUrVmMlrN9FeaHrKuA48Dd0X1CTMxUxPdcQ5wiSlNTPHCwDb9r5KCtDzNc2mPCUCyzPL0k28j/LEy1WYN1leYXTLKANVmF80tJdapMb2b6Qzph9lryU8rG3Zyj44EUR6/D1jLOV6iUY9ZGBA8dzTM5w4Z1W5XvIIlecuoZReQ2VZO6RMY+YXeOs7RmmfPoYo3WfdeuAp8fiBtdnvE+JcyMyc8NADZ4mLitGao94o+7w/tf6W9qL9tfOF+iynVUygD/2uWWZpjKG5Ytly3QDx6BjdhRl0GHm5Bxp0oJTSijDi4tllyUXQTXnxM+c4rxS8lGER35EC9EzNpSX3+EqqaS139NJ8mzAMs9Quq+lrTbK8THmoweT6HCvLKZ1WQrtlMtDDj2Z10rshq+1Z0l/n5lbbtXtmNZvLF0YB9UaZyWFod4TH9p2UwtAAKiuheoFLRtfPJo4ECh0ogjjEpSnzzzyLbbcyBCUb5GDSrGDVayMT0sRSGazy2MMXuXjJMjmsqFf9ogpjnBf+2slh2WtdDfTWYgBrW8gcguciJolBRHPDm7aCzaGSZYJcjAr9aHmlA8JcRDPRTJ9ddGEAzQ6PAu7X3/Yq1gL27vWaduAwzzQ7XBJLeOnMvIT5uD8zR8SbRJMYrAvYfMM4edVlcdnSXG76djAr2FSUM70p3D1SJn3f790Kau3t6WUI1hhvBaoBtQY89Y1TXJyHcs03bmidFVRUJvRQEYaaINBorX1zQ6uJCnW210f7qD9NLmsUMcZRKITMzguPPHSBsKgYH3JUByoUi3HWcNIr7PT6DP86CriWAdy3CNKjiDnSrmHd5hqTN29XncUmYaAI4pgw8sOllQ4oVAqcO9dmcT5RBk2rKw+8HBNCvtP8UWQX+ktzLLU68lgcwcWT086iswlLq0sXVRCQLC0zvGU9k2Mwt2Bpr3Tpdkyv+iVOnPQZub2HrPLgLksJ7WqcYa0QxwGVSoGxIcXyguXxh85RHh1BifMspEARBIog0IRh4Gf2B4HfGxRogqj33A+vtqZLb0pobzikSQ3VwRqPfeMSl+Yc40NQKWkGhit9sMoHQb0iD/3v71msntB7hJi+BaAHAxtMItz0ruuhtg5aFwkLRcIwRIchQRT4fRqFPC8+PyMKwuUOrQszfAOAlzhM+jsGEO59wH/PwrK6D61Ynl6Whbk2URysnZ5IEAbYVpOwNMD1twxjkw7LSwnLS+2MILJaE7C9KmHPb/byZeek38TJmn6CbC5ptVGmXlHkK/Dkg8dYTPMUKzm/FSwICaKQMA4Iot7zkCCO0FGEDiOCKAKlsGlymZm22RCoQilmegH1yMMXCQuKsYZQrZUp5KMMuvXFGZu6rAXd9mob3gpkwylcllmsxUBU1leYdlLqQ1W23rUDu2QlpE2YzxOEmeIGAblCxHJLc/rwlCuVUB0jj33uPGd27Xrpw6K+cwQp07iZBfeVuZbqmFSiCyfnJS4X/Xq0zMz2bp9pNpm8YSsbxh0zc4bWUos0WUOT7vt/WVMKdmuYu6t+tI+t2owjX4wZqOcZGVJMnWvz1DenqI4No5QQ5TKBZ7cojMLsERHF/rkOAqS3R3hNvR28K6oOVnnsG1MyPWcZG1LUKpqh0cqaodE+Tlhbwu69Dz9zSGXxpfSHSYNDqWwliTa4luPm979RRbU7sM3TkCuicxFBPvKvX2vKjQrHjizRmu+K0ppmWz6bFWhe/fkAu/HDCv/TcxxfbspDxQLq3NFLzoUFojj0i5FCvzApyIVIa5FocB23vWFEpe0uSwsJK4sdFGoVsOkXhzJiiF3DoO2zYcnm8a3m1UqESrXIYEWRK8LTDxxRndwAxVKOIA4J44ggjtbc/pAg0gRxgI5CJWIRZ/pg1FoIt1iKmVsJefSRC8R9zL9MsZTzt7+P73NZlN+vc2Surb9XuLd4iOz245AkZWTTOFe/5+9j2ik6WEEVGqg4j45z6FxMVAhJowrPP3ZK4phoscnK+Ut85uUw/9/1gIie5s0syX+3olm4tMLF8y1KAzXPbM18cJj5WWl3mLztRrnxGsXsvKW10iLppmvM7ipBklVuRL9Q4uwqfduarHiU8QyKpRyDAzG1muLk4Xl54cAC1fERtNL92x7lIsJcRJiPCfI5dC7n5wJak3Xgrk73QGmccdSGajzy4BSzc46RBtTKmoGBCib1aKFchl+saS7puateB5T0Mhrrha/8cMkoJ+QQbrnnFwjiu4TkMERVP2EtyqFyfmtaPDjAsaNNLh69ZKtlpVpd+eJnznF2z06Cl2NW4HelALv3+47U5w7zuelFzudCwqNPnZCgUPIRbBT6nX1hQJTPEybL6MZGXveOjRSilOVly/JCu0+X8iPc1jxc1rhpXD8FzPoJfHVsTUNHEGpK5QKNqm/YfearBzG1deQKAWEhIirmCIt5dD6HyudR+YLfVGJS75/7k8MzUEagWI6ZXlI89ug58iXF5JBQrZUoFEOf9/cBqjUUN/tXGk3/hi3kKG8FdKCJbMKWN7yPkVt+mTQ5DeEKKixn29NiVJRDRzEUBnn6a0eII3THaOYW5f8C2MvLc75bHyK77iL80hxLS033p/mCUpeOXbIXzrcoNSr+Dcax97X5EJ2PUKZD9YY7eeubi2pmNqW53KHdStGKVQi3VxhKZBXHT12/dNrbzIFj1WWklnIpz3AtICopjjxzmlPHu+QmJtC5PLpYRuWLkC+hciVUGHlCqTg/RDqL2slGw4q1NMYGefzhS1yadTTqimpFMzBY7reW9wNV11s9e/nEkcsE31tBlu0pBgijlDhXU1s+/HEsgpJnUJKNwMm2iFgVEdTrHD+0yNnnT9haXQULTffU7x9mvwhq78u0Wu67DyIy/3PqEr97aYluGBB8+6GjElQaxJEmyMX+EedQ+TJKutjKBra/441ct8Vy8ZJhZamFSV3fpHpyySqAsvZP21/r1lvSrLIL5VPCciVPvQqdLjxz3zPQ2ILKFZBcCfJlVK6MRHlI24hNsxGypj9eXmVmu1zNMb0c8cQj5ykUFZODjko5T6EQYrp2FbhaEzSure330li3dmZQFmU45wjzwLLjmrs/KnF9XLnO5xV2iqwZ0M9GDHLoOI8NhnjiM48TR+CsUrPz8v8B3L07Xr7dAd+1AuwGt2cnwR8c4ujcsvxpXNDB+Rcu2uPHmpSG6n45YqGAKpSgUIHCIEqamA3v4Z0fukrVKsL8bMLC7Mqaxs1eDu36o9z6t8ld3ssnWSoo+MUM5UqBsQGFKiqOPPo8l87lCYfGkKiIxGXIVTI6uR8g7WyaFX/8B+83gFsqIwM89LXTzGSR/0BVUa+X+5aop6RrASthdbrIWsi3p1hK+4yBADozXYZvvoXJt/wwpv2Y6O4jorrJmsmiGieKoD7IC4+cYOqFU7bR0OH0ojz7nw7w6V270C/HgMiXbgGAA3t92PTCOf7FzKJ0CnmCb37hKenmx4irBciX/SNXgXwdFdWR4pjkb/55ufsjdZZajqXlLs2VDgpWg6jeB8mazRxyeT9ff9BUVmAqFGPqtTzVimJxOeXI156A+g0QFyHfQFziu5esH+LkMsjXF138oMdyrcDsSsy3HjtPkFeM1h2lcpFSOfbFqzXLJXtLJWTtFpF+pS8L9pSgdDZ+Wgmm2aU0NMmtP/njmE5HqaX7oZOCafbHzolzBLmI1rzi6T/7CtW6IjWoM5fk14G016L3PaEAu8Ht3Ynee4wXp+flD/J5HSycnbNPfPUkemwLEsaQr/nRcfEAEg+jRJFU3sjwG39Svfe9oZq65Gi3OqysdPv19FUenfR797wSrGnoWPvI3kilWmSkDt1IcfQbD9CaGSSobUDEQHcx+4Ct3xyK6xeHtPYFoerYGA/df4alRcfwgKJSUjTq5cuxib9S11/LVei9vqwbrod1KONEuW6KqApv/aWdhNEWmLnPt9JlrW3YpKdV6HyDx//0flbmFmyloqMz07Lvvx7ic6/EWtmXDCQc2OtJMM9fZPfUgsxWajr49hcedOeO54mGJnFhBXKDEA9CUAeKaHuCpHGb3PC+9/HWO4vq1HlHkiR01rRu9bdtZHyBXp6erWT5a8sdjTUUSxHVakS+oJm9sMyZR7+BjieR1hlIW1kXccsvnbCpb25xFmtSCrUcU/OK5x8/AznFxKCjUi2QywW+WJNlLGbNcIk+vNvfMbxmC5lYDzE7wXRTOu08b/+Vj1KZuBNz9j5UZ8Y3CmTNNNgEl7QJywWOfeMwh/c9IY0hrWYWxZw4Lb+kfC3mZT8vOZjYD7L9IMG/fITlbXVWhmvqbmusmT1xUV/77g+jY4UEDdAVUHlQKcpOoZLT2MJ6Nm9I1MrUJQ4d6VIu+upa0NsvKGtQNJE+NUX1aNBKZWVe398XxRoRRbvZ5tKiomjOcPWOHySq5NCFQXR1kqCxgWhognBwmPzgIIVGg3y1Sm18hL/45AEOH1yi3tCMD8LwSB2tVdbE0utd7C2Yyub99YpBazo0fXwiWBG6nYSkFfG+X/sIo9t/gPTY/ejWSVA5PwBqteOKKB+zvBjwtf/wSaIoscWCip495v6P//Q8f7xnJ8Hugy//UumXy5+oPTvR9+xF/tmdPHjNuuAtC3M2vf2HfjR488/8DGn3LEpXgRbKXEKSRb9Fs7uIhDHhwmH1hf/+rDzz9AKb10fEUUwuDr0PzfoLFbJa1JcsC9AQaIXW4vfxBgHOCqdPTfP8sZTrRqG+biupLpKLXdY6rrDOkJpEOWckSX0jSaudcu7EDOfn4IbNwshwnomJBiY1qzOG1kT7IJeNme939yqPUIpytFc6iCvyvl/9IBO3vJP06CPo1jHQFURng7CDCFQIWqGq43zlP3yBqQOH7fBYEB064Q785n3y+t/aSfeevTh4+XcHhi/Tz5EDexEF7sQFfnq47p5oDIW5F770pzKx/Y1q01tvJ+0cRdl5JF1AdZeQ7jKqu4LqNkmLo/KBn7iFQukAjzw0zaZJ70fjKOiRYbK5fD2roPytzyxAjwMg4ojyAZVqgcFKyoEzmvTIiyiBOFytI2WDyaRjIc2wtNT6T6NRU5SLinqtuNq9rFA2Wx+6euPpV/e0WrM4MtttuDTbJczX+eC9H2Ho6ter9NA+Ua1TSFD2+45l1fs6MURDozz+6Uc4/+xhGV0XMDMv7rkT8j9cgNZeb6m/txdH7gfZs5Pg1x/m0nV1vbhuiLsLRWVmDjysx258J6XGAm75PCptQXfZK0Gnhe20SedmSVSJa+8YoRyLevKpRaV0ovJRtnK9T/JQfbvVq/UrnT1X2YQNpYjjANNuEwSOIB9QrSlyZU2hrImLinxZUSgpKnVFva6o1RQDDZgYVAxVhVKlwNBgkbTXn2DxY+bXdPWuJXX2GEcuY/fMX0wY2jzJh3f/KPWx7STPfRnVPge64HcY9wgr4vmU0UCDgw+f4tuffYjBscAGTuJHDrhf/b+eZe+uuwh/54svv+l/2RUAYO9BjxD+60fk8VuG2b55Qt8krpMuHf2WHrv1vYScQ5oLqLSFdFq4Toe0Y0hTS3d2nlYrUFvvmGTThjzPfXuZhYWmKuT9ywxDbw38Hqqe+df9hw4VKtAohHwhJDUOTMpABSpFKOeFckGoFqFSgFpZUS0IpQKUC1AtKnI5v7hqfLSSTTVZRf2ENVnJmnhEa88IsiJ02gnz04Zt77yBD/zaPUSuQufZL/kMRBd8t3Lm1pTSOCtEjQonDy3w2Ce+TrmqTLVI/Pgh2fOvvsGv7LqL8OXM+V/JGGDVF4BiF+q63ZR+4YfUt269Nrym2UzToatvDW780Z3opWdwzTau28F0fK9d2k0wqcO0u+hcgdFrR5VLuvzFpw5z+JmLjA8paQwUCIKQKNRr+H2+6qgjQOu+WwgC0FqRJKYfQ6zprFjTi+cDO8m6ktPUm3OtNGm6dpJ4Vr3rrRnLlkopFFYcSTdlZiZRpWqZd/zkm+S6d72F5NQ0yalveWUNcyjtBa8Dn3oKiqhR5ezJDvt+72vEsbHDAzp65oh76n/6gtwpu+io3atjtb8vLECGDcAO1J/vpzuk2Dfe4EdGR4Pi0sXzbuXSjBq5fjssnSPtpL75MzG+mSPxSxWTVoeFs4tElSq3vXODGh4qcuzICrPTy+RiP8tHa432XEm/YS7IAkGl0BqCQKG0Is4FxLmAfC4glw+I45A4DggjTRAGhKEmDLQvYClFoHWWUmak1DWI3uruYOl39KbGMD/bYWHecf2brlUf/tUfYOLaa1l+9nnMhWchiP1o+yyMVV67cFaIaxXOnmyy7/f3E2hjhwd19OIZOf+Z/fKeU11m5AHU/ldY+K+IAgDs3+9dwX/4FlMjgTw9OcSP1wciNXP8vMxfWlaj123FrczT7RgPq6a+zNsjWTrnWLwwx8pch6tu2ahu27FJJS7g1ItLtOaXiWNHlPPxQRDrTOB4pdDaE2n1qm/uYQv9G50xkExvVGy62pBq1uD8fczfbwlCaYUTITWGubk207OG4fXD3P2zd6k3fvSNmPk2i888jrRn0FHRJ6yZ2+oJX6yQb5Q5faLFvj98GE3ihgbD8PSULH7pcfe++6Z4YedOgt85+PJsBXtNFABg/yncrrsI/82jvLg5pw7Xy9xTrgRy4cUpLp1fURPbNyHtFp22yTpxLp+GAUo6y201f2YOpQO233UV296wRXVcQZ0/tURrdgHlOkQRGb8vIAggjLS3Br39kz1l6E3qzPYV9IZT4peL+zx/zeROexlDyHcuNVspMzMd5ucNAxOD/MCP3867/8FbKJfLXHryedqnDmcuKYeSXlCaBbHKz3UpDFQ5cmiBB/77I4SBsQMDQXj+knTuf9x98M9O8+grHfS9agqwVgl+40F5bkPkzjXKfChX0O7C8Xk5/eKcmty+nkgMnWY2z3cNnVqJoMNQKS00ZxaZPzVLoVzg+h3b1PVvu4mgPqqW51KWLsyRLi+hZAUdCmGkCcOMBq57sBHZTcwYRYgfwi1gE8EY39Hkzb7K9j85jLW0Wwmzs21mZxMsAVtumOC9P34b7/jYG6jUKpx7+jizB5+HtI3O51FaZxiFp6Mr5ecQaA2FRpWnHj3Po5/+Frmc2EYjiKZmpb3/afehTxzn669G0PeKB4F/09l3F+Hb92N+6Q7+/s1b1B/FOeXmZpwr1ov6rR/cTqOkmJ9ZvqyXnmwRlw+cNBknjHyxyMDWjVS2XgeFMS6dS9XFZ47IwtHnSGePEjJPLg9xWREV8qBjnIpxorFOY433wWkqpInDJL6dPEksadfQbjuaLUPScXQTS66QY2xTXV1326RcfdN6SvUa8xcXmDpyjs7sNFEEcSlPHIeEYbBKQg0DdKhBIF+IkHyRh+87ytHHjlGua9OoEJ+9xMKjz7iP/NEx9r0Wwn/VFACg9wZ//lY+dtW4+m/1iiosr7hU0MFtO7ZyzbV1lmaX6XYtQbi6LRzlU60gyLh8GgLliPMRxZF1qrzxVhh7vcBGVmYSmudO0j7zbezCIdzyYZL2RdLuEu22od1xJIkiSRXdrtBNBGMVRpTP0MKIXCFPdajC6IY645uHGFlfp1QusrzQYerYFHMnL2DbK8S5gKjgB2FGkV8AFeUiT0CNPeFUa0W5XmJuUdj/2eeYPjFDbUibepn42DnOff1b7gc/f56nXyvhv6oKsFYJfuxq3nbDRrV3uKZGVtouabcJr75xlDveug5lU5pLHX/rs1enFehQe45hpInjkCjvo/gogrBUQg1sJhy4GSo34beMDinT7WKaU6QrR6S9cJxu8yzd9hRJdwFJO2hlUYEiLsaUyxGFSpF8zmcESavL0vQy82cvsXh+mvbCEhohzHuyaRj1eI+Z8OMAHfqxuFprCqWYXKXEC8/P8tiXDmG7idSGAlsKJX7xrDzx6cfkY48vcvK1FP6rrgBrleADG7jqpvV8arKh7nBapc0Vp2uNvLrtzs2s31Cmtezp40GoPegTaMIshQvjkDgfEcURYSEmyEWoOIQ4QqIc5OqQG0BHI2hdBnJZJmbBrfj6u2lDdwmbtEiaTbpLS7Tnl1mZmac5t0hnqYntpl4BtRalAiRQymcbGes58koZ5/xr0tr/vTJQotXVPP61Exx//gL5IrZa1oEo9NGz8ge/8YD8U6C1cyfB3r2vXsD3PaEAAGveePEXX8e/2zCkfjqXU3TaLklTwq3bhrn5TesolwLayx2cZDz/KMvdc54zH0UBYT7KCJ8lyBUhKiBh5IsrkvoppkkT2svQamFbCWnHgzdJJyHtGpKO8XOBUktqHNb2xsgpnBHEOD+ZNevR9AFmpgBxQBB4K1CuF1FxniMHZ3nu0VO0VxKpVLUt5YjnlmkfOev+l//4NP9RKfh1efk2gH/PZgH/387Bg8gu0A8qksfO8ZfrCxzNBdzZKKuqjpSZnWpy6si0ck4xsr5BuVbokyyCMPDKEPpmjyCOUFHcp1NLEPhdPmiwfia1soIygrKCMwrb6zwSlfXfa7/wCb+LUFxvF2RvmDRKNEopTbCmCiWIZyVX8sSlPOfPt3n4Kyc4/PQFdGBtqax1pAlPT8uT3zwkH/mDw57UsfeAr53wPXCC1+oXZx+A2rOT4P+1j2fpsLcYq8lizI2VktbiXDp1ZkmdPzmj0Jr6aI1StUAUR15UgSLIReg4hjjvFSDMo3TohS94lo1N/BzjpIMk6epouzXj5TzfL6Ohr+nrk946Ga1QaLRHjZUTv+OnVMmRKxWYmk745kPnePab5+i0uq5Y0pKPVTSzJJ3j5+Sf/6tH+KmDi5zZdRfhz3/xtTX53xMu4P+HS+Ant/ORzSPqNyYG2BbGCmslcVZ0rRbrddePsfGG9QyN1YnCjHoRBH6RZK7kFzkFYVaac55pkzah24R2G9tJSDt+5o/pePg5TQxplgL6+UIuKwL10Ek/z0+hiCItcTFScTEmMYoL55qcenGeuZkWQYQrFLSEmmilLcwsyeefP87/9qVLPPu9ZPK/JxUAYBfoe3eB2o3LYoOfnRxUvzI5pCbjnMIJKWJVvhDowfWDTFy3gaHN6yg0Guhc0W8Q7VGFnF9MTdqFpIV0mki34xWgm2YKsFqDSDqGpNurS7i+BVDQrxkQaJJUMTfb4fy5JtMXl2k3rQQRrpBXKghU2EmE2SW+eXpKPv6pE/wl+E2rrxSZ4++UAvxN1uA6GPzoW/XPjA/zj8eH9KZKRYPGau1snNe6VC/r+vgwjQ0bKYxuIqyvQ+UKIF2wTVR3GTpL0F723IN2l7TbUwLjh0L23UG2p8BzzbAWOm3D4lLC3EyX6akmc7NtOh0rClwcI2Goo1Cjml1hfoVvnJ2X3/7UEfYCTnah79390qZ3/D9SAXqvK6OY9fxl9dfezI+tn9A/MT4SvnHdWEhcDgniyOZibeO8VqVqQRfrQyqsjaAKDZyO/bSPrPdPbIp0sxGwSYpJ0uz2p3RaKe1mQnOpQ3MxZWmxy+Jil8XFDq0Vi3W4IETCEAkCHcUBylphvkWr1Zb7phb53U++yFd7xacf/uHXPr37fleA/uvbdRfBWqDk52/jzms2BTvHx+P3T4znt6xfX6A6WCAq5gnjyOgwcs4JnZWWbi+3VXOpS6tlVKttaS9ZWk0/jy/tWrpdR7eTDbNMRNKsWQj86CClUYFWgVZKe7YPNLt0W10eXWrKnx+f5r590xzLeAbqnnvQ3y+C/35RgMsswsf+DCurnrTwy28MX3/T9bkfGJ/Mv214tHDd5LpyY2i4RBBpkk7CylKXpYUmK4sdu7LYlfZyKq2Wpdu2kiSi0lRIDMqKUtaijVNKk7F/xTOCVtoirYRTza481Wpz//lFvv7l8xzuxy670Ad3o/by/SX47zcFuCxG2LkTPvaxy5SBG2D0Y+8Nbly3oXzbwFB8Uz4Krg4DN+5sOmhTW8RYX/hJ/Lj1TtcPZuym0O5AOyU1hoXUyFQn5XRqeKHTlWenl3nmMyc5wpqhzCKoe3cQsB/3Cvr473r+799pBVj72nfuRP/cNtSOe7F/hfnVO6W7GwxuXcdQWGIgCIKKEymmxmkn2nZTl3QSVnAsLHaZO3KCmYMw/zd98Ht2Ehy4hHqFhX7FAny3R0Dt3Yke3obasX2nsHOPU1rJd3qHlAL36+jeLKRM4ML3aBp3RQH+/wWRnqTa33v4VwcrHxxB2AvbQHavClm4cq6cK+fKuXKunCvnyrlyrpwr58q5cq6cK+fKuXKunCvnyrlyrpwr58q5cq6cK+fK+b4+/zeFBKSMV+PkLAAAAABJRU5ErkJggg=='
# Keep actual server-uploaded item sprites separate from the decorative Unicode
# approximations. The shop uses only this map, so it never substitutes 🍒/🧪 etc.
SHOP_ITEM_EMOJI = {}
try:
    with open(ITEM_EMOJI_FILE, 'r', encoding='utf-8') as _emoji_file:
        _saved_item_emojis = json.load(_emoji_file)
    if isinstance(_saved_item_emojis, dict):
        _saved_item_emojis = {str(k): str(v) for k, v in _saved_item_emojis.items() if not str(k).endswith('-berry')}
        SHOP_ITEM_EMOJI.update(_saved_item_emojis)
        ITEM_EMOJI.update(_saved_item_emojis)
        try:
            with open(ITEM_EMOJI_FILE, 'w', encoding='utf-8') as _clean_emoji_file:
                json.dump(_saved_item_emojis, _clean_emoji_file, ensure_ascii=False, indent=2)
        except OSError:
            pass
except (OSError, ValueError, TypeError):
    pass

def item_emoji(item):
    # Prefer the same uploaded custom sprite used by !shop; keep Unicode only as a fallback.
    return SHOP_ITEM_EMOJI.get(item) or ITEM_EMOJI.get(item, '🎒')
SHOP_ALIASES = {}
for _pid, (_key, _label, _cost, _desc, _short) in SHOP_ITEMS.items():
    for _alias in (_key, _label, _short, str(_pid)):
        SHOP_ALIASES[re.sub(r'[^a-z0-9]', '', _alias.lower())] = _pid

# Extra player-friendly aliases for all TMs accepted by !giveitem.
# Numeric IDs and catalog shortforms (ftm52 / ctm53 / ectm54) also work.
SHOP_ALIASES.update({
    'fasttm': 52,
    'ftm': 52,
    'fasttechnicalmachine': 52,
    'chargedtm': 53,
    'ctm': 53,
    'chargedtechnicalmachine': 53,
    'elitechargedtm': 54,
    'elitectm': 54,
    'ectm': 54,
    'elitechargedtechnicalmachine': 54,
})

def resolve_shop_product(value):
    cleaned = re.sub(r'[^a-z0-9]', '', str(value).lower())
    return SHOP_ALIASES.get(cleaned)
TYPE_CHART = {
'normal':{'rock':.5,'ghost':0,'steel':.5}, 'fire':{'fire':.5,'water':.5,'grass':2,'ice':2,'bug':2,'rock':.5,'dragon':.5,'steel':2},
'water':{'fire':2,'water':.5,'grass':.5,'ground':2,'rock':2,'dragon':.5}, 'electric':{'water':2,'electric':.5,'grass':.5,'ground':0,'flying':2,'dragon':.5},
'grass':{'fire':.5,'water':2,'grass':.5,'poison':.5,'ground':2,'flying':.5,'bug':.5,'rock':2,'dragon':.5,'steel':.5},
'ice':{'fire':.5,'water':.5,'grass':2,'ice':.5,'ground':2,'flying':2,'dragon':2,'steel':.5},
'fighting':{'normal':2,'ice':2,'rock':2,'dark':2,'steel':2,'poison':.5,'flying':.5,'psychic':.5,'bug':.5,'fairy':.5,'ghost':0},
'poison':{'grass':2,'poison':.5,'ground':.5,'rock':.5,'ghost':.5,'steel':0,'fairy':2}, 'ground':{'fire':2,'electric':2,'grass':.5,'poison':2,'flying':0,'bug':.5,'rock':2,'steel':2},
'flying':{'electric':.5,'grass':2,'fighting':2,'bug':2,'rock':.5,'steel':.5}, 'psychic':{'fighting':2,'poison':2,'psychic':.5,'steel':.5,'dark':0},
'bug':{'fire':.5,'grass':2,'fighting':.5,'poison':.5,'flying':.5,'psychic':2,'ghost':.5,'dark':2,'steel':.5,'fairy':.5},
'rock':{'fire':2,'ice':2,'fighting':.5,'ground':.5,'flying':2,'bug':2,'steel':.5}, 'ghost':{'normal':0,'psychic':2,'ghost':2,'dark':.5},
'dragon':{'dragon':2,'steel':.5,'fairy':0}, 'dark':{'fighting':.5,'psychic':2,'ghost':2,'dark':.5,'fairy':.5},
'steel':{'fire':.5,'water':.5,'electric':.5,'ice':2,'rock':2,'steel':.5,'fairy':2}, 'fairy':{'fire':.5,'fighting':2,'poison':.5,'dragon':2,'dark':2,'steel':.5}}


@contextmanager
def db():
    """Open a short-lived, consistently configured SQLite connection.

    WAL allows readers while a writer is active. Keep transactions short, wait
    briefly for normal contention, and always close the connection. SQLite still
    permits only one writer at a time, so only one bot process should use this
    database file at once.
    """
    _db_started = time.monotonic()
    conn = sqlite3.connect(
        DB,
        timeout=5.0,
        isolation_level='DEFERRED',
        cached_statements=256,
    )
    try:
        conn.execute('PRAGMA busy_timeout=5000')
        conn.execute('PRAGMA foreign_keys=ON')
        conn.execute('PRAGMA synchronous=NORMAL')
        conn.execute('PRAGMA temp_store=MEMORY')
        yield conn
        if conn.in_transaction:
            conn.commit()
    except BaseException:
        if conn.in_transaction:
            conn.rollback()
        raise
    finally:
        conn.close()
        _db_elapsed = time.monotonic() - _db_started
        if _db_elapsed >= 0.75:
            print(f'[SLOW DATABASE] operation={_db_elapsed:.2f}s database={os.path.basename(DB)}')


def pv_battle_cooldown_remaining(uid, battle_type='npc', now=None):
    """Return cooldown for this battle type only; NPC, PvP, legendary and raid cooldowns are independent."""
    now = int(time.time()) if now is None else int(now)
    battle_type = str(battle_type or 'npc').lower()
    with db() as c:
        c.execute('CREATE TABLE IF NOT EXISTS pv_battle_type_cooldowns(user_id INTEGER NOT NULL, battle_type TEXT NOT NULL, last_battle INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,battle_type))')
        c.execute('INSERT OR IGNORE INTO pv_battle_type_cooldowns(user_id,battle_type,last_battle) VALUES(?,?,0)', (uid,battle_type))
        last = c.execute('SELECT last_battle FROM pv_battle_type_cooldowns WHERE user_id=? AND battle_type=?', (uid,battle_type)).fetchone()[0]
    return max(0, 60 - (now - last))

def pv_start_battle_cooldown(uid, battle_type='npc', now=None):
    now = int(time.time()) if now is None else int(now)
    battle_type = str(battle_type or 'npc').lower()
    with db() as c:
        c.execute('CREATE TABLE IF NOT EXISTS pv_battle_type_cooldowns(user_id INTEGER NOT NULL, battle_type TEXT NOT NULL, last_battle INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,battle_type))')
        c.execute('INSERT INTO pv_battle_type_cooldowns(user_id,battle_type,last_battle) VALUES(?,?,?) ON CONFLICT(user_id,battle_type) DO UPDATE SET last_battle=excluded.last_battle', (uid,battle_type,now))

def pv_candy_quest_progress(uid, kind, amount=1):
    # Track Candy Trail objectives by Indian Standard Time (Asia/Kolkata) calendar day.
    day = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%Y-%m-%d')
    column = {'catch':'catches', 'win':'wins', 'fish':'fish'}.get(kind)
    if not column: return
    with db() as c:
        c.execute('INSERT OR IGNORE INTO pv_candy_quests(user_id,day_key) VALUES(?,?)', (uid, day))
        c.execute(f'UPDATE pv_candy_quests SET {column}=MIN({column}+?,?) WHERE user_id=? AND day_key=?', (max(0,int(amount)), {'catches':5,'wins':3,'fish':3}[column], uid, day))

def setup():
    # Fail safely if deployment moved the bot but not its persistent database.
    # SQLite otherwise creates a brand-new empty file, making every trainer look
    # as though they need to run !start again. Set POKEMON_DB_PATH to the stable
    # absolute path of the existing database on the hosting service.
    if not os.path.isfile(DB) and not ALLOW_NEW_DATABASE:
        raise RuntimeError(
            f'Persistent Pokémon database not found at: {DB}. '
            'The host may have started the bot in a fresh deployment directory. '
            'Set POKEMON_DB_PATH to the absolute path of the existing database on the persistent volume '
            '(or POKEMON_DATA_DIR to that persistent directory). Do not enable POKEMON_ALLOW_NEW_DATABASE '
            'unless this is a deliberate first-time setup.'
        )
    if not os.path.isfile(DB):
        os.makedirs(os.path.dirname(DB) or '.', exist_ok=True)
    else:
        _backup_database_before_migrations()
    print(f'[DATABASE] Selected SQLite file: {DB}')
    # Configure WAL once at startup. Explicitly close this connection; sqlite3's
    # connection context manager commits/rolls back but does not close it.
    _conn = None
    try:
        _conn = sqlite3.connect(DB, timeout=5.0)
        _conn.execute('PRAGMA busy_timeout=5000')
        _conn.execute('PRAGMA journal_mode=WAL')
        _conn.execute('PRAGMA synchronous=NORMAL')
        _conn.execute('PRAGMA wal_autocheckpoint=1000')
    except sqlite3.Error as _db_error:
        print(f'[DATABASE WARNING] Could not enable WAL mode: {_db_error}')
    finally:
        if _conn is not None:
            _conn.close()
    with db() as c:
        c.execute('CREATE TABLE IF NOT EXISTS players(user_id INTEGER PRIMARY KEY, coins INTEGER DEFAULT 500, xp INTEGER DEFAULT 0, level INTEGER DEFAULT 1, daily INTEGER DEFAULT 0, daily_streak INTEGER DEFAULT 0, started INTEGER DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS game_logs(log_id INTEGER PRIMARY KEY AUTOINCREMENT, created_at TEXT NOT NULL, category TEXT NOT NULL, user_id INTEGER, guild_id INTEGER, command TEXT NOT NULL, details TEXT NOT NULL)')
        c.execute("CREATE TABLE IF NOT EXISTS pv_events(id INTEGER PRIMARY KEY CHECK(id=1), event_type TEXT NOT NULL, title TEXT NOT NULL, description TEXT NOT NULL, goal INTEGER NOT NULL, progress INTEGER NOT NULL DEFAULT 0, starts_at INTEGER NOT NULL, ends_at INTEGER NOT NULL, status TEXT NOT NULL DEFAULT 'active', announcement_channel INTEGER, rewards_claimed INTEGER NOT NULL DEFAULT 0)")
        c.execute('CREATE TABLE IF NOT EXISTS pv_event_images(event_type TEXT PRIMARY KEY, image_url TEXT NOT NULL, updated_by INTEGER NOT NULL, updated_at INTEGER NOT NULL)')
        c.execute('CREATE TABLE IF NOT EXISTS pv_event_users(event_id INTEGER NOT NULL, user_id INTEGER NOT NULL, points INTEGER NOT NULL DEFAULT 0, joined INTEGER NOT NULL DEFAULT 0, claimed INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(event_id,user_id))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_event_history(archive_id INTEGER PRIMARY KEY AUTOINCREMENT, event_id INTEGER NOT NULL, event_type TEXT NOT NULL, title TEXT NOT NULL, description TEXT NOT NULL, goal INTEGER NOT NULL, progress INTEGER NOT NULL, starts_at INTEGER NOT NULL, ends_at INTEGER NOT NULL, status TEXT NOT NULL)')
        event_cols=[r[1] for r in c.execute('PRAGMA table_info(pv_events)').fetchall()]
        if 'paused_at' not in event_cols: c.execute('ALTER TABLE pv_events ADD COLUMN paused_at INTEGER')
        c.execute('CREATE TABLE IF NOT EXISTS pv_mission_progress(user_id INTEGER NOT NULL, period TEXT NOT NULL, mission_key TEXT NOT NULL, progress INTEGER NOT NULL DEFAULT 0, claimed INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,period,mission_key))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_mission_points(user_id INTEGER PRIMARY KEY, points INTEGER NOT NULL DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS pv_mp_reward_claims(user_id INTEGER NOT NULL, tier INTEGER NOT NULL, claimed_at INTEGER NOT NULL, PRIMARY KEY(user_id,tier))')
        # Weekly MP reward progress and claims roll over automatically every Monday 00:00 IST (UTC+05:30).
        c.execute('CREATE TABLE IF NOT EXISTS pv_mp_weekly_points(user_id INTEGER NOT NULL, week_key TEXT NOT NULL, points INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,week_key))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_mp_weekly_reward_claims(user_id INTEGER NOT NULL, week_key TEXT NOT NULL, tier INTEGER NOT NULL, claimed_at INTEGER NOT NULL, PRIMARY KEY(user_id,week_key,tier))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_event_badges(user_id INTEGER NOT NULL, event_type TEXT NOT NULL, badge_name TEXT NOT NULL, earned_at INTEGER NOT NULL, PRIMARY KEY(user_id,event_type,earned_at))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_event_wallets(user_id INTEGER PRIMARY KEY, tokens INTEGER NOT NULL DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS pv_event_shop_inventory(user_id INTEGER NOT NULL, item_key TEXT NOT NULL, quantity INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,item_key))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_fish_inventory(user_id INTEGER NOT NULL, fish_key TEXT NOT NULL, fish_name TEXT NOT NULL, rarity TEXT NOT NULL, sell_value INTEGER NOT NULL, amount INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,fish_key))')
        c.execute('CREATE TABLE IF NOT EXISTS pv_fishing_cooldowns(user_id INTEGER PRIMARY KEY, last_cast INTEGER NOT NULL DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS pv_battle_cooldowns(user_id INTEGER PRIMARY KEY, last_battle INTEGER NOT NULL DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS pv_candy_quests(user_id INTEGER NOT NULL, day_key TEXT NOT NULL, catches INTEGER NOT NULL DEFAULT 0, wins INTEGER NOT NULL DEFAULT 0, fish INTEGER NOT NULL DEFAULT 0, claimed INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,day_key))')
        c.execute("CREATE TABLE IF NOT EXISTS bot_bans(user_id INTEGER PRIMARY KEY, reason TEXT NOT NULL DEFAULT 'Violation of game rules', banned_by INTEGER NOT NULL, banned_at INTEGER NOT NULL)")
        c.execute('CREATE TABLE IF NOT EXISTS nick_freezes(guild_id INTEGER NOT NULL, user_id INTEGER NOT NULL, freezer_id INTEGER NOT NULL, original_nick TEXT, locked_nick TEXT, PRIMARY KEY(guild_id,user_id))')
        freeze_cols=[r[1] for r in c.execute('PRAGMA table_info(nick_freezes)').fetchall()]
        if 'locked_nick' not in freeze_cols: c.execute('ALTER TABLE nick_freezes ADD COLUMN locked_nick TEXT')
        c.execute('UPDATE nick_freezes SET locked_nick=original_nick WHERE locked_nick IS NULL')
        cols=[r[1] for r in c.execute('PRAGMA table_info(players)').fetchall()]
        if 'daily_streak' not in cols: c.execute('ALTER TABLE players ADD COLUMN daily_streak INTEGER DEFAULT 0')
        if 'started' not in cols:
            c.execute('ALTER TABLE players ADD COLUMN started INTEGER DEFAULT 0')
            # Existing trainers were already playing before this feature existed.
            c.execute('UPDATE players SET started=1')
        c.execute('CREATE TABLE IF NOT EXISTS pokemon(instance_id INTEGER PRIMARY KEY AUTOINCREMENT,user_id INTEGER,dex_id INTEGER,name TEXT,level INTEGER DEFAULT 5,xp INTEGER DEFAULT 0,shiny INTEGER DEFAULT 0,nickname TEXT DEFAULT "",hp INTEGER DEFAULT 1,max_hp INTEGER DEFAULT 1,held_item TEXT DEFAULT "",status_condition TEXT DEFAULT "")')
        c.execute('CREATE TABLE IF NOT EXISTS pv_pokemon_storage(user_id INTEGER PRIMARY KEY, capacity INTEGER NOT NULL DEFAULT 50 CHECK(capacity BETWEEN 50 AND 200))')
        # Preserve existing collections during migration; existing owners get the
        # smallest 50-slot tier that can contain their current box, capped at 200.
        existing_storage_owners = c.execute('SELECT user_id,COUNT(*) FROM pokemon WHERE user_id IS NOT NULL AND user_id<>0 GROUP BY user_id').fetchall()
        for storage_uid, owned_count in existing_storage_owners:
            preserved_capacity = min(200, max(50, ((int(owned_count) + 49) // 50) * 50))
            c.execute('INSERT OR IGNORE INTO pv_pokemon_storage(user_id,capacity) VALUES(?,?)', (storage_uid,preserved_capacity))
        # Storage triggers are installed after all Pokémon columns are migrated below.
        c.execute("CREATE TABLE IF NOT EXISTS pokedex_entries(user_id INTEGER NOT NULL,dex_id INTEGER NOT NULL,name TEXT NOT NULL,shiny INTEGER NOT NULL DEFAULT 0,registered_at INTEGER DEFAULT 0,PRIMARY KEY(user_id,dex_id,shiny))")
        c.execute("CREATE TABLE IF NOT EXISTS radiant_pokedex_entries(user_id INTEGER NOT NULL,radiant_dex_id INTEGER NOT NULL,dex_id INTEGER NOT NULL,name TEXT NOT NULL,registered_at INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,radiant_dex_id),UNIQUE(user_id,dex_id))")
        pcols=[r[1] for r in c.execute('PRAGMA table_info(pokemon)').fetchall()]
        if 'held_item' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN held_item TEXT DEFAULT ""')
        if 'status_condition' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN status_condition TEXT DEFAULT ""')
        if 'radiant' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN radiant INTEGER NOT NULL DEFAULT 0')
        for iv_col in ('iv_hp','iv_attack','iv_defense','iv_sp_attack','iv_sp_defense','iv_speed'):
            if iv_col not in pcols:
                c.execute(f'ALTER TABLE pokemon ADD COLUMN {iv_col} INTEGER NOT NULL DEFAULT -1')
        # New global-spawn IV columns are nullable for compatibility with existing spawns.
        c.execute('CREATE TABLE IF NOT EXISTS global_encounter(id INTEGER PRIMARY KEY CHECK(id=1),dex_id INTEGER,name TEXT,shiny INTEGER DEFAULT 1,level INTEGER DEFAULT 5,spawned_by INTEGER)')
        global_cols=[r[1] for r in c.execute('PRAGMA table_info(global_encounter)').fetchall()]
        for iv_col in ('iv_hp','iv_attack','iv_defense','iv_sp_attack','iv_sp_defense','iv_speed'):
            if iv_col not in global_cols:
                c.execute(f'ALTER TABLE global_encounter ADD COLUMN {iv_col} INTEGER')

        # Radiant Dex IDs are permanent species IDs: R0001 is Bulbasaur, R0025 is Pikachu, etc.
        # Move legacy sequential IDs out of the way first to avoid UNIQUE/PRIMARY KEY collisions.
        c.execute('UPDATE radiant_pokedex_entries SET radiant_dex_id=radiant_dex_id+1000000')
        c.execute('UPDATE radiant_pokedex_entries SET radiant_dex_id=dex_id')
        # Backfill the separate Radiant Dex for Radiant Pokémon caught before this update.
        legacy_radiants=c.execute('SELECT DISTINCT user_id,dex_id,name FROM pokemon WHERE radiant=1 AND user_id IS NOT NULL ORDER BY user_id,instance_id').fetchall()
        for radiant_uid,radiant_species_id,radiant_name in legacy_radiants:
            assign_radiant_dex_id(c,int(radiant_uid),int(radiant_species_id),radiant_name)
        if 'fast_move' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN fast_move TEXT DEFAULT ""')
        if 'charged_move' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN charged_move TEXT DEFAULT ""')
        if 'box_id' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN box_id INTEGER')
        if 'unclaimed' not in pcols: c.execute('ALTER TABLE pokemon ADD COLUMN unclaimed INTEGER NOT NULL DEFAULT 0')
        # All newly awarded Shiny/Radiant Pokémon enter the separate Unclaimed
        # holding area automatically, regardless of which reward path inserted them.
        c.execute('DROP TRIGGER IF EXISTS pokemon_storage_limit_insert')
        c.execute('''CREATE TRIGGER pokemon_storage_limit_insert BEFORE INSERT ON pokemon
            WHEN NEW.user_id IS NOT NULL AND NEW.user_id<>0
                 AND COALESCE(NEW.shiny,0)=0 AND COALESCE(NEW.radiant,0)=0
            BEGIN
              SELECT CASE WHEN (SELECT COUNT(*) FROM pokemon WHERE user_id=NEW.user_id AND COALESCE(unclaimed,0)=0) >=
                COALESCE((SELECT capacity FROM pv_pokemon_storage WHERE user_id=NEW.user_id),50)
                THEN RAISE(ABORT,'POKEMON_STORAGE_FULL') END;
            END''')
        c.execute('DROP TRIGGER IF EXISTS pokemon_storage_limit_transfer')
        c.execute('''CREATE TRIGGER pokemon_storage_limit_transfer BEFORE UPDATE OF user_id ON pokemon
            WHEN NEW.user_id IS NOT NULL AND NEW.user_id<>0 AND NEW.user_id<>OLD.user_id
                 AND COALESCE(NEW.unclaimed,0)=0
            BEGIN
              SELECT CASE WHEN (SELECT COUNT(*) FROM pokemon WHERE user_id=NEW.user_id AND COALESCE(unclaimed,0)=0) >=
                COALESCE((SELECT capacity FROM pv_pokemon_storage WHERE user_id=NEW.user_id),50)
                THEN RAISE(ABORT,'POKEMON_STORAGE_FULL') END;
            END''')
        c.execute('DROP TRIGGER IF EXISTS pokemon_route_rare_to_unclaimed')
        c.execute('''CREATE TRIGGER pokemon_route_rare_to_unclaimed AFTER INSERT ON pokemon
            WHEN NEW.user_id IS NOT NULL AND NEW.user_id<>0
                 AND (COALESCE(NEW.shiny,0)=1 OR COALESCE(NEW.radiant,0)=1)
            BEGIN
              UPDATE pokemon SET unclaimed=1,box_id=NULL
                WHERE instance_id=NEW.instance_id;
              DELETE FROM pokemon
                WHERE instance_id=NEW.instance_id
                  AND (SELECT COUNT(*) FROM pokemon WHERE user_id=NEW.user_id AND unclaimed=1)>10;
            END''')
        iv_columns=('iv_hp','iv_attack','iv_defense','iv_sp_attack','iv_sp_defense','iv_speed')
        iv_schema_missing=any(col not in pcols for col in iv_columns)
        # The IV columns are added earlier in the migration; re-read the table info
        # so this guard can never try to add a column that already exists.
        pcols=[r[1] for r in c.execute('PRAGMA table_info(pokemon)').fetchall()]
        # Existing Pokémon receive one permanent IV roll; apply their HP IV to current max HP once.
        c.execute('''UPDATE pokemon SET
            iv_hp=CASE WHEN iv_hp<0 THEN abs(random())%32 ELSE iv_hp END,
            iv_attack=CASE WHEN iv_attack<0 THEN abs(random())%32 ELSE iv_attack END,
            iv_defense=CASE WHEN iv_defense<0 THEN abs(random())%32 ELSE iv_defense END,
            iv_sp_attack=CASE WHEN iv_sp_attack<0 THEN abs(random())%32 ELSE iv_sp_attack END,
            iv_sp_defense=CASE WHEN iv_sp_defense<0 THEN abs(random())%32 ELSE iv_sp_defense END,
            iv_speed=CASE WHEN iv_speed<0 THEN abs(random())%32 ELSE iv_speed END
            WHERE iv_hp<0 OR iv_attack<0 OR iv_defense<0 OR iv_sp_attack<0 OR iv_sp_defense<0 OR iv_speed<0''')
        if iv_schema_missing:
            c.execute('''UPDATE pokemon SET
                hp=CASE WHEN hp<=0 THEN 0 WHEN hp>=max_hp THEN max_hp+CAST(iv_hp*level/100 AS INTEGER)
                        ELSE MIN(max_hp+CAST(iv_hp*level/100 AS INTEGER),hp+CAST(iv_hp*level/100 AS INTEGER)) END,
                max_hp=max_hp+CAST(iv_hp*level/100 AS INTEGER)''')
        c.execute('''CREATE TRIGGER IF NOT EXISTS pokemon_roll_ivs_after_insert
            AFTER INSERT ON pokemon
            BEGIN
              UPDATE pokemon SET
                iv_hp=CASE WHEN NEW.iv_hp<0 THEN abs(random())%32 ELSE NEW.iv_hp END,
                iv_attack=CASE WHEN NEW.iv_attack<0 THEN abs(random())%32 ELSE NEW.iv_attack END,
                iv_defense=CASE WHEN NEW.iv_defense<0 THEN abs(random())%32 ELSE NEW.iv_defense END,
                iv_sp_attack=CASE WHEN NEW.iv_sp_attack<0 THEN abs(random())%32 ELSE NEW.iv_sp_attack END,
                iv_sp_defense=CASE WHEN NEW.iv_sp_defense<0 THEN abs(random())%32 ELSE NEW.iv_sp_defense END,
                iv_speed=CASE WHEN NEW.iv_speed<0 THEN abs(random())%32 ELSE NEW.iv_speed END
              WHERE instance_id=NEW.instance_id;
              UPDATE pokemon SET
                max_hp=max_hp + CAST(iv_hp*level/100 AS INTEGER),
                hp=CASE WHEN hp<=0 THEN 0 WHEN hp>=max_hp THEN max_hp + CAST(iv_hp*level/100 AS INTEGER)
                        ELSE MIN(max_hp + CAST(iv_hp*level/100 AS INTEGER), hp + CAST(iv_hp*level/100 AS INTEGER)) END
              WHERE instance_id=NEW.instance_id;
            END''')
        # Backfill stable, per-owner collection IDs. Listed Pokémon are unowned and receive an ID on return/purchase.
        c.execute('UPDATE pokemon SET box_id=NULL WHERE COALESCE(unclaimed,0)=1')
        owners=c.execute('SELECT DISTINCT user_id FROM pokemon WHERE user_id IS NOT NULL AND user_id<>0 AND COALESCE(unclaimed,0)=0').fetchall()
        for (owner_id,) in owners:
            existing={int(r[0]) for r in c.execute('SELECT box_id FROM pokemon WHERE user_id=? AND box_id IS NOT NULL AND COALESCE(unclaimed,0)=0',(owner_id,)).fetchall()}
            next_id=max(existing,default=0)+1
            missing=c.execute('SELECT instance_id FROM pokemon WHERE user_id=? AND box_id IS NULL AND COALESCE(unclaimed,0)=0 ORDER BY instance_id',(owner_id,)).fetchall()
            for (global_id,) in missing:
                while next_id in existing: next_id+=1
                c.execute('UPDATE pokemon SET box_id=? WHERE instance_id=?',(next_id,global_id)); existing.add(next_id); next_id+=1
        c.execute('CREATE UNIQUE INDEX IF NOT EXISTS idx_pokemon_owner_box_id ON pokemon(user_id,box_id) WHERE user_id IS NOT NULL AND user_id<>0 AND box_id IS NOT NULL')
        c.execute('CREATE TABLE IF NOT EXISTS hunt_counts(user_id INTEGER PRIMARY KEY, count INTEGER DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS boss_encounters(user_id INTEGER PRIMARY KEY,dex_id INTEGER,name TEXT,level INTEGER,shiny INTEGER DEFAULT 0)')
        c.execute('CREATE TABLE IF NOT EXISTS boss_party(user_id INTEGER,slot INTEGER,instance_id INTEGER,PRIMARY KEY(user_id,slot),UNIQUE(user_id,instance_id))')
        c.execute('CREATE TABLE IF NOT EXISTS raid_encounters(user_id INTEGER PRIMARY KEY,dex_id INTEGER,name TEXT,level INTEGER,shiny INTEGER DEFAULT 1)')
        c.execute('CREATE TABLE IF NOT EXISTS raid_party(user_id INTEGER,slot INTEGER,instance_id INTEGER,PRIMARY KEY(user_id,slot),UNIQUE(user_id,instance_id))')
        c.execute('UPDATE pokemon SET level=300 WHERE level>300')
        c.execute('CREATE TABLE IF NOT EXISTS team(user_id INTEGER,slot INTEGER,instance_id INTEGER,PRIMARY KEY(user_id,slot))')
        c.execute('DROP TRIGGER IF EXISTS team_block_unclaimed_pokemon')
        c.execute('''CREATE TRIGGER team_block_unclaimed_pokemon BEFORE INSERT ON team
            WHEN NOT EXISTS (SELECT 1 FROM pokemon WHERE instance_id=NEW.instance_id AND user_id=NEW.user_id AND COALESCE(unclaimed,0)=0)
            BEGIN SELECT RAISE(IGNORE); END''')
        c.execute('DROP TRIGGER IF EXISTS team_update_block_unclaimed_pokemon')
        c.execute('''CREATE TRIGGER team_update_block_unclaimed_pokemon BEFORE UPDATE OF instance_id ON team
            WHEN NOT EXISTS (SELECT 1 FROM pokemon WHERE instance_id=NEW.instance_id AND user_id=NEW.user_id AND COALESCE(unclaimed,0)=0)
            BEGIN SELECT RAISE(IGNORE); END''')
        c.execute('CREATE TABLE IF NOT EXISTS inventory(user_id INTEGER,item TEXT,amount INTEGER,PRIMARY KEY(user_id,item))')
        c.execute("DELETE FROM inventory WHERE item LIKE '%-berry'")
        c.execute("UPDATE pokemon SET held_item='' WHERE held_item LIKE '%-berry'")
        c.execute('CREATE TABLE IF NOT EXISTS encounters(user_id INTEGER PRIMARY KEY,dex_id INTEGER,name TEXT,shiny INTEGER DEFAULT 0,level INTEGER DEFAULT 5,hints_used INTEGER DEFAULT 0)')
        encounter_cols=[r[1] for r in c.execute('PRAGMA table_info(encounters)').fetchall()]
        if 'radiant' not in encounter_cols: c.execute('ALTER TABLE encounters ADD COLUMN radiant INTEGER NOT NULL DEFAULT 0')
        # One server-wide special encounter: the first correct guess claims it.
        c.execute('CREATE TABLE IF NOT EXISTS global_encounter(id INTEGER PRIMARY KEY CHECK(id=1),dex_id INTEGER,name TEXT,shiny INTEGER DEFAULT 1,level INTEGER DEFAULT 5,spawned_by INTEGER)')
        cols=[r[1] for r in c.execute('PRAGMA table_info(encounters)').fetchall()]
        if 'hints_used' not in cols: c.execute('ALTER TABLE encounters ADD COLUMN hints_used INTEGER DEFAULT 0')

def resolve_box_id(conn, uid, box_id):
    """Translate a trainer-visible collection ID into the internal global instance_id."""
    if box_id is None: return None
    row=conn.execute('SELECT instance_id FROM pokemon WHERE user_id=? AND box_id=?',(uid,int(box_id))).fetchone()
    return int(row[0]) if row else None

def get_box_id(conn, uid, instance_id):
    row=conn.execute('SELECT box_id FROM pokemon WHERE user_id=? AND instance_id=?',(uid,instance_id)).fetchone()
    return int(row[0]) if row and row[0] is not None else None

def assign_radiant_dex_id(conn, uid, dex_id, name):
    """Register a species with its permanent Radiant Dex ID (R + National Dex number)."""
    if not uid or not dex_id:
        return None
    stable_id = int(dex_id)
    row = conn.execute('SELECT radiant_dex_id FROM radiant_pokedex_entries WHERE user_id=? AND dex_id=?', (uid, stable_id)).fetchone()
    if row:
        if int(row[0]) != stable_id:
            conn.execute('UPDATE radiant_pokedex_entries SET radiant_dex_id=? WHERE user_id=? AND dex_id=?', (stable_id, uid, stable_id))
        return stable_id
    conn.execute('INSERT INTO radiant_pokedex_entries(user_id,radiant_dex_id,dex_id,name,registered_at) VALUES(?,?,?,?,?)', (uid,stable_id,stable_id,str(name),int(time.time())))
    return stable_id

def get_radiant_dex_id(conn, uid, dex_id):
    row = conn.execute('SELECT radiant_dex_id FROM radiant_pokedex_entries WHERE user_id=? AND dex_id=?', (uid,int(dex_id))).fetchone()
    return int(row[0]) if row else None

def assign_box_id(conn, uid, instance_id):
    if uid is None or int(uid)==0: return None
    exists=conn.execute('SELECT unclaimed FROM pokemon WHERE instance_id=? AND user_id=?',(instance_id,uid)).fetchone()
    if not exists or bool(exists[0]): return None
    current=get_box_id(conn,uid,instance_id)
    if current is not None: return current
    row=conn.execute('SELECT COALESCE(MAX(box_id),0)+1 FROM pokemon WHERE user_id=? AND COALESCE(unclaimed,0)=0',(uid,)).fetchone()
    new_id=int(row[0] or 1)
    conn.execute('UPDATE pokemon SET box_id=? WHERE instance_id=? AND user_id=? AND COALESCE(unclaimed,0)=0',(new_id,instance_id,uid))
    return new_id

POKEMON_STORAGE_BASE = 50
POKEMON_STORAGE_STEP = 50
POKEMON_STORAGE_MAX = 200

def pokemon_storage_status(conn, uid):
    """Return (owned_count, capacity), defaulting new trainers to 50 slots."""
    owned = int(conn.execute('SELECT COUNT(*) FROM pokemon WHERE user_id=? AND COALESCE(unclaimed,0)=0', (uid,)).fetchone()[0] or 0)
    row = conn.execute('SELECT capacity FROM pv_pokemon_storage WHERE user_id=?', (uid,)).fetchone()
    capacity = int(row[0]) if row else POKEMON_STORAGE_BASE
    return owned, min(POKEMON_STORAGE_MAX, max(POKEMON_STORAGE_BASE, capacity))

def pokemon_storage_status_for_user(uid):
    with db() as conn:
        return pokemon_storage_status(conn, uid)

def pokemon_storage_full_message(owned, capacity):
    return (f'📦 **Your Pokémon Storage is full ({owned}/{capacity}).**\n'
            f'Buy `Pokémon Storage` with `!shop buy pst55` to add **50 spaces** (up to **200 Pokémon**), '
            'or release/trade a Pokémon before claiming another.')

def pokemon_storage_has_room(conn, uid):
    owned, capacity = pokemon_storage_status(conn, uid)
    return owned < capacity

def transfer_pokemon_owner(conn, instance_id, old_uid, new_uid):
    """Transfer a Pokémon, routing incoming Shiny/Radiant variants to Unclaimed."""
    pokemon_row = conn.execute(
        'SELECT shiny,radiant FROM pokemon WHERE instance_id=? AND user_id=?',
        (instance_id, old_uid)
    ).fetchone()
    if not pokemon_row:
        return None
    is_rare = bool(pokemon_row[0] or pokemon_row[1])
    for table in ('team', 'boss_party', 'raid_party'):
        conn.execute(f'DELETE FROM {table} WHERE instance_id=?', (instance_id,))

    # Player-to-player or market-to-player transfers of rare variants use one of
    # the recipient's ten Unclaimed slots. If all ten are occupied, the Pokémon
    # is deleted as requested rather than bypassing the cap.
    if new_uid and int(new_uid) != 0 and is_rare:
        unclaimed_count = int(conn.execute(
            'SELECT COUNT(*) FROM pokemon WHERE user_id=? AND unclaimed=1', (new_uid,)
        ).fetchone()[0] or 0)
        if unclaimed_count >= 10:
            conn.execute('DELETE FROM pokemon WHERE instance_id=? AND user_id=?', (instance_id,old_uid))
            if old_uid and int(old_uid) != 0:
                compact_box_ids(conn, int(old_uid))
            return None
        cur = conn.execute(
            'UPDATE pokemon SET user_id=?,unclaimed=1,box_id=NULL WHERE instance_id=? AND user_id=?',
            (new_uid,instance_id,old_uid)
        )
        if cur.rowcount and old_uid and int(old_uid) != 0:
            compact_box_ids(conn, int(old_uid))
        return f'U{instance_id}' if cur.rowcount else None

    if new_uid and int(new_uid) != 0:
        row = conn.execute(
            'SELECT COALESCE(MAX(box_id),0)+1 FROM pokemon WHERE user_id=? AND COALESCE(unclaimed,0)=0',
            (new_uid,)
        ).fetchone()
        new_box_id = int(row[0] or 1)
    else:
        new_box_id = None
    cur = conn.execute(
        'UPDATE pokemon SET user_id=?,box_id=?,unclaimed=0 WHERE instance_id=? AND user_id=?',
        (new_uid, new_box_id, instance_id, old_uid)
    )
    if cur.rowcount:
        if old_uid and int(old_uid) != 0:
            compact_box_ids(conn, int(old_uid))
        if new_uid and int(new_uid) != 0:
            compact_box_ids(conn, int(new_uid))
            new_box_id = get_box_id(conn, int(new_uid), instance_id)
    return new_box_id


def compact_box_ids(conn, uid):
    """Renumber a trainer's visible box IDs contiguously from 1 after collection changes.

    Internal instance_id values are never changed; battle teams and other internal
    references therefore remain stable while !box / !info / !ta show 1, 2, 3, ... .
    """
    rows=conn.execute(
        'SELECT instance_id FROM pokemon WHERE user_id=? AND COALESCE(unclaimed,0)=0 ORDER BY box_id IS NULL, box_id, instance_id',
        (uid,)
    ).fetchall()
    if not rows:
        return
    # Move to unique temporary negative IDs first so the partial unique index cannot
    # collide when IDs shift (for example 2 -> 1 while old ID 1 still exists).
    for (instance_id,) in rows:
        conn.execute(
            'UPDATE pokemon SET box_id=? WHERE instance_id=? AND user_id=?',
            (-int(instance_id), int(instance_id), uid)
        )
    for new_box_id, (instance_id,) in enumerate(rows, start=1):
        conn.execute(
            'UPDATE pokemon SET box_id=? WHERE instance_id=? AND user_id=?',
            (new_box_id, int(instance_id), uid)
        )

def ensure_player(uid):
    with db() as c:
        c.execute('INSERT OR IGNORE INTO players(user_id) VALUES(?)',(uid,))
        c.execute("DELETE FROM inventory WHERE user_id=? AND item IN ('pokeball','greatball','ultraball','masterball')", (uid,))
def get_player(uid):
    ensure_player(uid)
    with db() as c: return c.execute('SELECT coins,xp,level,daily,daily_streak FROM players WHERE user_id=?',(uid,)).fetchone()
def add_progress(uid,coins=0,xp=0):
    """Atomically add VantaCoins/XP without losing concurrent rewards."""
    coins=int(coins); xp=int(xp)
    with db() as c:
        c.execute('BEGIN IMMEDIATE')
        c.execute('INSERT OR IGNORE INTO players(user_id) VALUES(?)',(uid,))
        row=c.execute('SELECT coins,xp,level FROM players WHERE user_id=?',(uid,)).fetchone()
        coins0,xp0,level=(int(row[0] or 0),int(row[1] or 0),max(1,int(row[2] or 1)))
        xp0+=xp
        while xp0>=level*100:
            xp0-=level*100
            level+=1
        c.execute('UPDATE players SET coins=?,xp=?,level=? WHERE user_id=?',(coins0+coins,xp0,level,uid))
    return level

GAMEPLAY_REWARD_ITEMS = (
    # Regular gameplay drops only. Elite Charged TMs are reserved for explicit
    # guaranteed/event/shop rewards and are never selected by random reward rolls.
    ('rare-candy', 4), ('potion', 4), ('super-potion', 3),
    ('raid-pass', 2), ('fast-tm', 2), ('charged-tm', 2),
)

def grant_game_reward(uid, xp=0, guaranteed_items=None, rolls=1):
    """Grant gameplay prizes as useful supplies/upgrade materials instead of routine coins."""
    add_progress(uid, xp=int(xp))
    granted=[]
    for item,qty in (guaranteed_items or {}).items():
        qty=int(qty)
        if qty>0:
            change_item(uid,item,qty); granted.append(f'{qty} × {item.replace("-", " ").title()}')
    for _ in range(max(0,int(rolls))):
        item=random.choices([x[0] for x in GAMEPLAY_REWARD_ITEMS],weights=[x[1] for x in GAMEPLAY_REWARD_ITEMS],k=1)[0]
        qty=2 if item in {'potion','rare-candy'} and random.random()<0.25 else 1
        change_item(uid,item,qty); granted.append(f'{qty} × {item.replace("-", " ").title()}')
    return ' + '.join(granted) if granted else 'XP'

def grant_battle_reward(uid, xp=0):
    """Grant battle XP on every victory and one random item on the first five wins per IST day."""
    # XP is never silently withheld: only the random item drop has a daily cap.
    add_progress(uid, xp=int(xp))
    day_key = datetime.now(timezone(timedelta(hours=5, minutes=30))).date().isoformat()
    with db() as c:
        c.execute('CREATE TABLE IF NOT EXISTS pv_battle_daily_prizes(user_id INTEGER NOT NULL, day_key TEXT NOT NULL, prizes INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,day_key))')
        c.execute('BEGIN IMMEDIATE')
        row = c.execute('SELECT prizes FROM pv_battle_daily_prizes WHERE user_id=? AND day_key=?', (uid, day_key)).fetchone()
        used = int(row[0]) if row else 0
        if used >= 5:
            return None
        c.execute('INSERT INTO pv_battle_daily_prizes(user_id,day_key,prizes) VALUES(?,?,1) ON CONFLICT(user_id,day_key) DO UPDATE SET prizes=prizes+1', (uid, day_key))
    if random.random() < 0.20:
        item = 'fast-tm' if random.random() < 0.90 else 'charged-tm'
    else:
        item = random.choices(['potion','super-potion','hyper-potion','max-potion','full-restore'], weights=[35,30,20,10,5], k=1)[0]
    change_item(uid, item, 1)
    return item.replace('-', ' ').title()

def inventory_amount(uid,item):
    ensure_player(uid)
    with db() as c:
        r=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(uid,item)).fetchone(); return r[0] if r else 0
def change_item(uid,item,delta):
    """Change an inventory stack atomically and reject spending below zero."""
    delta = int(delta)
    with db() as c:
        # Acquire the SQLite write lock before reading the current stack. This
        # prevents two simultaneous rewards/purchases from racing each other.
        c.execute('BEGIN IMMEDIATE')
        c.execute('INSERT OR IGNORE INTO inventory(user_id,item,amount) VALUES(?,?,0)', (uid, item))
        row = c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?', (uid, item)).fetchone()
        current = int(row[0]) if row else 0
        if current + delta < 0:
            raise ValueError(f'Insufficient inventory quantity for {item}: have {current}, need {-delta}')
        c.execute('UPDATE inventory SET amount=amount+? WHERE user_id=? AND item=?', (delta, uid, item))
        return current + delta

async def api_get(path):
    global SESSION
    if path in API_CACHE: return API_CACHE[path]
    if SESSION is None: SESSION=aiohttp.ClientSession()
    async with SESSION.get(API+path,timeout=aiohttp.ClientTimeout(total=25)) as r:
        if r.status!=200: raise RuntimeError(f'PokéAPI HTTP {r.status}')
        d=await r.json(); API_CACHE[path]=d; return d
async def load_pokemon_list():
    global POKEMON_LIST
    POKEMON_LIST=(await api_get('/pokemon-species?limit=10000&offset=0'))['results']
async def pokemon_data(x):
    """Fetch battle-ready Pokémon data, with a species fallback for old/stale DB IDs.

    Older database versions may store a Pokédex species ID that does not map
    directly to a /pokemon/{id} record (or a species/form name). If the direct
    endpoint returns 404, resolve the species' default variety instead.
    """
    key = str(x).strip().lower()
    try:
        return await api_get(f'/pokemon/{key}')
    except RuntimeError as exc:
        if 'HTTP 404' not in str(exc):
            raise
    species = await api_get(f'/pokemon-species/{key}')
    varieties = species.get('varieties') or []
    chosen = next((v.get('pokemon', {}).get('name') for v in varieties if v.get('is_default')), None)
    if not chosen and varieties:
        chosen = varieties[0].get('pokemon', {}).get('name')
    if not chosen:
        raise RuntimeError(f'PokéAPI has no Pokémon variety for species {key!r}')
    return await api_get(f'/pokemon/{chosen}')

async def move_data(x): return await api_get(f'/move/{x}')
def display_name(d): return d['name'].replace('-',' ').title()
def type_text(d): return ' / '.join(x['type']['name'].title() for x in d['types'])

def stats(d): return {x['stat']['name']:x['base_stat'] for x in d['stats']}
def sprite(d, shiny=False):
    s=d.get('sprites',{}) or {}
    other=s.get('other',{}) or {}
    art=other.get('official-artwork',{}) or {}
    if shiny:
        # Prefer an actual shiny asset. Official Artwork does not expose
        # front_shiny consistently, so check HOME and the regular sprite too.
        home=other.get('home',{}) or {}
        shiny_url=(art.get('front_shiny') or home.get('front_shiny') or s.get('front_shiny'))
        if shiny_url:
            return shiny_url
        # PokeAPI's canonical shiny sprite path is available even when the
        # API's nested sprite payload omits front_shiny.
        pokemon_id=d.get('id')
        if pokemon_id:
            return f'https://raw.githubusercontent.com/PokeAPI/sprites/master/sprites/pokemon/shiny/{int(pokemon_id)}.png'
        # Never silently show normal artwork for a Shiny Pokémon.
        return None
    return art.get('front_default') or s.get('front_default')

_RADIANT_ASSET_CACHE = {}
_RADIANT_ARCHIVE_INDEX = None

async def radiant_sprite_file(d, require_archive=False):
    """Load a pre-rendered RadiantDex image from the artwork ZIP.

    The ZIP already contains the purple artwork, so Pillow is not needed:
    Discord can accept the original PNG/WebP bytes directly.
    """
    pokemon_id = d.get('id')
    pokemon_name = str(d.get('name', 'pokemon')).strip().lower()
    safe_asset_name = re.sub(r'[^a-zA-Z0-9-]+', '-', pokemon_name).strip('-') or 'pokemon'

    # IMPORTANT: the Radiant artwork archive contains alternate purple artwork
    # for many species. Never search that archive for ordinary Pokémon. Only
    # callers that explicitly identify a Radiant-owned Pokémon may set
    # require_archive=True; all other calls use the normal PokéAPI artwork.
    if not require_archive:
        sprites = d.get('sprites') or {}
        other = sprites.get('other') or {}
        official = other.get('official-artwork') or {}
        home = other.get('home') or {}
        candidates = list(dict.fromkeys(
            url for url in (
                official.get('front_default'),
                home.get('front_default'),
                sprites.get('front_default')
            ) if url
        ))
        timeout = aiohttp.ClientTimeout(total=25)
        async with aiohttp.ClientSession(timeout=timeout) as session:
            for url in candidates:
                try:
                    async with session.get(url) as response:
                        if response.status != 200:
                            continue
                        image_bytes = await response.read()
                        if not image_bytes:
                            continue
                        extension = '.webp' if '.webp' in url.lower() else '.png'
                        filename = f'{safe_asset_name}{extension}'
                        return discord.File(io.BytesIO(image_bytes), filename=filename)
                except (aiohttp.ClientError, asyncio.TimeoutError):
                    continue
        return None

    def norm(value):
        return re.sub(r'[^a-z0-9]+', '-', str(value).lower()).strip('-')

    directories = list(dict.fromkeys((os.path.dirname(os.path.abspath(__file__)), os.getcwd())))
    archive_paths = []
    for directory in directories:
        try:
            for entry in os.listdir(directory):
                path = os.path.join(directory, entry)
                if os.path.isfile(path) and entry.lower().endswith('.zip') and 'radiant' in entry.lower() and 'artwork' in entry.lower():
                    archive_paths.append(path)
                elif os.path.isdir(path):
                    try:
                        for child in os.listdir(path):
                            nested = os.path.join(path, child)
                            if os.path.isfile(nested) and child.lower().endswith('.zip') and 'radiant' in child.lower() and 'artwork' in child.lower():
                                archive_paths.append(nested)
                    except OSError:
                        pass
        except OSError:
            pass
    archive_paths = list(dict.fromkeys(archive_paths))

    target_name = norm(pokemon_name)
    target_id = int(pokemon_id) if str(pokemon_id).isdigit() else None
    cache_key = f'{target_id or 0}_{target_name}'
    cached = _RADIANT_ASSET_CACHE.get(cache_key)
    if cached:
        return discord.File(io.BytesIO(cached[0]), filename=cached[1])

    matches = []
    for archive_path in archive_paths:
        try:
            with zipfile.ZipFile(archive_path, 'r') as archive:
                for member in archive.namelist():
                    match = re.match(r'^(\d+)_([a-z0-9._-]+)\.(webp|png)$', member.rsplit('/', 1)[-1], re.I)
                    if not match:
                        continue
                    file_id = int(match.group(1))
                    slug = norm(match.group(2))
                    if slug == target_name:
                        matches.append((0, 0 if target_id == file_id else 1, archive_path, member))
                    elif target_id is not None and file_id == target_id:
                        matches.append((1, 0, archive_path, member))
        except (OSError, zipfile.BadZipFile) as exc:
            print(f'RADIANTDEX: cannot read {archive_path}: {type(exc).__name__}: {exc}')

    if matches:
        matches.sort(key=lambda x: (x[0], x[1], x[2]))
        _, _, archive_path, member = matches[0]
        with zipfile.ZipFile(archive_path, 'r') as archive:
            image_bytes = archive.read(member)
        extension = os.path.splitext(member)[1].lower()
        filename = f'radiant-{safe_asset_name}{extension}'
        _RADIANT_ASSET_CACHE[cache_key] = (image_bytes, filename)
        print(f'RADIANTDEX: selected {member} from {archive_path}; uploaded original {extension} bytes as {filename}')
        return discord.File(io.BytesIO(image_bytes), filename=filename)

    if require_archive:
        raise FileNotFoundError(
            f'No RadiantDex image match for name={pokemon_name!r}, id={pokemon_id!r}; '
            f'searched archives={archive_paths or "NONE"}'
        )

    # Preserve the legacy PokéAPI artwork attachment behavior without converting it.
    sprites = d.get('sprites') or {}
    other = sprites.get('other') or {}
    official = other.get('official-artwork') or {}
    home = other.get('home') or {}
    candidates = list(dict.fromkeys(
        url for url in (
            official.get('front_default'),
            home.get('front_default'),
            sprites.get('front_default')
        ) if url
    ))
    if not candidates:
        return None

    timeout = aiohttp.ClientTimeout(total=25)
    async with aiohttp.ClientSession(timeout=timeout) as session:
        for url in candidates:
            try:
                async with session.get(url) as response:
                    if response.status != 200:
                        continue
                    image_bytes = await response.read()
                    if not image_bytes:
                        continue
                    # PokéAPI artwork is generally PNG; retain WebP when the URL says so.
                    extension = '.webp' if '.webp' in url.lower() else '.png'
                    filename = f'{safe_asset_name}{extension}'
                    return discord.File(io.BytesIO(image_bytes), filename=filename)
            except (aiohttp.ClientError, asyncio.TimeoutError):
                continue
    return None

def max_hp(d,lvl,iv_hp=0): return max(1,int((2*stats(d).get('hp',50)*lvl)/100+lvl+10)+int(max(0,min(31,int(iv_hp or 0)))*max(1,int(lvl))/100))
def hp_bar(current, maximum, width=12):
    maximum=max(1,maximum); filled=max(0,min(width,round(current/maximum*width)))
    return f'`{"▰"*filled}{"▱"*(width-filled)}` **{max(0,current)}/{maximum}**'
def effectiveness(mt,dt):
    z=1
    for t in dt:z*=TYPE_CHART.get(mt,{}).get(t,1)
    return z
LEGENDARY_NAMES = {
'mewtwo','mew','lugia','ho-oh','celebi','regirock','regice','registeel','latias','latios','kyogre','groudon','rayquaza','jirachi','deoxys','uxie','mesprit','azelf','dialga','palkia','giratina','heatran','regigigas','cresselia','phione','manaphy','darkrai','shaymin','arceus','victini','cobalion','terrakion','virizion','tornadus','thundurus','reshiram','zekrom','landorus','kyurem','keldeo','meloetta','genesect','xerneas','yveltal','zygarde','diancie','hoopa','volcanion','type-null','silvally','tapu-koko','tapu-lele','tapu-bulu','tapu-fini','cosmog','cosmoem','solgaleo','lunala','necrozma','magearna','marshadow','zeraora','melmetal','zacian','zamazenta','eternatus','kubfu','urshifu','regieleki','regidrago','glastrier','spectrier','calyrex','enamorus','wo-chien','chien-pao','ting-lu','chi-yu','koraidon','miraidon','okidogi','munkidori','fezandipiti','ogerpon','terapagos','pecharunt','nihilego','buzzwole','pheromosa','xurkitree','celesteela','kartana','guzzlord','poipole','naganadel','stakataka','blacephalon'}


# Discord can show authentic type-symbol artwork inline only as server custom emojis.
# These names are used when the matching type emojis have been uploaded to the server.
def move_type_display(guild, move):
    typename = (move.get('type') or {}).get('name', 'unknown').lower()
    if guild is not None:
        emoji = discord.utils.get(guild.emojis, name=f'type_{typename}')
        if emoji is None:
            emoji = discord.utils.get(guild.emojis, name=typename)
        if emoji is not None:
            return str(emoji)
    return f'[{typename.title()}]'

async def saved_move_details(row, guild):
    # Re-read by ID so this works for both compact !info rows and full database rows.
    with db() as c:
        full = c.execute('SELECT * FROM pokemon WHERE instance_id=?', (row[0],)).fetchone()
    if not full:
        raise ValueError('Pokémon row no longer exists')
    species = full[3]
    fast_name = full[12] if len(full) > 12 else ''
    charged_name = full[13] if len(full) > 13 else ''
    if not fast_name:
        fast_pool = await move_pool(species, True)
        fast_name = random.choice(fast_pool)['name']
    if not charged_name:
        charged_pool = await move_pool(species, False)
        charged_name = random.choice(charged_pool)['name']
    with db() as c:
        c.execute('UPDATE pokemon SET fast_move=?, charged_move=? WHERE instance_id=?', (fast_name, charged_name, full[0]))
    fast = await move_data(fast_name)
    charged = await move_data(charged_name)
    return (f"{move_type_display(guild, fast)} **{fast.get('name', fast_name).replace('-', ' ').title()}**",
            f"{move_type_display(guild, charged)} **{charged.get('name', charged_name).replace('-', ' ').title()}**")

async def random_pokemon():
    # Regular encounters never include legendary, mythical, or Ultra Beast species.
    if not POKEMON_LIST: await load_pokemon_list()
    candidates=[x for x in POKEMON_LIST if x['name'] not in LEGENDARY_NAMES]
    if not candidates: raise RuntimeError('No regular Pokémon available in the species list.')
    return await pokemon_data(random.choice(candidates)['name'])
async def get_moves(d,limit=4):
    names=[]
    healing_moves={'recover','roost','moonlight','synthesis','soft-boiled','slack-off','shore-up'}
    for m in d.get('moves',[]):
        lv=[v['level_learned_at'] for v in m['version_group_details'] if v['move_learn_method']['name']=='level-up']
        if lv:names.append((max(lv),m['move']['name']))
    names=[x[1] for x in sorted(names)[-20:]]; random.shuffle(names); out=[]
    for n in names:
        try:
            m=await move_data(n)
            if (m.get('power') and m.get('damage_class',{}).get('name')!='status') or n in healing_moves: out.append(m)
        except: pass
        if len(out)>=limit: break
    if not out: out=[await move_data('tackle')]
    return out

MOVE_POOL_CACHE = {}

async def move_pool(species, fast=True):
    # Cache each species' move pool to avoid rebuilding it on every battle turn.
    cache_key=(str(species).lower(), bool(fast))
    if cache_key in MOVE_POOL_CACHE:
        return [dict(m) for m in MOVE_POOL_CACHE[cache_key]]
    d = await pokemon_data(species)
    names=[]
    for entry in d.get('moves',[]):
        details=entry.get('version_group_details',[])
        if not any(x.get('move_learn_method',{}).get('name') in ('level-up','machine','egg') for x in details):
            continue
        names.append(entry['move']['name'])
    out=[]
    for name in dict.fromkeys(names):
        try:
            m=await move_data(name)
            if not m.get('power') or m.get('damage_class',{}).get('name')=='status': continue
            power=m.get('power') or 0
            if (power <= 60) == fast: out.append(m)
        except Exception: pass
    if not out:
        out=[await move_data('tackle' if fast else 'swift')]
    MOVE_POOL_CACHE[cache_key]=[dict(m) for m in out]
    return [dict(m) for m in out]

async def saved_battle_moves(row):
    species=row[2]
    # pokemon schema: fast_move is column 12 and charged_move is column 13.
    # Read the full row by instance ID so compact query rows are safe too.
    with db() as c:
        saved = c.execute('SELECT fast_move, charged_move FROM pokemon WHERE instance_id=?', (row[0],)).fetchone()
    fast_name = (saved[0] or '') if saved else ''
    charged_name = (saved[1] or '') if saved else ''
    if not fast_name:
        pool=await move_pool(species,True); fast=random.choice(pool)
        fast_name=fast['name']
    else: fast=await move_data(fast_name)
    if not charged_name:
        pool=await move_pool(species,False); charged=random.choice(pool)
        charged_name=charged['name']
    else: charged=await move_data(charged_name)
    with db() as c: c.execute('UPDATE pokemon SET fast_move=?,charged_move=? WHERE instance_id=?',(fast_name,charged_name,row[0]))
    fast=dict(fast); fast['_battle_kind']='fast'
    charged=dict(charged); charged['_battle_kind']='charged'
    # Fast attacks are intentionally weaker; Charged attacks hit much harder.
    fast['power']=max(10,int((fast.get('power') or 40)*0.55))
    charged['power']=max(50,int((charged.get('power') or 60)*1.8))
    return [fast,charged]

def pokemon_ivs(row):
    """Read IVs by column name, never by fragile SELECT * offsets."""
    if row is None:
        return {}
    names=('hp','attack','defense','special-attack','special-defense','speed')
    try:
        with db() as c:
            values=c.execute(
                'SELECT iv_hp,iv_attack,iv_defense,iv_sp_attack,iv_sp_defense,iv_speed FROM pokemon WHERE instance_id=?',
                (int(row[0]),)
            ).fetchone()
    except (IndexError, TypeError, ValueError, sqlite3.Error):
        values=None
    if not values:
        return {}
    result={}
    for name,value in zip(names,values):
        try:
            result[name]=max(0,min(31,int(value if value is not None else 0)))
        except (TypeError,ValueError):
            result[name]=0
    return result

def radiant_stat_profile(species):
    """Return the fixed six-stat Radiant profile for every National Dex species.

    Every Radiant stat is higher than its normal counterpart. Profiles are
    stored explicitly per National Dex ID (HP, Attack, Defense, Sp. Attack,
    Sp. Defense, Speed); no base-stat-total multiplier or runtime fallback
    formula is used. The same profile feeds Pokédex display and battle stats.
    """
    keys = ('hp','attack','defense','special-attack','special-defense','speed')
    radiant_profiles = {
        1: (1.15, 1.11, 1.08, 1.10, 1.08, 1.19),
        2: (1.07, 1.09, 1.07, 1.10, 1.19, 1.14),
        3: (1.10, 1.13, 1.07, 1.19, 1.09, 1.08),
        4: (1.08, 1.08, 1.14, 1.09, 1.19, 1.11),
        5: (1.11, 1.20, 1.07, 1.11, 1.09, 1.15),
        6: (1.08, 1.16, 1.05, 1.18, 1.05, 1.12),
        7: (1.07, 1.11, 1.11, 1.09, 1.19, 1.14),
        8: (1.11, 1.13, 1.09, 1.11, 1.18, 1.09),
        9: (1.14, 1.07, 1.10, 1.10, 1.19, 1.07),
        10: (1.11, 1.18, 1.07, 1.10, 1.14, 1.10),
        11: (1.19, 1.07, 1.07, 1.07, 1.13, 1.09),
        12: (1.13, 1.11, 1.08, 1.10, 1.08, 1.18),
        13: (1.13, 1.11, 1.07, 1.19, 1.07, 1.08),
        14: (1.08, 1.10, 1.07, 1.19, 1.11, 1.15),
        15: (1.10, 1.11, 1.11, 1.09, 1.19, 1.15),
        16: (1.11, 1.19, 1.13, 1.10, 1.10, 1.07),
        17: (1.20, 1.11, 1.11, 1.07, 1.11, 1.13),
        18: (1.11, 1.11, 1.18, 1.09, 1.13, 1.10),
        19: (1.11, 1.11, 1.08, 1.19, 1.08, 1.15),
        20: (1.07, 1.09, 1.11, 1.11, 1.14, 1.18),
        21: (1.15, 1.08, 1.09, 1.20, 1.09, 1.08),
        22: (1.19, 1.09, 1.07, 1.08, 1.13, 1.11),
        23: (1.08, 1.10, 1.20, 1.09, 1.14, 1.09),
        24: (1.13, 1.08, 1.09, 1.11, 1.20, 1.11),
        25: (1.05, 1.05, 1.05, 1.05, 1.05, 1.08),
        26: (1.07, 1.13, 1.19, 1.09, 1.11, 1.09),
        27: (1.09, 1.10, 1.10, 1.11, 1.15, 1.20),
        28: (1.11, 1.09, 1.11, 1.14, 1.08, 1.20),
        29: (1.10, 1.07, 1.15, 1.19, 1.11, 1.11),
        30: (1.10, 1.19, 1.07, 1.15, 1.08, 1.11),
        31: (1.20, 1.07, 1.09, 1.07, 1.14, 1.10),
        32: (1.08, 1.10, 1.19, 1.13, 1.09, 1.08),
        33: (1.11, 1.09, 1.09, 1.18, 1.09, 1.13),
        34: (1.10, 1.20, 1.08, 1.08, 1.07, 1.15),
        35: (1.07, 1.18, 1.07, 1.10, 1.14, 1.09),
        36: (1.11, 1.11, 1.07, 1.10, 1.14, 1.19),
        37: (1.09, 1.07, 1.07, 1.10, 1.13, 1.20),
        38: (1.13, 1.08, 1.07, 1.18, 1.11, 1.08),
        39: (1.11, 1.10, 1.13, 1.10, 1.20, 1.07),
        40: (1.10, 1.08, 1.14, 1.18, 1.09, 1.10),
        41: (1.11, 1.19, 1.08, 1.13, 1.08, 1.10),
        42: (1.13, 1.11, 1.11, 1.20, 1.08, 1.11),
        43: (1.07, 1.11, 1.09, 1.07, 1.19, 1.13),
        44: (1.08, 1.19, 1.07, 1.15, 1.08, 1.09),
        45: (1.09, 1.11, 1.11, 1.10, 1.13, 1.18),
        46: (1.07, 1.09, 1.15, 1.19, 1.11, 1.10),
        47: (1.08, 1.08, 1.20, 1.08, 1.11, 1.14),
        48: (1.11, 1.07, 1.15, 1.09, 1.20, 1.10),
        49: (1.19, 1.08, 1.11, 1.09, 1.07, 1.15),
        50: (1.14, 1.10, 1.11, 1.10, 1.20, 1.09),
        51: (1.19, 1.11, 1.07, 1.11, 1.09, 1.14),
        52: (1.14, 1.07, 1.18, 1.10, 1.10, 1.07),
        53: (1.09, 1.09, 1.08, 1.08, 1.18, 1.15),
        54: (1.14, 1.08, 1.11, 1.10, 1.18, 1.11),
        55: (1.13, 1.19, 1.08, 1.10, 1.09, 1.07),
        56: (1.15, 1.10, 1.18, 1.09, 1.07, 1.10),
        57: (1.08, 1.14, 1.11, 1.09, 1.20, 1.11),
        58: (1.07, 1.11, 1.20, 1.09, 1.15, 1.08),
        59: (1.18, 1.09, 1.10, 1.07, 1.09, 1.15),
        60: (1.15, 1.20, 1.10, 1.11, 1.10, 1.08),
        61: (1.11, 1.14, 1.07, 1.20, 1.09, 1.10),
        62: (1.08, 1.08, 1.08, 1.18, 1.07, 1.15),
        63: (1.07, 1.15, 1.11, 1.18, 1.08, 1.10),
        64: (1.18, 1.07, 1.10, 1.08, 1.15, 1.08),
        65: (1.11, 1.07, 1.19, 1.11, 1.08, 1.14),
        66: (1.08, 1.07, 1.15, 1.08, 1.20, 1.07),
        67: (1.09, 1.08, 1.13, 1.20, 1.09, 1.08),
        68: (1.09, 1.08, 1.19, 1.14, 1.07, 1.08),
        69: (1.11, 1.08, 1.19, 1.08, 1.14, 1.10),
        70: (1.07, 1.10, 1.09, 1.18, 1.13, 1.07),
        71: (1.09, 1.20, 1.13, 1.10, 1.09, 1.09),
        72: (1.09, 1.14, 1.20, 1.09, 1.07, 1.09),
        73: (1.18, 1.09, 1.14, 1.09, 1.10, 1.07),
        74: (1.11, 1.18, 1.09, 1.14, 1.11, 1.10),
        75: (1.09, 1.13, 1.10, 1.11, 1.11, 1.18),
        76: (1.20, 1.07, 1.09, 1.14, 1.10, 1.07),
        77: (1.07, 1.13, 1.10, 1.18, 1.08, 1.08),
        78: (1.20, 1.14, 1.08, 1.11, 1.09, 1.09),
        79: (1.20, 1.08, 1.10, 1.10, 1.11, 1.13),
        80: (1.15, 1.08, 1.10, 1.10, 1.08, 1.19),
        81: (1.14, 1.07, 1.20, 1.07, 1.08, 1.07),
        82: (1.11, 1.14, 1.18, 1.07, 1.07, 1.09),
        83: (1.09, 1.18, 1.14, 1.11, 1.11, 1.08),
        84: (1.13, 1.18, 1.07, 1.07, 1.09, 1.07),
        85: (1.07, 1.07, 1.07, 1.07, 1.14, 1.20),
        86: (1.19, 1.09, 1.13, 1.11, 1.11, 1.07),
        87: (1.08, 1.19, 1.10, 1.08, 1.08, 1.15),
        88: (1.10, 1.09, 1.13, 1.09, 1.18, 1.07),
        89: (1.11, 1.18, 1.11, 1.08, 1.08, 1.15),
        90: (1.11, 1.14, 1.09, 1.11, 1.09, 1.20),
        91: (1.07, 1.09, 1.08, 1.18, 1.14, 1.09),
        92: (1.08, 1.15, 1.20, 1.10, 1.11, 1.07),
        93: (1.10, 1.08, 1.15, 1.08, 1.18, 1.11),
        94: (1.05, 1.05, 1.05, 1.18, 1.05, 1.14),
        95: (1.08, 1.11, 1.09, 1.15, 1.18, 1.07),
        96: (1.14, 1.11, 1.11, 1.20, 1.08, 1.10),
        97: (1.13, 1.09, 1.19, 1.08, 1.10, 1.09),
        98: (1.19, 1.10, 1.07, 1.08, 1.08, 1.14),
        99: (1.20, 1.15, 1.10, 1.11, 1.09, 1.07),
        100: (1.18, 1.09, 1.13, 1.07, 1.10, 1.08),
        101: (1.18, 1.08, 1.08, 1.14, 1.10, 1.08),
        102: (1.11, 1.18, 1.07, 1.07, 1.15, 1.09),
        103: (1.10, 1.19, 1.10, 1.09, 1.08, 1.15),
        104: (1.09, 1.19, 1.09, 1.09, 1.10, 1.13),
        105: (1.09, 1.13, 1.10, 1.19, 1.09, 1.07),
        106: (1.20, 1.15, 1.09, 1.11, 1.07, 1.08),
        107: (1.09, 1.09, 1.20, 1.13, 1.11, 1.08),
        108: (1.09, 1.19, 1.15, 1.11, 1.09, 1.07),
        109: (1.09, 1.09, 1.10, 1.18, 1.11, 1.13),
        110: (1.08, 1.14, 1.20, 1.08, 1.08, 1.09),
        111: (1.07, 1.15, 1.07, 1.09, 1.20, 1.07),
        112: (1.10, 1.20, 1.08, 1.14, 1.08, 1.07),
        113: (1.19, 1.07, 1.10, 1.14, 1.09, 1.10),
        114: (1.07, 1.20, 1.10, 1.07, 1.11, 1.15),
        115: (1.11, 1.14, 1.10, 1.07, 1.20, 1.10),
        116: (1.13, 1.07, 1.11, 1.11, 1.19, 1.09),
        117: (1.11, 1.09, 1.18, 1.09, 1.14, 1.10),
        118: (1.10, 1.11, 1.11, 1.20, 1.14, 1.09),
        119: (1.07, 1.07, 1.07, 1.11, 1.15, 1.19),
        120: (1.09, 1.10, 1.19, 1.15, 1.08, 1.11),
        121: (1.10, 1.15, 1.07, 1.18, 1.10, 1.09),
        122: (1.10, 1.09, 1.09, 1.15, 1.10, 1.19),
        123: (1.08, 1.11, 1.11, 1.18, 1.08, 1.14),
        124: (1.08, 1.08, 1.08, 1.14, 1.19, 1.07),
        125: (1.09, 1.09, 1.11, 1.13, 1.19, 1.09),
        126: (1.08, 1.09, 1.18, 1.08, 1.13, 1.07),
        127: (1.11, 1.18, 1.08, 1.08, 1.13, 1.08),
        128: (1.13, 1.08, 1.08, 1.08, 1.18, 1.07),
        129: (1.05, 1.05, 1.05, 1.05, 1.05, 1.05),
        130: (1.08, 1.16, 1.05, 1.05, 1.05, 1.05),
        131: (1.13, 1.10, 1.09, 1.09, 1.18, 1.11),
        132: (1.08, 1.13, 1.08, 1.18, 1.07, 1.07),
        133: (1.10, 1.13, 1.11, 1.11, 1.20, 1.11),
        134: (1.11, 1.20, 1.08, 1.07, 1.08, 1.15),
        135: (1.07, 1.20, 1.13, 1.10, 1.11, 1.10),
        136: (1.09, 1.19, 1.14, 1.07, 1.09, 1.09),
        137: (1.11, 1.10, 1.11, 1.14, 1.20, 1.09),
        138: (1.07, 1.11, 1.11, 1.13, 1.18, 1.08),
        139: (1.10, 1.18, 1.09, 1.09, 1.13, 1.10),
        140: (1.07, 1.09, 1.13, 1.10, 1.20, 1.10),
        141: (1.11, 1.20, 1.08, 1.11, 1.08, 1.13),
        142: (1.09, 1.08, 1.19, 1.10, 1.15, 1.11),
        143: (1.07, 1.11, 1.11, 1.15, 1.11, 1.18),
        144: (1.19, 1.09, 1.07, 1.08, 1.10, 1.14),
        145: (1.07, 1.10, 1.07, 1.20, 1.13, 1.11),
        146: (1.10, 1.09, 1.08, 1.08, 1.14, 1.19),
        147: (1.08, 1.14, 1.19, 1.11, 1.11, 1.10),
        148: (1.10, 1.11, 1.11, 1.10, 1.18, 1.14),
        149: (1.12, 1.14, 1.05, 1.08, 1.10, 1.05),
        150: (1.10, 1.18, 1.08, 1.20, 1.12, 1.10),
        151: (1.05, 1.05, 1.05, 1.06, 1.05, 1.06),
        152: (1.18, 1.09, 1.07, 1.11, 1.11, 1.13),
        153: (1.09, 1.10, 1.10, 1.15, 1.09, 1.18),
        154: (1.09, 1.19, 1.15, 1.09, 1.07, 1.11),
        155: (1.11, 1.08, 1.18, 1.13, 1.07, 1.10),
        156: (1.07, 1.19, 1.09, 1.14, 1.09, 1.11),
        157: (1.10, 1.07, 1.11, 1.07, 1.19, 1.14),
        158: (1.07, 1.10, 1.10, 1.09, 1.19, 1.15),
        159: (1.20, 1.10, 1.11, 1.08, 1.07, 1.14),
        160: (1.07, 1.08, 1.19, 1.15, 1.09, 1.11),
        161: (1.08, 1.15, 1.09, 1.20, 1.10, 1.09),
        162: (1.09, 1.18, 1.11, 1.10, 1.08, 1.15),
        163: (1.19, 1.11, 1.09, 1.08, 1.07, 1.15),
        164: (1.07, 1.07, 1.20, 1.08, 1.09, 1.15),
        165: (1.08, 1.18, 1.09, 1.10, 1.13, 1.08),
        166: (1.08, 1.10, 1.08, 1.14, 1.10, 1.18),
        167: (1.09, 1.13, 1.19, 1.07, 1.10, 1.10),
        168: (1.14, 1.08, 1.19, 1.11, 1.09, 1.08),
        169: (1.09, 1.15, 1.07, 1.18, 1.10, 1.10),
        170: (1.11, 1.08, 1.19, 1.15, 1.07, 1.09),
        171: (1.11, 1.10, 1.09, 1.11, 1.15, 1.18),
        172: (1.11, 1.11, 1.18, 1.13, 1.11, 1.11),
        173: (1.09, 1.08, 1.10, 1.15, 1.10, 1.20),
        174: (1.08, 1.07, 1.09, 1.11, 1.15, 1.20),
        175: (1.15, 1.08, 1.10, 1.10, 1.10, 1.18),
        176: (1.08, 1.14, 1.08, 1.20, 1.10, 1.11),
        177: (1.15, 1.07, 1.20, 1.07, 1.07, 1.09),
        178: (1.10, 1.10, 1.09, 1.09, 1.13, 1.18),
        179: (1.20, 1.15, 1.07, 1.07, 1.08, 1.11),
        180: (1.09, 1.11, 1.20, 1.09, 1.14, 1.09),
        181: (1.10, 1.18, 1.15, 1.11, 1.08, 1.11),
        182: (1.19, 1.14, 1.10, 1.08, 1.11, 1.08),
        183: (1.09, 1.14, 1.08, 1.07, 1.20, 1.08),
        184: (1.08, 1.09, 1.19, 1.08, 1.08, 1.13),
        185: (1.09, 1.09, 1.11, 1.09, 1.13, 1.18),
        186: (1.14, 1.20, 1.08, 1.11, 1.09, 1.11),
        187: (1.08, 1.10, 1.11, 1.13, 1.08, 1.19),
        188: (1.13, 1.09, 1.09, 1.18, 1.11, 1.09),
        189: (1.11, 1.11, 1.19, 1.14, 1.08, 1.08),
        190: (1.07, 1.18, 1.09, 1.14, 1.09, 1.08),
        191: (1.11, 1.10, 1.09, 1.13, 1.18, 1.09),
        192: (1.15, 1.07, 1.18, 1.09, 1.09, 1.10),
        193: (1.09, 1.11, 1.11, 1.18, 1.13, 1.08),
        194: (1.19, 1.08, 1.14, 1.08, 1.11, 1.07),
        195: (1.07, 1.14, 1.19, 1.07, 1.10, 1.10),
        196: (1.08, 1.07, 1.19, 1.13, 1.10, 1.10),
        197: (1.11, 1.11, 1.07, 1.20, 1.14, 1.10),
        198: (1.07, 1.20, 1.11, 1.07, 1.15, 1.09),
        199: (1.11, 1.11, 1.08, 1.09, 1.18, 1.13),
        200: (1.19, 1.10, 1.08, 1.10, 1.13, 1.10),
        201: (1.11, 1.07, 1.08, 1.09, 1.18, 1.14),
        202: (1.07, 1.15, 1.07, 1.11, 1.18, 1.07),
        203: (1.15, 1.09, 1.08, 1.10, 1.19, 1.08),
        204: (1.09, 1.07, 1.07, 1.13, 1.18, 1.08),
        205: (1.07, 1.11, 1.08, 1.14, 1.10, 1.20),
        206: (1.09, 1.10, 1.14, 1.20, 1.07, 1.07),
        207: (1.13, 1.09, 1.07, 1.20, 1.09, 1.10),
        208: (1.09, 1.10, 1.18, 1.08, 1.08, 1.13),
        209: (1.14, 1.18, 1.08, 1.08, 1.08, 1.08),
        210: (1.07, 1.08, 1.13, 1.18, 1.11, 1.07),
        211: (1.08, 1.14, 1.11, 1.19, 1.07, 1.07),
        212: (1.07, 1.10, 1.10, 1.18, 1.13, 1.11),
        213: (1.15, 1.08, 1.19, 1.08, 1.07, 1.10),
        214: (1.10, 1.11, 1.09, 1.15, 1.18, 1.11),
        215: (1.11, 1.19, 1.14, 1.07, 1.10, 1.07),
        216: (1.11, 1.07, 1.19, 1.07, 1.08, 1.13),
        217: (1.07, 1.10, 1.11, 1.19, 1.07, 1.15),
        218: (1.07, 1.14, 1.19, 1.09, 1.08, 1.11),
        219: (1.14, 1.08, 1.11, 1.07, 1.08, 1.20),
        220: (1.09, 1.10, 1.20, 1.09, 1.07, 1.13),
        221: (1.14, 1.07, 1.08, 1.19, 1.09, 1.07),
        222: (1.18, 1.09, 1.07, 1.08, 1.13, 1.07),
        223: (1.10, 1.09, 1.18, 1.11, 1.14, 1.07),
        224: (1.08, 1.11, 1.10, 1.20, 1.13, 1.07),
        225: (1.11, 1.20, 1.09, 1.13, 1.11, 1.10),
        226: (1.20, 1.07, 1.09, 1.13, 1.10, 1.11),
        227: (1.14, 1.07, 1.08, 1.07, 1.11, 1.20),
        228: (1.09, 1.14, 1.19, 1.07, 1.08, 1.08),
        229: (1.14, 1.10, 1.08, 1.09, 1.10, 1.19),
        230: (1.14, 1.08, 1.19, 1.07, 1.11, 1.09),
        231: (1.09, 1.08, 1.13, 1.08, 1.11, 1.18),
        232: (1.08, 1.08, 1.11, 1.09, 1.14, 1.18),
        233: (1.09, 1.07, 1.20, 1.10, 1.07, 1.14),
        234: (1.18, 1.15, 1.09, 1.07, 1.11, 1.08),
        235: (1.10, 1.11, 1.14, 1.08, 1.08, 1.20),
        236: (1.10, 1.14, 1.10, 1.19, 1.10, 1.08),
        237: (1.15, 1.09, 1.11, 1.07, 1.11, 1.20),
        238: (1.07, 1.07, 1.07, 1.07, 1.18, 1.15),
        239: (1.13, 1.09, 1.09, 1.10, 1.09, 1.18),
        240: (1.07, 1.14, 1.20, 1.07, 1.07, 1.08),
        241: (1.10, 1.10, 1.19, 1.08, 1.13, 1.11),
        242: (1.08, 1.07, 1.18, 1.15, 1.11, 1.08),
        243: (1.10, 1.11, 1.11, 1.08, 1.19, 1.15),
        244: (1.10, 1.07, 1.13, 1.09, 1.20, 1.08),
        245: (1.10, 1.07, 1.14, 1.11, 1.09, 1.18),
        246: (1.09, 1.19, 1.07, 1.09, 1.11, 1.13),
        247: (1.20, 1.10, 1.08, 1.13, 1.07, 1.09),
        248: (1.10, 1.16, 1.12, 1.05, 1.05, 1.05),
        249: (1.08, 1.11, 1.14, 1.11, 1.18, 1.10),
        250: (1.08, 1.13, 1.11, 1.07, 1.19, 1.07),
        251: (1.07, 1.14, 1.11, 1.07, 1.10, 1.18),
        252: (1.11, 1.18, 1.15, 1.09, 1.08, 1.07),
        253: (1.11, 1.20, 1.07, 1.13, 1.09, 1.10),
        254: (1.19, 1.11, 1.13, 1.09, 1.11, 1.08),
        255: (1.09, 1.10, 1.11, 1.09, 1.13, 1.20),
        256: (1.13, 1.11, 1.11, 1.20, 1.08, 1.10),
        257: (1.11, 1.07, 1.08, 1.20, 1.15, 1.09),
        258: (1.08, 1.15, 1.07, 1.11, 1.09, 1.18),
        259: (1.08, 1.15, 1.11, 1.08, 1.18, 1.10),
        260: (1.11, 1.18, 1.13, 1.11, 1.08, 1.08),
        261: (1.11, 1.09, 1.15, 1.09, 1.08, 1.18),
        262: (1.09, 1.11, 1.10, 1.08, 1.13, 1.19),
        263: (1.07, 1.08, 1.10, 1.07, 1.20, 1.15),
        264: (1.07, 1.09, 1.18, 1.11, 1.11, 1.14),
        265: (1.10, 1.10, 1.15, 1.18, 1.10, 1.11),
        266: (1.11, 1.14, 1.11, 1.11, 1.09, 1.20),
        267: (1.20, 1.11, 1.08, 1.15, 1.10, 1.11),
        268: (1.08, 1.18, 1.11, 1.07, 1.15, 1.11),
        269: (1.09, 1.07, 1.08, 1.13, 1.07, 1.18),
        270: (1.10, 1.09, 1.10, 1.09, 1.18, 1.14),
        271: (1.10, 1.14, 1.11, 1.19, 1.08, 1.08),
        272: (1.14, 1.07, 1.10, 1.20, 1.11, 1.10),
        273: (1.08, 1.18, 1.15, 1.08, 1.11, 1.11),
        274: (1.08, 1.09, 1.10, 1.18, 1.15, 1.09),
        275: (1.11, 1.10, 1.11, 1.20, 1.11, 1.15),
        276: (1.09, 1.14, 1.09, 1.08, 1.09, 1.18),
        277: (1.11, 1.14, 1.18, 1.10, 1.10, 1.09),
        278: (1.07, 1.14, 1.08, 1.09, 1.19, 1.09),
        279: (1.09, 1.18, 1.08, 1.15, 1.07, 1.07),
        280: (1.13, 1.08, 1.10, 1.07, 1.18, 1.10),
        281: (1.08, 1.15, 1.11, 1.09, 1.08, 1.19),
        282: (1.19, 1.11, 1.11, 1.08, 1.13, 1.10),
        283: (1.14, 1.08, 1.18, 1.08, 1.07, 1.09),
        284: (1.14, 1.08, 1.08, 1.20, 1.08, 1.11),
        285: (1.11, 1.11, 1.13, 1.10, 1.08, 1.19),
        286: (1.15, 1.11, 1.07, 1.19, 1.11, 1.10),
        287: (1.10, 1.07, 1.08, 1.08, 1.13, 1.20),
        288: (1.08, 1.07, 1.10, 1.07, 1.15, 1.20),
        289: (1.10, 1.10, 1.09, 1.20, 1.10, 1.14),
        290: (1.10, 1.07, 1.09, 1.09, 1.18, 1.13),
        291: (1.20, 1.09, 1.13, 1.09, 1.08, 1.08),
        292: (1.10, 1.18, 1.11, 1.11, 1.15, 1.11),
        293: (1.09, 1.07, 1.14, 1.19, 1.10, 1.11),
        294: (1.10, 1.09, 1.08, 1.15, 1.18, 1.08),
        295: (1.07, 1.10, 1.20, 1.14, 1.10, 1.09),
        296: (1.09, 1.08, 1.15, 1.18, 1.07, 1.09),
        297: (1.13, 1.09, 1.08, 1.07, 1.09, 1.20),
        298: (1.10, 1.10, 1.18, 1.07, 1.14, 1.08),
        299: (1.07, 1.08, 1.18, 1.15, 1.10, 1.10),
        300: (1.14, 1.07, 1.11, 1.11, 1.20, 1.07),
        301: (1.07, 1.11, 1.11, 1.15, 1.20, 1.07),
        302: (1.11, 1.07, 1.08, 1.08, 1.13, 1.18),
        303: (1.20, 1.09, 1.10, 1.07, 1.14, 1.10),
        304: (1.09, 1.11, 1.20, 1.10, 1.09, 1.13),
        305: (1.10, 1.10, 1.20, 1.13, 1.10, 1.10),
        306: (1.10, 1.11, 1.11, 1.13, 1.11, 1.20),
        307: (1.08, 1.11, 1.09, 1.11, 1.14, 1.19),
        308: (1.11, 1.19, 1.11, 1.08, 1.07, 1.14),
        309: (1.08, 1.07, 1.20, 1.11, 1.11, 1.15),
        310: (1.11, 1.18, 1.07, 1.15, 1.07, 1.09),
        311: (1.08, 1.07, 1.07, 1.19, 1.13, 1.10),
        312: (1.08, 1.20, 1.11, 1.09, 1.10, 1.15),
        313: (1.10, 1.11, 1.09, 1.18, 1.10, 1.15),
        314: (1.09, 1.11, 1.18, 1.09, 1.15, 1.07),
        315: (1.09, 1.11, 1.08, 1.14, 1.19, 1.09),
        316: (1.10, 1.15, 1.10, 1.08, 1.18, 1.10),
        317: (1.20, 1.10, 1.09, 1.13, 1.11, 1.11),
        318: (1.09, 1.08, 1.11, 1.19, 1.14, 1.11),
        319: (1.08, 1.08, 1.14, 1.08, 1.08, 1.18),
        320: (1.08, 1.19, 1.11, 1.14, 1.10, 1.09),
        321: (1.07, 1.15, 1.10, 1.09, 1.07, 1.20),
        322: (1.08, 1.09, 1.18, 1.09, 1.15, 1.11),
        323: (1.09, 1.19, 1.08, 1.08, 1.09, 1.15),
        324: (1.14, 1.11, 1.07, 1.09, 1.08, 1.20),
        325: (1.11, 1.20, 1.09, 1.07, 1.10, 1.15),
        326: (1.14, 1.18, 1.09, 1.07, 1.07, 1.11),
        327: (1.13, 1.10, 1.18, 1.07, 1.10, 1.10),
        328: (1.11, 1.10, 1.07, 1.10, 1.18, 1.15),
        329: (1.08, 1.08, 1.15, 1.08, 1.09, 1.20),
        330: (1.15, 1.18, 1.07, 1.08, 1.11, 1.07),
        331: (1.10, 1.10, 1.11, 1.11, 1.15, 1.20),
        332: (1.11, 1.14, 1.18, 1.10, 1.09, 1.10),
        333: (1.09, 1.11, 1.20, 1.13, 1.09, 1.08),
        334: (1.07, 1.10, 1.15, 1.10, 1.08, 1.19),
        335: (1.11, 1.08, 1.13, 1.20, 1.11, 1.09),
        336: (1.11, 1.14, 1.11, 1.20, 1.09, 1.10),
        337: (1.18, 1.14, 1.07, 1.08, 1.09, 1.08),
        338: (1.10, 1.08, 1.13, 1.20, 1.07, 1.10),
        339: (1.09, 1.07, 1.07, 1.20, 1.09, 1.15),
        340: (1.09, 1.13, 1.10, 1.07, 1.09, 1.18),
        341: (1.11, 1.08, 1.08, 1.08, 1.19, 1.13),
        342: (1.10, 1.19, 1.10, 1.11, 1.09, 1.15),
        343: (1.08, 1.18, 1.08, 1.15, 1.07, 1.09),
        344: (1.07, 1.09, 1.19, 1.07, 1.15, 1.10),
        345: (1.08, 1.10, 1.10, 1.19, 1.15, 1.07),
        346: (1.20, 1.11, 1.09, 1.13, 1.07, 1.08),
        347: (1.08, 1.09, 1.08, 1.14, 1.19, 1.11),
        348: (1.11, 1.11, 1.07, 1.07, 1.20, 1.13),
        349: (1.08, 1.14, 1.09, 1.10, 1.20, 1.10),
        350: (1.08, 1.18, 1.15, 1.11, 1.11, 1.08),
        351: (1.19, 1.10, 1.08, 1.13, 1.08, 1.08),
        352: (1.19, 1.08, 1.15, 1.09, 1.10, 1.11),
        353: (1.07, 1.07, 1.13, 1.08, 1.07, 1.20),
        354: (1.11, 1.20, 1.10, 1.15, 1.07, 1.09),
        355: (1.07, 1.18, 1.14, 1.10, 1.07, 1.07),
        356: (1.10, 1.19, 1.15, 1.09, 1.10, 1.10),
        357: (1.09, 1.09, 1.13, 1.09, 1.20, 1.07),
        358: (1.08, 1.11, 1.18, 1.11, 1.14, 1.07),
        359: (1.07, 1.13, 1.11, 1.19, 1.11, 1.09),
        360: (1.14, 1.08, 1.11, 1.20, 1.07, 1.10),
        361: (1.11, 1.19, 1.15, 1.10, 1.10, 1.11),
        362: (1.08, 1.08, 1.18, 1.08, 1.15, 1.08),
        363: (1.07, 1.11, 1.09, 1.08, 1.14, 1.18),
        364: (1.18, 1.14, 1.10, 1.08, 1.08, 1.08),
        365: (1.09, 1.10, 1.18, 1.10, 1.13, 1.10),
        366: (1.11, 1.11, 1.11, 1.09, 1.15, 1.19),
        367: (1.08, 1.20, 1.10, 1.14, 1.11, 1.10),
        368: (1.08, 1.19, 1.08, 1.07, 1.08, 1.13),
        369: (1.10, 1.14, 1.10, 1.19, 1.09, 1.07),
        370: (1.20, 1.07, 1.10, 1.07, 1.11, 1.15),
        371: (1.13, 1.11, 1.19, 1.09, 1.08, 1.09),
        372: (1.20, 1.08, 1.10, 1.14, 1.07, 1.08),
        373: (1.11, 1.11, 1.07, 1.11, 1.18, 1.15),
        374: (1.09, 1.14, 1.10, 1.10, 1.18, 1.11),
        375: (1.10, 1.07, 1.13, 1.18, 1.11, 1.08),
        376: (1.19, 1.07, 1.09, 1.11, 1.14, 1.11),
        377: (1.07, 1.08, 1.09, 1.20, 1.13, 1.09),
        378: (1.13, 1.19, 1.10, 1.11, 1.11, 1.09),
        379: (1.11, 1.10, 1.11, 1.15, 1.20, 1.09),
        380: (1.09, 1.13, 1.18, 1.11, 1.10, 1.07),
        381: (1.13, 1.09, 1.08, 1.19, 1.07, 1.08),
        382: (1.11, 1.11, 1.09, 1.10, 1.13, 1.19),
        383: (1.10, 1.07, 1.11, 1.09, 1.19, 1.15),
        384: (1.12, 1.18, 1.08, 1.18, 1.06, 1.14),
        385: (1.07, 1.07, 1.09, 1.11, 1.20, 1.15),
        386: (1.05, 1.08, 1.05, 1.14, 1.05, 1.12),
        387: (1.20, 1.11, 1.15, 1.11, 1.08, 1.10),
        388: (1.19, 1.11, 1.07, 1.07, 1.07, 1.13),
        389: (1.18, 1.11, 1.09, 1.15, 1.09, 1.09),
        390: (1.09, 1.09, 1.08, 1.11, 1.19, 1.15),
        391: (1.07, 1.08, 1.19, 1.09, 1.15, 1.09),
        392: (1.20, 1.09, 1.07, 1.14, 1.08, 1.07),
        393: (1.18, 1.09, 1.13, 1.07, 1.10, 1.11),
        394: (1.13, 1.11, 1.18, 1.07, 1.08, 1.08),
        395: (1.19, 1.11, 1.08, 1.11, 1.15, 1.08),
        396: (1.07, 1.09, 1.09, 1.20, 1.08, 1.13),
        397: (1.09, 1.08, 1.19, 1.10, 1.13, 1.11),
        398: (1.11, 1.13, 1.11, 1.10, 1.09, 1.20),
        399: (1.07, 1.10, 1.09, 1.19, 1.15, 1.07),
        400: (1.09, 1.10, 1.15, 1.10, 1.20, 1.10),
        401: (1.07, 1.08, 1.18, 1.08, 1.15, 1.07),
        402: (1.09, 1.09, 1.07, 1.15, 1.18, 1.07),
        403: (1.08, 1.19, 1.14, 1.08, 1.08, 1.08),
        404: (1.07, 1.20, 1.09, 1.11, 1.15, 1.10),
        405: (1.11, 1.11, 1.18, 1.11, 1.15, 1.11),
        406: (1.20, 1.10, 1.15, 1.08, 1.07, 1.07),
        407: (1.08, 1.08, 1.15, 1.11, 1.09, 1.18),
        408: (1.09, 1.07, 1.10, 1.19, 1.08, 1.15),
        409: (1.14, 1.07, 1.11, 1.11, 1.09, 1.20),
        410: (1.08, 1.10, 1.08, 1.20, 1.09, 1.13),
        411: (1.11, 1.07, 1.07, 1.20, 1.11, 1.15),
        412: (1.10, 1.07, 1.09, 1.14, 1.18, 1.08),
        413: (1.20, 1.11, 1.08, 1.07, 1.13, 1.08),
        414: (1.10, 1.10, 1.14, 1.09, 1.19, 1.08),
        415: (1.07, 1.07, 1.20, 1.08, 1.13, 1.08),
        416: (1.14, 1.19, 1.09, 1.08, 1.10, 1.11),
        417: (1.09, 1.07, 1.18, 1.07, 1.14, 1.10),
        418: (1.11, 1.14, 1.11, 1.10, 1.19, 1.10),
        419: (1.07, 1.18, 1.11, 1.11, 1.09, 1.13),
        420: (1.08, 1.14, 1.18, 1.11, 1.07, 1.11),
        421: (1.20, 1.09, 1.13, 1.09, 1.07, 1.08),
        422: (1.08, 1.08, 1.10, 1.18, 1.10, 1.14),
        423: (1.19, 1.09, 1.14, 1.09, 1.07, 1.08),
        424: (1.10, 1.09, 1.10, 1.09, 1.14, 1.19),
        425: (1.11, 1.13, 1.19, 1.08, 1.07, 1.07),
        426: (1.08, 1.11, 1.18, 1.10, 1.11, 1.14),
        427: (1.09, 1.09, 1.18, 1.08, 1.14, 1.07),
        428: (1.20, 1.07, 1.07, 1.09, 1.15, 1.08),
        429: (1.08, 1.09, 1.15, 1.08, 1.19, 1.11),
        430: (1.14, 1.07, 1.09, 1.19, 1.09, 1.09),
        431: (1.09, 1.08, 1.08, 1.07, 1.13, 1.19),
        432: (1.10, 1.15, 1.11, 1.07, 1.18, 1.10),
        433: (1.10, 1.08, 1.15, 1.07, 1.09, 1.20),
        434: (1.18, 1.08, 1.11, 1.15, 1.07, 1.08),
        435: (1.18, 1.10, 1.09, 1.10, 1.14, 1.07),
        436: (1.09, 1.19, 1.13, 1.10, 1.08, 1.09),
        437: (1.19, 1.08, 1.09, 1.07, 1.13, 1.11),
        438: (1.07, 1.13, 1.11, 1.10, 1.20, 1.10),
        439: (1.11, 1.14, 1.18, 1.08, 1.10, 1.10),
        440: (1.09, 1.20, 1.11, 1.08, 1.07, 1.15),
        441: (1.13, 1.07, 1.11, 1.19, 1.10, 1.07),
        442: (1.07, 1.13, 1.11, 1.11, 1.18, 1.11),
        443: (1.07, 1.07, 1.18, 1.09, 1.14, 1.07),
        444: (1.11, 1.19, 1.13, 1.09, 1.11, 1.11),
        445: (1.08, 1.16, 1.06, 1.05, 1.05, 1.10),
        446: (1.07, 1.07, 1.13, 1.07, 1.19, 1.07),
        447: (1.11, 1.13, 1.07, 1.10, 1.20, 1.11),
        448: (1.05, 1.12, 1.05, 1.06, 1.05, 1.14),
        449: (1.08, 1.09, 1.09, 1.13, 1.08, 1.19),
        450: (1.11, 1.13, 1.11, 1.08, 1.19, 1.11),
        451: (1.13, 1.08, 1.07, 1.19, 1.10, 1.07),
        452: (1.09, 1.07, 1.13, 1.19, 1.09, 1.07),
        453: (1.13, 1.10, 1.08, 1.10, 1.08, 1.20),
        454: (1.18, 1.07, 1.14, 1.11, 1.10, 1.10),
        455: (1.07, 1.14, 1.18, 1.07, 1.08, 1.07),
        456: (1.11, 1.08, 1.18, 1.10, 1.10, 1.13),
        457: (1.09, 1.11, 1.11, 1.07, 1.20, 1.15),
        458: (1.10, 1.13, 1.10, 1.10, 1.18, 1.09),
        459: (1.15, 1.19, 1.08, 1.09, 1.08, 1.07),
        460: (1.18, 1.08, 1.09, 1.13, 1.09, 1.11),
        461: (1.08, 1.11, 1.08, 1.09, 1.15, 1.18),
        462: (1.13, 1.07, 1.09, 1.11, 1.10, 1.19),
        463: (1.10, 1.19, 1.08, 1.13, 1.11, 1.11),
        464: (1.13, 1.09, 1.19, 1.07, 1.10, 1.10),
        465: (1.07, 1.20, 1.07, 1.08, 1.13, 1.10),
        466: (1.19, 1.07, 1.11, 1.13, 1.09, 1.07),
        467: (1.08, 1.07, 1.07, 1.20, 1.14, 1.11),
        468: (1.13, 1.07, 1.10, 1.19, 1.07, 1.09),
        469: (1.20, 1.11, 1.13, 1.09, 1.11, 1.10),
        470: (1.14, 1.19, 1.08, 1.09, 1.09, 1.11),
        471: (1.10, 1.09, 1.08, 1.07, 1.20, 1.13),
        472: (1.13, 1.07, 1.08, 1.09, 1.18, 1.07),
        473: (1.14, 1.19, 1.10, 1.10, 1.10, 1.09),
        474: (1.09, 1.18, 1.10, 1.08, 1.07, 1.13),
        475: (1.11, 1.11, 1.10, 1.20, 1.09, 1.14),
        476: (1.11, 1.10, 1.09, 1.08, 1.13, 1.18),
        477: (1.11, 1.20, 1.08, 1.09, 1.07, 1.14),
        478: (1.07, 1.09, 1.18, 1.09, 1.08, 1.13),
        479: (1.20, 1.11, 1.08, 1.13, 1.07, 1.08),
        480: (1.13, 1.09, 1.07, 1.11, 1.09, 1.20),
        481: (1.19, 1.10, 1.09, 1.07, 1.11, 1.15),
        482: (1.08, 1.19, 1.08, 1.10, 1.11, 1.13),
        483: (1.15, 1.07, 1.19, 1.07, 1.08, 1.09),
        484: (1.07, 1.07, 1.18, 1.08, 1.08, 1.13),
        485: (1.15, 1.08, 1.07, 1.08, 1.20, 1.08),
        486: (1.09, 1.14, 1.07, 1.19, 1.10, 1.08),
        487: (1.10, 1.07, 1.14, 1.07, 1.10, 1.20),
        488: (1.09, 1.15, 1.18, 1.07, 1.11, 1.09),
        489: (1.10, 1.07, 1.09, 1.14, 1.10, 1.18),
        490: (1.20, 1.10, 1.11, 1.15, 1.10, 1.11),
        491: (1.07, 1.10, 1.07, 1.20, 1.08, 1.15),
        492: (1.19, 1.10, 1.10, 1.07, 1.14, 1.09),
        493: (1.12, 1.12, 1.12, 1.12, 1.12, 1.12),
        494: (1.08, 1.09, 1.07, 1.20, 1.08, 1.13),
        495: (1.11, 1.09, 1.08, 1.13, 1.11, 1.20),
        496: (1.09, 1.07, 1.15, 1.11, 1.18, 1.11),
        497: (1.07, 1.07, 1.15, 1.20, 1.07, 1.08),
        498: (1.11, 1.07, 1.11, 1.10, 1.19, 1.14),
        499: (1.07, 1.09, 1.19, 1.14, 1.10, 1.09),
        500: (1.09, 1.14, 1.20, 1.08, 1.11, 1.08),
        501: (1.18, 1.07, 1.07, 1.14, 1.08, 1.10),
        502: (1.09, 1.08, 1.08, 1.10, 1.20, 1.15),
        503: (1.08, 1.20, 1.14, 1.10, 1.11, 1.10),
        504: (1.09, 1.11, 1.07, 1.13, 1.07, 1.19),
        505: (1.14, 1.07, 1.10, 1.10, 1.10, 1.20),
        506: (1.14, 1.09, 1.19, 1.07, 1.08, 1.07),
        507: (1.09, 1.07, 1.10, 1.15, 1.20, 1.07),
        508: (1.09, 1.18, 1.15, 1.11, 1.09, 1.11),
        509: (1.07, 1.08, 1.14, 1.08, 1.08, 1.18),
        510: (1.19, 1.09, 1.10, 1.10, 1.11, 1.14),
        511: (1.11, 1.19, 1.08, 1.11, 1.14, 1.08),
        512: (1.20, 1.08, 1.09, 1.09, 1.13, 1.07),
        513: (1.11, 1.09, 1.20, 1.07, 1.15, 1.10),
        514: (1.10, 1.08, 1.11, 1.20, 1.15, 1.09),
        515: (1.14, 1.18, 1.07, 1.11, 1.11, 1.08),
        516: (1.18, 1.09, 1.07, 1.07, 1.13, 1.07),
        517: (1.20, 1.07, 1.14, 1.08, 1.11, 1.11),
        518: (1.15, 1.11, 1.11, 1.19, 1.11, 1.09),
        519: (1.08, 1.08, 1.11, 1.18, 1.11, 1.14),
        520: (1.20, 1.09, 1.14, 1.07, 1.11, 1.11),
        521: (1.08, 1.07, 1.09, 1.15, 1.18, 1.08),
        522: (1.09, 1.13, 1.07, 1.20, 1.10, 1.10),
        523: (1.09, 1.11, 1.14, 1.18, 1.11, 1.10),
        524: (1.10, 1.11, 1.15, 1.20, 1.08, 1.10),
        525: (1.10, 1.09, 1.08, 1.20, 1.13, 1.09),
        526: (1.08, 1.08, 1.18, 1.10, 1.10, 1.15),
        527: (1.15, 1.10, 1.11, 1.10, 1.20, 1.07),
        528: (1.13, 1.19, 1.09, 1.09, 1.07, 1.08),
        529: (1.08, 1.07, 1.11, 1.19, 1.13, 1.08),
        530: (1.08, 1.20, 1.09, 1.15, 1.08, 1.09),
        531: (1.11, 1.09, 1.07, 1.11, 1.20, 1.14),
        532: (1.19, 1.10, 1.09, 1.10, 1.08, 1.15),
        533: (1.20, 1.07, 1.10, 1.13, 1.07, 1.07),
        534: (1.07, 1.09, 1.13, 1.10, 1.08, 1.18),
        535: (1.09, 1.15, 1.08, 1.10, 1.19, 1.07),
        536: (1.11, 1.14, 1.07, 1.20, 1.09, 1.09),
        537: (1.07, 1.07, 1.15, 1.19, 1.10, 1.09),
        538: (1.09, 1.13, 1.07, 1.11, 1.09, 1.20),
        539: (1.09, 1.09, 1.08, 1.13, 1.18, 1.08),
        540: (1.11, 1.11, 1.11, 1.10, 1.19, 1.13),
        541: (1.10, 1.20, 1.10, 1.15, 1.11, 1.09),
        542: (1.08, 1.11, 1.20, 1.11, 1.13, 1.08),
        543: (1.10, 1.19, 1.14, 1.08, 1.08, 1.11),
        544: (1.14, 1.08, 1.11, 1.20, 1.08, 1.07),
        545: (1.11, 1.07, 1.10, 1.20, 1.08, 1.15),
        546: (1.10, 1.10, 1.10, 1.20, 1.14, 1.10),
        547: (1.08, 1.10, 1.08, 1.18, 1.14, 1.07),
        548: (1.09, 1.08, 1.20, 1.10, 1.08, 1.15),
        549: (1.09, 1.11, 1.10, 1.18, 1.15, 1.07),
        550: (1.09, 1.13, 1.07, 1.18, 1.09, 1.09),
        551: (1.08, 1.11, 1.15, 1.09, 1.18, 1.11),
        552: (1.14, 1.10, 1.20, 1.09, 1.08, 1.08),
        553: (1.11, 1.14, 1.10, 1.11, 1.20, 1.09),
        554: (1.15, 1.11, 1.11, 1.19, 1.11, 1.09),
        555: (1.11, 1.10, 1.11, 1.20, 1.08, 1.13),
        556: (1.19, 1.10, 1.11, 1.10, 1.10, 1.15),
        557: (1.07, 1.08, 1.11, 1.15, 1.10, 1.20),
        558: (1.10, 1.18, 1.11, 1.10, 1.10, 1.13),
        559: (1.07, 1.09, 1.18, 1.10, 1.09, 1.13),
        560: (1.07, 1.14, 1.08, 1.08, 1.18, 1.08),
        561: (1.18, 1.13, 1.09, 1.07, 1.07, 1.09),
        562: (1.11, 1.08, 1.18, 1.14, 1.11, 1.09),
        563: (1.10, 1.11, 1.15, 1.18, 1.11, 1.11),
        564: (1.10, 1.08, 1.14, 1.10, 1.09, 1.19),
        565: (1.08, 1.08, 1.14, 1.09, 1.19, 1.07),
        566: (1.14, 1.08, 1.07, 1.08, 1.20, 1.10),
        567: (1.15, 1.07, 1.11, 1.19, 1.11, 1.08),
        568: (1.08, 1.14, 1.19, 1.11, 1.09, 1.08),
        569: (1.11, 1.08, 1.15, 1.07, 1.20, 1.09),
        570: (1.13, 1.10, 1.09, 1.20, 1.11, 1.10),
        571: (1.11, 1.14, 1.08, 1.08, 1.11, 1.20),
        572: (1.09, 1.14, 1.19, 1.08, 1.07, 1.08),
        573: (1.10, 1.11, 1.20, 1.09, 1.15, 1.11),
        574: (1.07, 1.09, 1.09, 1.14, 1.11, 1.19),
        575: (1.19, 1.09, 1.08, 1.07, 1.08, 1.13),
        576: (1.09, 1.11, 1.07, 1.15, 1.08, 1.19),
        577: (1.07, 1.08, 1.20, 1.14, 1.11, 1.08),
        578: (1.15, 1.09, 1.10, 1.11, 1.10, 1.19),
        579: (1.18, 1.09, 1.09, 1.11, 1.10, 1.15),
        580: (1.14, 1.07, 1.10, 1.20, 1.09, 1.08),
        581: (1.19, 1.13, 1.08, 1.08, 1.07, 1.08),
        582: (1.08, 1.10, 1.10, 1.20, 1.14, 1.08),
        583: (1.18, 1.09, 1.11, 1.15, 1.08, 1.11),
        584: (1.08, 1.11, 1.11, 1.14, 1.19, 1.09),
        585: (1.08, 1.09, 1.09, 1.14, 1.10, 1.20),
        586: (1.08, 1.15, 1.18, 1.07, 1.09, 1.07),
        587: (1.09, 1.07, 1.07, 1.18, 1.14, 1.09),
        588: (1.08, 1.11, 1.13, 1.08, 1.19, 1.09),
        589: (1.09, 1.15, 1.08, 1.07, 1.19, 1.10),
        590: (1.18, 1.10, 1.08, 1.14, 1.11, 1.08),
        591: (1.10, 1.09, 1.08, 1.11, 1.13, 1.20),
        592: (1.11, 1.14, 1.11, 1.10, 1.19, 1.09),
        593: (1.14, 1.18, 1.10, 1.07, 1.10, 1.09),
        594: (1.20, 1.13, 1.09, 1.09, 1.07, 1.09),
        595: (1.11, 1.13, 1.11, 1.20, 1.10, 1.08),
        596: (1.11, 1.09, 1.11, 1.13, 1.19, 1.11),
        597: (1.09, 1.14, 1.08, 1.11, 1.18, 1.10),
        598: (1.08, 1.09, 1.15, 1.11, 1.19, 1.10),
        599: (1.08, 1.07, 1.20, 1.08, 1.09, 1.14),
        600: (1.20, 1.09, 1.09, 1.13, 1.11, 1.10),
        601: (1.09, 1.15, 1.11, 1.18, 1.08, 1.11),
        602: (1.11, 1.18, 1.11, 1.08, 1.13, 1.08),
        603: (1.20, 1.09, 1.09, 1.13, 1.11, 1.11),
        604: (1.09, 1.07, 1.18, 1.11, 1.15, 1.07),
        605: (1.10, 1.11, 1.11, 1.08, 1.18, 1.14),
        606: (1.10, 1.19, 1.07, 1.13, 1.08, 1.08),
        607: (1.15, 1.20, 1.08, 1.07, 1.08, 1.08),
        608: (1.20, 1.10, 1.07, 1.10, 1.14, 1.08),
        609: (1.13, 1.09, 1.09, 1.19, 1.10, 1.10),
        610: (1.11, 1.10, 1.18, 1.09, 1.13, 1.10),
        611: (1.18, 1.09, 1.09, 1.10, 1.09, 1.14),
        612: (1.19, 1.08, 1.10, 1.08, 1.10, 1.15),
        613: (1.10, 1.19, 1.08, 1.15, 1.08, 1.08),
        614: (1.09, 1.09, 1.14, 1.19, 1.10, 1.11),
        615: (1.11, 1.15, 1.08, 1.20, 1.11, 1.08),
        616: (1.09, 1.08, 1.08, 1.07, 1.19, 1.14),
        617: (1.15, 1.10, 1.08, 1.20, 1.08, 1.07),
        618: (1.20, 1.13, 1.08, 1.07, 1.09, 1.08),
        619: (1.07, 1.07, 1.07, 1.09, 1.20, 1.15),
        620: (1.11, 1.14, 1.10, 1.07, 1.09, 1.18),
        621: (1.07, 1.08, 1.20, 1.10, 1.15, 1.08),
        622: (1.15, 1.08, 1.07, 1.08, 1.20, 1.08),
        623: (1.09, 1.10, 1.20, 1.08, 1.15, 1.09),
        624: (1.09, 1.10, 1.07, 1.19, 1.14, 1.07),
        625: (1.13, 1.07, 1.10, 1.09, 1.10, 1.20),
        626: (1.10, 1.13, 1.07, 1.07, 1.10, 1.20),
        627: (1.19, 1.08, 1.07, 1.10, 1.07, 1.13),
        628: (1.09, 1.14, 1.19, 1.11, 1.09, 1.07),
        629: (1.08, 1.08, 1.11, 1.10, 1.13, 1.19),
        630: (1.18, 1.11, 1.10, 1.07, 1.14, 1.07),
        631: (1.13, 1.18, 1.07, 1.08, 1.10, 1.09),
        632: (1.10, 1.19, 1.07, 1.08, 1.14, 1.11),
        633: (1.14, 1.08, 1.09, 1.08, 1.18, 1.08),
        634: (1.13, 1.10, 1.09, 1.07, 1.19, 1.10),
        635: (1.18, 1.07, 1.09, 1.10, 1.08, 1.13),
        636: (1.10, 1.13, 1.11, 1.07, 1.20, 1.08),
        637: (1.15, 1.08, 1.09, 1.08, 1.07, 1.19),
        638: (1.20, 1.14, 1.11, 1.08, 1.07, 1.11),
        639: (1.09, 1.11, 1.07, 1.19, 1.13, 1.11),
        640: (1.20, 1.10, 1.15, 1.08, 1.09, 1.08),
        641: (1.09, 1.07, 1.15, 1.07, 1.18, 1.09),
        642: (1.10, 1.15, 1.20, 1.09, 1.11, 1.10),
        643: (1.07, 1.08, 1.10, 1.10, 1.19, 1.13),
        644: (1.20, 1.10, 1.10, 1.10, 1.14, 1.10),
        645: (1.07, 1.20, 1.07, 1.15, 1.09, 1.09),
        646: (1.14, 1.09, 1.09, 1.19, 1.10, 1.11),
        647: (1.07, 1.08, 1.08, 1.18, 1.15, 1.08),
        648: (1.10, 1.11, 1.09, 1.19, 1.08, 1.13),
        649: (1.13, 1.10, 1.11, 1.10, 1.18, 1.07),
        650: (1.11, 1.09, 1.14, 1.07, 1.19, 1.10),
        651: (1.07, 1.10, 1.19, 1.10, 1.14, 1.08),
        652: (1.08, 1.09, 1.15, 1.19, 1.09, 1.09),
        653: (1.07, 1.14, 1.08, 1.07, 1.08, 1.18),
        654: (1.10, 1.07, 1.08, 1.13, 1.08, 1.18),
        655: (1.11, 1.13, 1.10, 1.09, 1.09, 1.20),
        656: (1.07, 1.09, 1.14, 1.20, 1.11, 1.07),
        657: (1.08, 1.14, 1.07, 1.09, 1.19, 1.08),
        658: (1.05, 1.05, 1.05, 1.10, 1.05, 1.18),
        659: (1.10, 1.08, 1.10, 1.07, 1.13, 1.18),
        660: (1.18, 1.10, 1.07, 1.15, 1.07, 1.09),
        661: (1.11, 1.10, 1.20, 1.10, 1.15, 1.07),
        662: (1.11, 1.18, 1.15, 1.07, 1.09, 1.11),
        663: (1.18, 1.10, 1.14, 1.11, 1.11, 1.08),
        664: (1.10, 1.08, 1.09, 1.19, 1.11, 1.15),
        665: (1.14, 1.10, 1.19, 1.07, 1.08, 1.10),
        666: (1.08, 1.14, 1.20, 1.08, 1.07, 1.09),
        667: (1.08, 1.09, 1.14, 1.18, 1.07, 1.11),
        668: (1.18, 1.13, 1.10, 1.09, 1.09, 1.09),
        669: (1.10, 1.14, 1.19, 1.09, 1.09, 1.09),
        670: (1.19, 1.15, 1.07, 1.07, 1.11, 1.10),
        671: (1.08, 1.10, 1.14, 1.07, 1.18, 1.07),
        672: (1.07, 1.15, 1.18, 1.07, 1.09, 1.10),
        673: (1.19, 1.10, 1.11, 1.14, 1.10, 1.07),
        674: (1.11, 1.20, 1.07, 1.11, 1.07, 1.15),
        675: (1.10, 1.09, 1.20, 1.11, 1.11, 1.15),
        676: (1.14, 1.08, 1.20, 1.07, 1.07, 1.09),
        677: (1.11, 1.13, 1.11, 1.18, 1.11, 1.08),
        678: (1.10, 1.08, 1.09, 1.14, 1.18, 1.10),
        679: (1.11, 1.09, 1.07, 1.20, 1.13, 1.07),
        680: (1.19, 1.11, 1.09, 1.08, 1.09, 1.14),
        681: (1.18, 1.11, 1.08, 1.13, 1.09, 1.10),
        682: (1.18, 1.11, 1.10, 1.13, 1.11, 1.09),
        683: (1.18, 1.13, 1.08, 1.11, 1.10, 1.08),
        684: (1.10, 1.10, 1.09, 1.15, 1.10, 1.20),
        685: (1.20, 1.09, 1.09, 1.11, 1.13, 1.07),
        686: (1.13, 1.07, 1.20, 1.11, 1.10, 1.09),
        687: (1.07, 1.11, 1.09, 1.09, 1.18, 1.13),
        688: (1.15, 1.09, 1.11, 1.07, 1.08, 1.18),
        689: (1.10, 1.09, 1.07, 1.18, 1.08, 1.13),
        690: (1.19, 1.09, 1.07, 1.15, 1.10, 1.09),
        691: (1.08, 1.19, 1.11, 1.10, 1.15, 1.10),
        692: (1.18, 1.07, 1.09, 1.07, 1.13, 1.11),
        693: (1.10, 1.08, 1.11, 1.19, 1.08, 1.15),
        694: (1.07, 1.18, 1.08, 1.10, 1.11, 1.15),
        695: (1.08, 1.11, 1.11, 1.20, 1.08, 1.13),
        696: (1.10, 1.08, 1.11, 1.13, 1.07, 1.20),
        697: (1.20, 1.11, 1.08, 1.15, 1.09, 1.10),
        698: (1.14, 1.09, 1.08, 1.10, 1.18, 1.07),
        699: (1.15, 1.11, 1.19, 1.08, 1.10, 1.08),
        700: (1.05, 1.05, 1.05, 1.12, 1.06, 1.12),
        701: (1.11, 1.07, 1.19, 1.15, 1.07, 1.11),
        702: (1.10, 1.11, 1.08, 1.15, 1.19, 1.09),
        703: (1.19, 1.10, 1.08, 1.14, 1.10, 1.09),
        704: (1.09, 1.08, 1.19, 1.09, 1.09, 1.13),
        705: (1.09, 1.10, 1.09, 1.10, 1.15, 1.19),
        706: (1.11, 1.19, 1.10, 1.09, 1.07, 1.15),
        707: (1.08, 1.18, 1.13, 1.07, 1.08, 1.08),
        708: (1.11, 1.07, 1.19, 1.15, 1.07, 1.09),
        709: (1.20, 1.14, 1.09, 1.11, 1.10, 1.11),
        710: (1.09, 1.09, 1.11, 1.13, 1.10, 1.18),
        711: (1.10, 1.19, 1.15, 1.10, 1.08, 1.10),
        712: (1.19, 1.11, 1.10, 1.15, 1.10, 1.09),
        713: (1.08, 1.09, 1.10, 1.20, 1.14, 1.10),
        714: (1.07, 1.10, 1.18, 1.14, 1.10, 1.07),
        715: (1.09, 1.07, 1.10, 1.14, 1.20, 1.07),
        716: (1.08, 1.11, 1.08, 1.07, 1.13, 1.18),
        717: (1.15, 1.07, 1.08, 1.18, 1.11, 1.07),
        718: (1.09, 1.08, 1.08, 1.11, 1.20, 1.15),
        719: (1.09, 1.08, 1.07, 1.07, 1.13, 1.19),
        720: (1.07, 1.09, 1.14, 1.10, 1.09, 1.18),
        721: (1.08, 1.19, 1.10, 1.09, 1.13, 1.10),
        722: (1.09, 1.14, 1.11, 1.18, 1.10, 1.09),
        723: (1.18, 1.09, 1.09, 1.14, 1.10, 1.11),
        724: (1.09, 1.08, 1.08, 1.15, 1.08, 1.19),
        725: (1.19, 1.08, 1.07, 1.14, 1.07, 1.07),
        726: (1.19, 1.08, 1.07, 1.15, 1.10, 1.08),
        727: (1.07, 1.09, 1.09, 1.18, 1.14, 1.10),
        728: (1.19, 1.08, 1.09, 1.08, 1.08, 1.13),
        729: (1.10, 1.15, 1.18, 1.08, 1.11, 1.11),
        730: (1.09, 1.08, 1.13, 1.18, 1.07, 1.11),
        731: (1.15, 1.10, 1.19, 1.11, 1.11, 1.07),
        732: (1.09, 1.08, 1.13, 1.11, 1.20, 1.11),
        733: (1.08, 1.10, 1.15, 1.18, 1.09, 1.10),
        734: (1.07, 1.15, 1.08, 1.08, 1.10, 1.18),
        735: (1.08, 1.11, 1.11, 1.19, 1.15, 1.10),
        736: (1.09, 1.07, 1.13, 1.20, 1.11, 1.09),
        737: (1.07, 1.15, 1.07, 1.08, 1.08, 1.20),
        738: (1.20, 1.09, 1.11, 1.13, 1.09, 1.10),
        739: (1.10, 1.09, 1.14, 1.19, 1.07, 1.07),
        740: (1.08, 1.09, 1.08, 1.10, 1.13, 1.19),
        741: (1.13, 1.11, 1.18, 1.11, 1.10, 1.09),
        742: (1.18, 1.15, 1.09, 1.08, 1.07, 1.09),
        743: (1.15, 1.08, 1.08, 1.18, 1.07, 1.07),
        744: (1.19, 1.15, 1.08, 1.08, 1.10, 1.10),
        745: (1.10, 1.19, 1.15, 1.09, 1.10, 1.07),
        746: (1.14, 1.10, 1.07, 1.10, 1.18, 1.07),
        747: (1.20, 1.11, 1.10, 1.09, 1.08, 1.13),
        748: (1.11, 1.09, 1.20, 1.14, 1.11, 1.09),
        749: (1.19, 1.09, 1.14, 1.08, 1.10, 1.10),
        750: (1.07, 1.09, 1.07, 1.10, 1.19, 1.14),
        751: (1.14, 1.09, 1.07, 1.18, 1.10, 1.10),
        752: (1.08, 1.18, 1.08, 1.08, 1.11, 1.15),
        753: (1.13, 1.09, 1.09, 1.19, 1.11, 1.09),
        754: (1.10, 1.09, 1.07, 1.14, 1.10, 1.18),
        755: (1.10, 1.07, 1.18, 1.14, 1.08, 1.10),
        756: (1.09, 1.10, 1.15, 1.09, 1.10, 1.20),
        757: (1.07, 1.07, 1.14, 1.08, 1.08, 1.20),
        758: (1.08, 1.08, 1.14, 1.07, 1.20, 1.07),
        759: (1.11, 1.14, 1.08, 1.10, 1.19, 1.09),
        760: (1.07, 1.15, 1.11, 1.20, 1.08, 1.09),
        761: (1.07, 1.09, 1.10, 1.18, 1.08, 1.13),
        762: (1.09, 1.08, 1.20, 1.08, 1.15, 1.10),
        763: (1.15, 1.11, 1.09, 1.18, 1.10, 1.07),
        764: (1.10, 1.11, 1.07, 1.15, 1.18, 1.09),
        765: (1.10, 1.08, 1.19, 1.11, 1.13, 1.10),
        766: (1.08, 1.10, 1.10, 1.13, 1.09, 1.18),
        767: (1.08, 1.13, 1.07, 1.10, 1.18, 1.07),
        768: (1.07, 1.20, 1.10, 1.10, 1.15, 1.11),
        769: (1.07, 1.20, 1.07, 1.15, 1.11, 1.09),
        770: (1.19, 1.14, 1.10, 1.09, 1.07, 1.11),
        771: (1.08, 1.09, 1.20, 1.09, 1.15, 1.08),
        772: (1.11, 1.09, 1.07, 1.11, 1.20, 1.13),
        773: (1.14, 1.08, 1.09, 1.11, 1.08, 1.20),
        774: (1.09, 1.13, 1.09, 1.08, 1.18, 1.11),
        775: (1.08, 1.10, 1.20, 1.13, 1.11, 1.11),
        776: (1.10, 1.13, 1.07, 1.09, 1.18, 1.08),
        777: (1.14, 1.11, 1.19, 1.07, 1.09, 1.11),
        778: (1.05, 1.10, 1.05, 1.06, 1.05, 1.14),
        779: (1.07, 1.13, 1.19, 1.10, 1.07, 1.09),
        780: (1.19, 1.11, 1.09, 1.11, 1.15, 1.11),
        781: (1.15, 1.10, 1.09, 1.20, 1.07, 1.11),
        782: (1.08, 1.07, 1.11, 1.09, 1.13, 1.19),
        783: (1.11, 1.11, 1.14, 1.10, 1.09, 1.20),
        784: (1.11, 1.18, 1.10, 1.09, 1.11, 1.15),
        785: (1.15, 1.07, 1.08, 1.08, 1.19, 1.10),
        786: (1.10, 1.15, 1.19, 1.07, 1.11, 1.10),
        787: (1.09, 1.19, 1.08, 1.13, 1.09, 1.07),
        788: (1.10, 1.07, 1.10, 1.14, 1.11, 1.20),
        789: (1.09, 1.10, 1.08, 1.15, 1.08, 1.20),
        790: (1.15, 1.08, 1.11, 1.08, 1.20, 1.11),
        791: (1.11, 1.18, 1.14, 1.11, 1.08, 1.09),
        792: (1.07, 1.09, 1.20, 1.10, 1.14, 1.09),
        793: (1.09, 1.10, 1.20, 1.14, 1.11, 1.07),
        794: (1.10, 1.09, 1.10, 1.18, 1.11, 1.14),
        795: (1.07, 1.08, 1.09, 1.10, 1.15, 1.20),
        796: (1.09, 1.11, 1.08, 1.14, 1.20, 1.08),
        797: (1.14, 1.07, 1.09, 1.20, 1.10, 1.10),
        798: (1.08, 1.08, 1.07, 1.20, 1.10, 1.15),
        799: (1.13, 1.11, 1.09, 1.10, 1.10, 1.20),
        800: (1.13, 1.11, 1.09, 1.20, 1.11, 1.09),
        801: (1.19, 1.11, 1.11, 1.11, 1.09, 1.15),
        802: (1.09, 1.14, 1.18, 1.08, 1.07, 1.09),
        803: (1.11, 1.11, 1.10, 1.15, 1.18, 1.10),
        804: (1.09, 1.15, 1.09, 1.08, 1.19, 1.08),
        805: (1.07, 1.07, 1.07, 1.15, 1.20, 1.10),
        806: (1.20, 1.11, 1.13, 1.10, 1.11, 1.09),
        807: (1.10, 1.10, 1.09, 1.20, 1.13, 1.07),
        808: (1.08, 1.07, 1.08, 1.18, 1.08, 1.14),
        809: (1.14, 1.08, 1.08, 1.18, 1.11, 1.11),
        810: (1.19, 1.09, 1.07, 1.14, 1.09, 1.07),
        811: (1.19, 1.09, 1.09, 1.08, 1.15, 1.10),
        812: (1.09, 1.19, 1.07, 1.15, 1.10, 1.07),
        813: (1.08, 1.08, 1.19, 1.14, 1.11, 1.11),
        814: (1.11, 1.13, 1.09, 1.08, 1.07, 1.20),
        815: (1.18, 1.09, 1.08, 1.08, 1.07, 1.15),
        816: (1.07, 1.10, 1.18, 1.13, 1.08, 1.07),
        817: (1.07, 1.19, 1.13, 1.08, 1.08, 1.07),
        818: (1.14, 1.08, 1.09, 1.07, 1.11, 1.20),
        819: (1.09, 1.15, 1.10, 1.09, 1.19, 1.07),
        820: (1.10, 1.07, 1.18, 1.10, 1.15, 1.08),
        821: (1.08, 1.08, 1.19, 1.08, 1.14, 1.08),
        822: (1.20, 1.15, 1.10, 1.11, 1.10, 1.11),
        823: (1.11, 1.09, 1.09, 1.15, 1.07, 1.18),
        824: (1.14, 1.09, 1.07, 1.07, 1.07, 1.19),
        825: (1.09, 1.08, 1.07, 1.13, 1.08, 1.18),
        826: (1.15, 1.10, 1.11, 1.20, 1.09, 1.07),
        827: (1.11, 1.14, 1.08, 1.10, 1.09, 1.18),
        828: (1.10, 1.09, 1.10, 1.15, 1.09, 1.19),
        829: (1.08, 1.20, 1.08, 1.07, 1.13, 1.11),
        830: (1.10, 1.07, 1.19, 1.14, 1.08, 1.09),
        831: (1.15, 1.07, 1.19, 1.10, 1.09, 1.08),
        832: (1.11, 1.18, 1.10, 1.11, 1.15, 1.08),
        833: (1.09, 1.15, 1.19, 1.07, 1.11, 1.11),
        834: (1.15, 1.10, 1.11, 1.18, 1.07, 1.08),
        835: (1.11, 1.11, 1.15, 1.19, 1.08, 1.07),
        836: (1.15, 1.20, 1.11, 1.11, 1.08, 1.09),
        837: (1.10, 1.18, 1.09, 1.07, 1.07, 1.15),
        838: (1.19, 1.08, 1.08, 1.15, 1.10, 1.10),
        839: (1.15, 1.11, 1.20, 1.10, 1.08, 1.07),
        840: (1.08, 1.07, 1.13, 1.20, 1.10, 1.09),
        841: (1.09, 1.11, 1.20, 1.11, 1.07, 1.15),
        842: (1.08, 1.09, 1.08, 1.18, 1.14, 1.07),
        843: (1.10, 1.20, 1.07, 1.07, 1.13, 1.11),
        844: (1.20, 1.10, 1.09, 1.09, 1.07, 1.13),
        845: (1.11, 1.07, 1.18, 1.15, 1.09, 1.11),
        846: (1.07, 1.14, 1.07, 1.07, 1.07, 1.20),
        847: (1.19, 1.07, 1.07, 1.09, 1.13, 1.11),
        848: (1.11, 1.11, 1.08, 1.13, 1.10, 1.19),
        849: (1.11, 1.10, 1.08, 1.15, 1.08, 1.18),
        850: (1.11, 1.19, 1.14, 1.08, 1.07, 1.11),
        851: (1.10, 1.20, 1.10, 1.13, 1.09, 1.09),
        852: (1.19, 1.09, 1.07, 1.15, 1.08, 1.10),
        853: (1.18, 1.10, 1.15, 1.07, 1.08, 1.07),
        854: (1.13, 1.08, 1.11, 1.10, 1.08, 1.18),
        855: (1.09, 1.08, 1.10, 1.15, 1.10, 1.18),
        856: (1.18, 1.07, 1.11, 1.07, 1.14, 1.09),
        857: (1.11, 1.20, 1.09, 1.08, 1.15, 1.10),
        858: (1.07, 1.18, 1.14, 1.07, 1.09, 1.10),
        859: (1.11, 1.09, 1.08, 1.18, 1.15, 1.08),
        860: (1.15, 1.09, 1.07, 1.08, 1.11, 1.18),
        861: (1.13, 1.08, 1.10, 1.08, 1.11, 1.18),
        862: (1.19, 1.11, 1.14, 1.10, 1.09, 1.08),
        863: (1.09, 1.08, 1.14, 1.09, 1.20, 1.11),
        864: (1.11, 1.09, 1.09, 1.15, 1.08, 1.20),
        865: (1.14, 1.07, 1.08, 1.10, 1.07, 1.18),
        866: (1.07, 1.10, 1.10, 1.20, 1.13, 1.07),
        867: (1.15, 1.20, 1.08, 1.07, 1.09, 1.07),
        868: (1.11, 1.08, 1.07, 1.08, 1.20, 1.15),
        869: (1.11, 1.07, 1.20, 1.11, 1.14, 1.08),
        870: (1.13, 1.08, 1.08, 1.08, 1.19, 1.08),
        871: (1.07, 1.08, 1.20, 1.07, 1.15, 1.11),
        872: (1.07, 1.10, 1.14, 1.09, 1.19, 1.10),
        873: (1.08, 1.08, 1.08, 1.20, 1.08, 1.15),
        874: (1.07, 1.18, 1.08, 1.13, 1.10, 1.07),
        875: (1.07, 1.08, 1.11, 1.07, 1.18, 1.13),
        876: (1.10, 1.09, 1.19, 1.13, 1.10, 1.07),
        877: (1.13, 1.10, 1.08, 1.11, 1.08, 1.18),
        878: (1.08, 1.07, 1.20, 1.07, 1.15, 1.08),
        879: (1.14, 1.11, 1.08, 1.10, 1.18, 1.08),
        880: (1.19, 1.07, 1.07, 1.08, 1.11, 1.14),
        881: (1.07, 1.09, 1.13, 1.09, 1.18, 1.08),
        882: (1.15, 1.18, 1.11, 1.11, 1.08, 1.11),
        883: (1.13, 1.08, 1.08, 1.19, 1.10, 1.11),
        884: (1.09, 1.10, 1.15, 1.20, 1.10, 1.11),
        885: (1.10, 1.07, 1.10, 1.09, 1.14, 1.18),
        886: (1.13, 1.11, 1.10, 1.18, 1.08, 1.08),
        887: (1.08, 1.14, 1.05, 1.05, 1.05, 1.10),
        888: (1.09, 1.10, 1.13, 1.19, 1.11, 1.11),
        889: (1.09, 1.07, 1.10, 1.10, 1.19, 1.15),
        890: (1.09, 1.07, 1.15, 1.19, 1.09, 1.09),
        891: (1.09, 1.15, 1.10, 1.08, 1.19, 1.11),
        892: (1.11, 1.08, 1.18, 1.14, 1.07, 1.11),
        893: (1.11, 1.14, 1.08, 1.20, 1.08, 1.11),
        894: (1.11, 1.14, 1.11, 1.18, 1.11, 1.07),
        895: (1.08, 1.10, 1.09, 1.18, 1.13, 1.10),
        896: (1.19, 1.07, 1.13, 1.10, 1.07, 1.10),
        897: (1.11, 1.10, 1.18, 1.10, 1.10, 1.13),
        898: (1.14, 1.20, 1.09, 1.08, 1.10, 1.09),
        899: (1.11, 1.10, 1.13, 1.11, 1.19, 1.08),
        900: (1.10, 1.20, 1.08, 1.08, 1.15, 1.10),
        901: (1.14, 1.10, 1.20, 1.11, 1.10, 1.07),
        902: (1.08, 1.11, 1.11, 1.14, 1.08, 1.20),
        903: (1.18, 1.08, 1.08, 1.11, 1.09, 1.15),
        904: (1.09, 1.08, 1.07, 1.20, 1.15, 1.07),
        905: (1.11, 1.13, 1.10, 1.20, 1.10, 1.10),
        906: (1.07, 1.08, 1.07, 1.20, 1.13, 1.10),
        907: (1.14, 1.11, 1.07, 1.20, 1.10, 1.07),
        908: (1.19, 1.13, 1.10, 1.11, 1.11, 1.11),
        909: (1.07, 1.19, 1.10, 1.08, 1.14, 1.10),
        910: (1.09, 1.20, 1.13, 1.10, 1.07, 1.09),
        911: (1.10, 1.11, 1.11, 1.15, 1.18, 1.11),
        912: (1.08, 1.11, 1.11, 1.20, 1.08, 1.13),
        913: (1.08, 1.10, 1.11, 1.08, 1.20, 1.13),
        914: (1.14, 1.07, 1.09, 1.09, 1.08, 1.18),
        915: (1.07, 1.20, 1.10, 1.07, 1.09, 1.15),
        916: (1.09, 1.10, 1.10, 1.08, 1.19, 1.13),
        917: (1.20, 1.11, 1.11, 1.15, 1.08, 1.07),
        918: (1.13, 1.19, 1.08, 1.08, 1.11, 1.07),
        919: (1.07, 1.08, 1.15, 1.18, 1.09, 1.11),
        920: (1.10, 1.15, 1.11, 1.11, 1.20, 1.11),
        921: (1.20, 1.08, 1.07, 1.14, 1.10, 1.11),
        922: (1.08, 1.19, 1.15, 1.09, 1.08, 1.10),
        923: (1.09, 1.09, 1.11, 1.07, 1.18, 1.14),
        924: (1.20, 1.14, 1.08, 1.07, 1.07, 1.10),
        925: (1.13, 1.19, 1.11, 1.08, 1.10, 1.09),
        926: (1.11, 1.09, 1.15, 1.10, 1.18, 1.09),
        927: (1.08, 1.07, 1.15, 1.09, 1.08, 1.18),
        928: (1.08, 1.14, 1.08, 1.08, 1.20, 1.10),
        929: (1.13, 1.08, 1.08, 1.11, 1.18, 1.09),
        930: (1.14, 1.07, 1.08, 1.19, 1.07, 1.08),
        931: (1.10, 1.07, 1.15, 1.07, 1.20, 1.10),
        932: (1.08, 1.19, 1.09, 1.13, 1.10, 1.08),
        933: (1.15, 1.20, 1.07, 1.11, 1.08, 1.10),
        934: (1.09, 1.08, 1.09, 1.13, 1.11, 1.18),
        935: (1.11, 1.18, 1.07, 1.07, 1.07, 1.13),
        936: (1.09, 1.07, 1.18, 1.10, 1.09, 1.15),
        937: (1.11, 1.10, 1.13, 1.08, 1.10, 1.19),
        938: (1.18, 1.07, 1.11, 1.14, 1.08, 1.08),
        939: (1.10, 1.08, 1.18, 1.08, 1.08, 1.14),
        940: (1.10, 1.08, 1.10, 1.19, 1.14, 1.10),
        941: (1.14, 1.20, 1.10, 1.11, 1.09, 1.11),
        942: (1.13, 1.10, 1.07, 1.18, 1.10, 1.09),
        943: (1.15, 1.09, 1.20, 1.10, 1.07, 1.10),
        944: (1.18, 1.07, 1.09, 1.07, 1.13, 1.11),
        945: (1.10, 1.08, 1.11, 1.09, 1.15, 1.20),
        946: (1.11, 1.14, 1.19, 1.11, 1.07, 1.10),
        947: (1.08, 1.10, 1.09, 1.20, 1.08, 1.15),
        948: (1.20, 1.09, 1.10, 1.10, 1.10, 1.15),
        949: (1.10, 1.20, 1.14, 1.10, 1.10, 1.11),
        950: (1.07, 1.09, 1.09, 1.13, 1.18, 1.08),
        951: (1.19, 1.08, 1.07, 1.11, 1.08, 1.13),
        952: (1.14, 1.20, 1.09, 1.10, 1.11, 1.11),
        953: (1.10, 1.10, 1.07, 1.20, 1.07, 1.13),
        954: (1.11, 1.10, 1.13, 1.18, 1.07, 1.10),
        955: (1.09, 1.08, 1.18, 1.08, 1.15, 1.11),
        956: (1.09, 1.08, 1.11, 1.11, 1.18, 1.14),
        957: (1.20, 1.08, 1.15, 1.09, 1.10, 1.08),
        958: (1.09, 1.15, 1.09, 1.07, 1.08, 1.20),
        959: (1.15, 1.20, 1.07, 1.10, 1.07, 1.08),
        960: (1.11, 1.11, 1.19, 1.09, 1.11, 1.14),
        961: (1.10, 1.14, 1.09, 1.18, 1.08, 1.09),
        962: (1.10, 1.07, 1.14, 1.10, 1.18, 1.07),
        963: (1.08, 1.11, 1.20, 1.08, 1.08, 1.14),
        964: (1.08, 1.19, 1.14, 1.11, 1.11, 1.09),
        965: (1.18, 1.10, 1.11, 1.09, 1.08, 1.13),
        966: (1.10, 1.13, 1.11, 1.09, 1.19, 1.09),
        967: (1.11, 1.11, 1.09, 1.20, 1.15, 1.07),
        968: (1.07, 1.14, 1.20, 1.11, 1.11, 1.08),
        969: (1.14, 1.10, 1.19, 1.07, 1.11, 1.11),
        970: (1.11, 1.11, 1.14, 1.08, 1.18, 1.10),
        971: (1.18, 1.08, 1.11, 1.08, 1.10, 1.15),
        972: (1.11, 1.14, 1.18, 1.10, 1.09, 1.10),
        973: (1.09, 1.08, 1.19, 1.11, 1.11, 1.13),
        974: (1.11, 1.09, 1.20, 1.10, 1.11, 1.14),
        975: (1.09, 1.11, 1.14, 1.20, 1.07, 1.10),
        976: (1.11, 1.19, 1.11, 1.10, 1.09, 1.13),
        977: (1.11, 1.09, 1.14, 1.09, 1.10, 1.20),
        978: (1.07, 1.07, 1.15, 1.18, 1.07, 1.07),
        979: (1.09, 1.10, 1.10, 1.11, 1.13, 1.18),
        980: (1.11, 1.10, 1.09, 1.20, 1.13, 1.08),
        981: (1.08, 1.15, 1.10, 1.09, 1.19, 1.07),
        982: (1.11, 1.10, 1.08, 1.09, 1.20, 1.15),
        983: (1.08, 1.09, 1.09, 1.18, 1.13, 1.07),
        984: (1.11, 1.09, 1.13, 1.08, 1.18, 1.09),
        985: (1.08, 1.09, 1.18, 1.07, 1.09, 1.14),
        986: (1.07, 1.20, 1.15, 1.08, 1.11, 1.10),
        987: (1.11, 1.18, 1.10, 1.13, 1.11, 1.08),
        988: (1.10, 1.10, 1.08, 1.19, 1.15, 1.08),
        989: (1.09, 1.07, 1.18, 1.11, 1.15, 1.07),
        990: (1.09, 1.09, 1.08, 1.09, 1.13, 1.18),
        991: (1.07, 1.20, 1.09, 1.15, 1.11, 1.11),
        992: (1.10, 1.10, 1.08, 1.10, 1.14, 1.18),
        993: (1.14, 1.07, 1.20, 1.08, 1.08, 1.08),
        994: (1.10, 1.15, 1.19, 1.07, 1.09, 1.11),
        995: (1.19, 1.10, 1.11, 1.11, 1.15, 1.10),
        996: (1.07, 1.10, 1.10, 1.15, 1.19, 1.10),
        997: (1.09, 1.08, 1.19, 1.07, 1.09, 1.13),
        998: (1.11, 1.11, 1.14, 1.08, 1.19, 1.10),
        999: (1.11, 1.20, 1.09, 1.13, 1.09, 1.07),
        1000: (1.10, 1.08, 1.13, 1.07, 1.07, 1.20),
        1001: (1.18, 1.07, 1.09, 1.08, 1.13, 1.08),
        1002: (1.10, 1.07, 1.10, 1.18, 1.15, 1.09),
        1003: (1.11, 1.10, 1.15, 1.18, 1.07, 1.11),
        1004: (1.13, 1.10, 1.10, 1.10, 1.09, 1.18),
        1005: (1.13, 1.11, 1.09, 1.08, 1.20, 1.08),
        1006: (1.07, 1.11, 1.10, 1.07, 1.15, 1.19),
        1007: (1.12, 1.16, 1.08, 1.06, 1.05, 1.16),
        1008: (1.08, 1.05, 1.08, 1.18, 1.12, 1.12),
        1009: (1.20, 1.15, 1.09, 1.09, 1.11, 1.10),
        1010: (1.09, 1.18, 1.10, 1.15, 1.10, 1.09),
        1011: (1.20, 1.09, 1.13, 1.11, 1.09, 1.08),
        1012: (1.10, 1.07, 1.08, 1.20, 1.08, 1.13),
        1013: (1.10, 1.09, 1.13, 1.08, 1.07, 1.19),
        1014: (1.18, 1.09, 1.14, 1.08, 1.08, 1.07),
        1015: (1.08, 1.09, 1.18, 1.08, 1.09, 1.15),
        1016: (1.08, 1.11, 1.07, 1.13, 1.18, 1.11),
        1017: (1.07, 1.07, 1.13, 1.20, 1.08, 1.07),
        1018: (1.20, 1.09, 1.07, 1.14, 1.08, 1.08),
        1019: (1.09, 1.10, 1.08, 1.07, 1.19, 1.15),
        1020: (1.08, 1.20, 1.09, 1.08, 1.08, 1.15),
        1021: (1.19, 1.10, 1.08, 1.09, 1.13, 1.08),
        1022: (1.07, 1.19, 1.15, 1.10, 1.07, 1.07),
        1023: (1.08, 1.08, 1.19, 1.11, 1.07, 1.13),
        1024: (1.19, 1.07, 1.07, 1.11, 1.13, 1.07),
        1025: (1.14, 1.10, 1.11, 1.11, 1.07, 1.18),
    }
    species_id = int(species.get('id', 0) or 0)
    entry = radiant_profiles.get(species_id)
    # IDs outside the supported National Dex range still receive a modest
    # Radiant upgrade rather than silently reverting to normal stats.
    if entry is None:
        return {key: 1.08 for key in keys}
    return {key: value for key, value in zip(keys, entry)}


def radiant_stat_multiplier(species):
    """Average Radiant multiplier, retained for display/backward compatibility."""
    profile = radiant_stat_profile(species)
    return sum(profile.values()) / max(1, len(profile))


def radiant_adjusted_stats(species):
    """Return the displayed level-100 Radiant statline (without trainer IVs)."""
    return iv_adjusted_stats(species, {}, 100, radiant=True)


def item_display(item, label=None):
    """Consistent inventory emoji + item name for all player-facing messages."""
    return f"{item_emoji(item)} **{label or item.replace('-', ' ').title()}**"

def iv_adjusted_stats(species, ivs=None, level=100, radiant=False):
    result=stats(species)
    for stat_name, iv in (ivs or {}).items():
        if stat_name in result:
            result[stat_name] += int(max(0,min(31,int(iv))) * max(1,int(level)) / 100)
    # Apply the per-species, per-stat Radiant balance before battle modifiers.
    # Every Radiant receives a per-species boost to all six stats.
    if radiant:
        profile = radiant_stat_profile(species)
        for stat_name, multiplier in profile.items():
            if stat_name in result:
                result[stat_name] = max(result[stat_name] + 1, int(result[stat_name] * multiplier))
    return result

def calc_damage(attacker, defender, move, level, attacker_ivs=None, defender_ivs=None, defender_level=None, attacker_radiant=False, defender_radiant=False):
    a=iv_adjusted_stats(attacker,attacker_ivs,level,radiant=attacker_radiant)
    b=iv_adjusted_stats(defender,defender_ivs,defender_level or level,radiant=defender_radiant)
    physical=move.get('damage_class',{}).get('name')=='physical'
    atk=a.get('attack' if physical else 'special-attack',50)
    defense=b.get('defense' if physical else 'special-defense',50)
    mt=move['type']['name']; at=[x['type']['name'] for x in attacker['types']]; dt=[x['type']['name'] for x in defender['types']]
    stab=1.5 if mt in at else 1; eff=effectiveness(mt,dt); crit=1.5 if random.random()<.0625 else 1
    damage=max(1,int((((2*level/5+2)*(move.get('power') or 40)*atk/max(1,defense))/50+2)*stab*eff*crit*random.uniform(.85,1)))
    return damage,eff,crit>1

TYPE_HELD_ITEMS = {'black-belt':'fighting','charcoal':'fire','mystic-water':'water','magnet':'electric','miracle-seed':'grass','never-melt-ice':'ice','spell-tag':'ghost','dragon-fang':'dragon','silk-scarf':'normal','sharp-beak':'flying','poison-barb':'poison','soft-sand':'ground','hard-stone':'rock','silver-powder':'bug','black-glasses':'dark','twisted-spoon':'psychic','metal-coat':'steel','pixie-plate':'fairy'}
def held_damage_multiplier(held, move, effectiveness_value=1):
    """Apply offensive held-item effects consistently in every battle mode."""
    kind=move.get('damage_class',{}).get('name','')
    mtype=(move.get('type') or {}).get('name','')
    mult=1.0
    if held=='choice-band' and kind=='physical': mult*=1.5
    if held=='choice-specs' and kind=='special': mult*=1.5
    if held=='life-orb': mult*=1.3
    if held=='choice-scarf': mult*=1.1  # speed is also boosted in turn-order calculations
    if held=='muscle-band' and kind=='physical': mult*=1.1
    if held=='wise-glasses' and kind=='special': mult*=1.1
    if held=='expert-belt' and effectiveness_value>1: mult*=1.2
    if TYPE_HELD_ITEMS.get(held)==mtype: mult*=1.2
    return mult

def held_incoming_multiplier(held, move=None):
    """Defensive held-item effects shared by NPC, legendary, raid and PvP battles."""
    mult=1.0
    # Assault Vest only reduces special damage, matching its intended battle role.
    if held=='assault-vest' and (move or {}).get('damage_class',{}).get('name')=='special': mult*=0.8
    elif held=='heavy-duty-boots': mult*=0.9
    return mult

def held_prevents_status(held):
    return held in {'safety-goggles'}

async def owned_lead(uid):
    with db() as c: return c.execute('SELECT p.* FROM pokemon p JOIN team t ON t.instance_id=p.instance_id WHERE t.user_id=? ORDER BY t.slot LIMIT 1',(uid,)).fetchone()

STATUS_NAMES = {'poison':'poisoned','badly-poisoned':'badly poisoned','burn':'burned','paralysis':'paralyzed','sleep':'asleep','freeze':'frozen'}
def status_from_move(move):
    meta=move.get('meta') or {}; ail=(meta.get('ailment') or {}).get('name','none')
    chance=meta.get('ailment_chance') or 0
    if ail in STATUS_NAMES and chance>0 and random.randint(1,100)<=chance: return ail
    # PokéAPI also tags a few damaging moves with secondary-effect metadata inconsistently.
    fallback={'poison-sting':'poison','sludge-bomb':'poison','poison-jab':'poison','toxic':'badly-poisoned','thunder-shock':'paralysis','thunderbolt':'paralysis','thunder-wave':'paralysis','body-slam':'paralysis','flamethrower':'burn','fire-blast':'burn','ember':'burn','will-o-wisp':'burn','ice-beam':'freeze','blizzard':'freeze','ice-punch':'freeze','hypnosis':'sleep','sleep-powder':'sleep','spore':'sleep'}
    ail=fallback.get(move.get('name',''), '')
    return ail if ail and random.randint(1,100)<=30 else ''
def status_tick(status, hp, maximum):
    if not status or hp<=0: return hp, ''
    if status in ('poison','badly-poisoned'): damage=max(1,maximum//8 if status=='badly-poisoned' else maximum//12); return max(0,hp-damage), f'☠️ Status damage: {status.replace("-"," ")} dealt {damage} damage.'
    if status=='burn': damage=max(1,maximum//16); return max(0,hp-damage), f'🔥 Burn dealt {damage} damage.'
    return hp, ''
def status_label(status): return STATUS_NAMES.get(status, status.replace('-',' ') if status else 'healthy').title()

def battle_commentary(attacker, move, damage=0, effectiveness=1, critical=False, status=''):
    """Generate varied play-by-play commentary for battle actions."""
    pokemon_name = attacker if isinstance(attacker, str) else display_name(attacker)
    move_name = move.get('name', 'move').replace('-', ' ').title()
    openings = [
        f'🎙️ **Commentator:** {pokemon_name} springs into action with **{move_name}**!',
        f'🎙️ **Commentator:** What a moment! {pokemon_name} goes for **{move_name}**!',
        f'🎙️ **Commentator:** The crowd reacts as {pokemon_name} unleashes **{move_name}**!',
        f'🎙️ **Commentator:** {pokemon_name} finds an opening and fires off **{move_name}**!',
    ]
    line = random.choice(openings)
    if damage <= 0:
        line += ' The attack fails to connect!'
    elif critical:
        line += f' A clean hit for **{damage} damage**—that one really lands!'
    elif effectiveness > 1:
        line += f' It finds a weakness and deals **{damage} damage**! Super effective!'
    elif effectiveness == 0:
        line += ' But it has no effect!'
    elif effectiveness < 1:
        line += f' The hit deals **{damage} damage**, but the target holds firm.'
    else:
        line += f' The hit connects for **{damage} damage**!'
    if status:
        status_lines = {
            'poison': 'Poison takes hold—this could change the whole battle!',
            'badly-poisoned': 'Severe poison sets in! Every turn matters now!',
            'burn': 'A burn catches! The pressure is on!',
            'paralysis': 'The target is paralyzed—its next move may be in trouble!',
            'sleep': 'The target falls asleep! What a swing in momentum!',
            'freeze': 'The target is frozen solid! A huge opening appears!',
        }
        line += ' ' + status_lines.get(status, f'{status_label(status)} takes effect!')
    return line


class TimedView(discord.ui.View):
    """A view that removes expired buttons and replaces its message with a timeout notice."""
    def __init__(self, *, timeout=60, timeout_text='⏰ This interaction timed out.'):
        super().__init__(timeout=timeout)
        self.timeout_text = timeout_text
        self.message = None

    async def on_timeout(self):
        # Views with timeout=None never expire. For timed views, avoid editing a message
        # when no timeout notice was configured (used by persistent confirmations/battles).
        if not self.timeout_text:
            return
        msg = getattr(self, 'message', None)
        if msg is not None:
            try:
                await msg.edit(content=self.timeout_text, embed=None, view=None, attachments=[])
            except Exception:
                try:
                    await msg.edit(content=self.timeout_text, embed=None, view=None)
                except Exception:
                    pass


class NPCMovePicker(TimedView):
    def __init__(self, battle):
        super().__init__(timeout=None, timeout_text='')
        self.battle=battle; self.uid=battle.uid
        for i,m in enumerate(battle.moves):
            button=discord.ui.Button(label=(('⚡ ' if m.get('_battle_kind')=='fast' else '🔋 ') + m['name'].replace('-', ' ').title())[:80],style=discord.ButtonStyle.primary, disabled=((m.get('_battle_kind')=='charged' and getattr(self.battle,'energy',0)<2) or (m.get('_battle_kind')=='fast' and getattr(self.battle,'energy',0)>=2)))
            async def pick(inter,index=i):
                if inter.user.id!=self.uid:return await inter.response.send_message('These moves are private to the trainer who opened this menu.',ephemeral=True)
                if self.battle.busy:return await inter.response.send_message('Wait for the current turn to finish.',ephemeral=True)
                self.battle.busy=True
                try:
                    await inter.response.edit_message(content=f'✅ Selected **{self.battle.moves[index]["name"].replace("-", " ").title()}**.',view=None)
                    await self.battle.turn(inter,self.battle.moves[index])
                except Exception as e:
                    if not inter.response.is_done():await inter.response.send_message(f'Battle error: `{e}`',ephemeral=True)
                finally:self.battle.busy=False
            button.callback=pick;self.add_item(button)


class EliteChargedMoveView(TimedView):
    """Dropdown to choose an Elite Charged TM move; only the owner can use it."""
    def __init__(self, owner_id, pokemon_id, item_key, pokemon_name, pool):
        super().__init__(timeout=180, timeout_text='⏰ This move-selection menu expired. Run !giveitem again.')
        self.owner_id=owner_id; self.pokemon_id=pokemon_id; self.item_key=item_key; self.pokemon_name=pokemon_name
        options=[discord.SelectOption(label=m['name'].replace('-', ' ').title()[:100], value=m['name']) for m in pool[:25]]
        self.select=discord.ui.Select(placeholder='Choose a Charged Move', min_values=1, max_values=1, options=options)
        self.select.callback=self.choose
        self.add_item(self.select)
    async def interaction_check(self, interaction):
        if interaction.user.id != self.owner_id:
            await interaction.response.send_message('This move selection belongs to another trainer.', ephemeral=True); return False
        return True
    async def choose(self, interaction):
        selected=self.select.values[0]
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            row=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(self.owner_id,self.item_key)).fetchone()
            owned=c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=?',(self.pokemon_id,self.owner_id)).fetchone()
            if not row or row[0]<1 or not owned:
                c.rollback()
                return await interaction.response.edit_message(content='❌ The Pokémon or Elite Charged TM is no longer available. Nothing changed.', view=None)
            c.execute('UPDATE pokemon SET charged_move=? WHERE instance_id=? AND user_id=?',(selected,self.pokemon_id,self.owner_id))
            c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=?',(self.owner_id,self.item_key))
            c.execute('DELETE FROM inventory WHERE user_id=? AND item=? AND amount<=0',(self.owner_id,self.item_key))
        await interaction.response.edit_message(content=f'✅ **{self.pokemon_name.title()}** learned **{selected.replace("-", " ").title()}** using Elite Charged TM.', view=None)


class PartySwitchPicker(TimedView):
    """Private dropdown for choosing a living teammate during a boss/raid battle."""
    def __init__(self, battle):
        super().__init__(timeout=120, timeout_text='⏰ Switch menu expired. Click Switch Pokémon again.')
        self.battle=battle; self.uid=battle.uid
        available=[r for r in battle.party if r[0]!=battle.row[0] and r[8]>0]
        options=[discord.SelectOption(label=f'{r[3].title()} Lv.{r[4]}', description=f'HP {r[8]}/{r[9]}', value=str(i)) for i,r in enumerate(battle.party) if r in available][:25]
        if options:
            select=discord.ui.Select(placeholder='Select a Pokémon to switch in',min_values=1,max_values=1,options=options)
            select.callback=self.choose
            self.add_item(select)
    async def choose(self, interaction):
        if interaction.user.id!=self.uid:
            return await interaction.response.send_message('This switch menu belongs to another trainer.',ephemeral=True)
        if self.battle.busy:
            return await interaction.response.send_message('Wait for the turn to finish.',ephemeral=True)
        index=int(interaction.data['values'][0])
        target=self.battle.party[index]
        if target[8]<=0 or target[0]==self.battle.row[0]:
            return await interaction.response.send_message('That Pokémon cannot be switched in. Choose a healthy teammate.',ephemeral=True)
        await interaction.response.defer()
        await self.battle.perform_switch(target)
        try: await interaction.edit_original_response(content=f'✅ Switched to **{target[3].title()}**.',view=None)
        except Exception: pass


async def send_developer_log(bot, category, title, description, *, guild=None, user=None):
    """Send only meaningful successful events to globally configured developer logs.

    Developer log channels are stored under guild_id=0 so events from any server
    where PokéVanta is installed can reach the developer-configured log channels.
    """
    key = {'pokemon': 'log_channel_pokemon', 'trading': 'log_channel_trading', 'coins': 'log_channel_coins'}.get(category)
    if not key or bot is None:
        return
    try:
        with db() as c:
            row = c.execute('SELECT value FROM cv_settings WHERE guild_id=0 AND key=?', (key,)).fetchone()
        if not row:
            return
        channel_id = int(row[0])
        channel = bot.get_channel(channel_id)
        if channel is None:
            try:
                channel = await bot.fetch_channel(channel_id)
            except (discord.NotFound, discord.Forbidden, discord.HTTPException, ValueError):
                return
        colors = {'pokemon': discord.Color.gold(), 'trading': discord.Color.blurple(), 'coins': discord.Color.green()}
        e = discord.Embed(title=title, description=description[:4000], color=colors.get(category, discord.Color.blurple()), timestamp=discord.utils.utcnow())
        if guild is not None:
            e.add_field(name='Server', value=f'{discord.utils.escape_markdown(guild.name)[:100]} (`{guild.id}`)', inline=False)
        if user is not None:
            e.add_field(name='Trainer', value=f'{discord.utils.escape_markdown(str(user))} (`{user.id}`)', inline=True)
        await channel.send(embed=e, allowed_mentions=discord.AllowedMentions.none())
    except Exception as exc:
        print(f'[DEVELOPER LOG ERROR] category={category}: {type(exc).__name__}: {exc}')


async def log_rare_shiny_event(guild, user, pokemon_name, action="caught", level=None, image_url=None):
    """Send shiny-only rare event logs to configured Pokémon and rare-spawn channels."""
    if guild is None or user is None:
        return
    try:
        with db() as c:
            settings = dict(c.execute('SELECT key,value FROM cv_settings WHERE guild_id=?', (guild.id,)).fetchall())
    except Exception:
        return
    level_text = f" · Level {int(level)}" if level is not None else ""
    # Global developer Pokémon log: only rare shiny acquisitions/wins, never routine commands.
    try:
        client = guild._state._get_client()
        details = f"**{discord.utils.escape_markdown(str(pokemon_name))}**{level_text}\n**Event:** {action.title()}"
        await send_developer_log(client, 'pokemon', '✨ Rare Shiny Pokémon Event', details, guild=guild, user=user)
    except Exception as exc:
        print(f'[POKEMON LOG DELIVERY ERROR] guild={guild.id}: {type(exc).__name__}: {exc}')
    # Public rare-spawn channel: intentionally concise, only shiny + who acquired it.
    rare_id = settings.get('rare_spawn_channel')
    rare_channel = guild.get_channel(int(rare_id)) if rare_id else None
    if rare_channel:
        e = discord.Embed(title='✨ Shiny Rare Spawn!',
                          description=f"**{discord.utils.escape_markdown(str(pokemon_name))}** was {action.lower()} by {user.mention}!",
                          color=discord.Color.gold(), timestamp=discord.utils.utcnow())
        if image_url:
            e.set_thumbnail(url=image_url)
        try:
            await rare_channel.send(embed=e, allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False))
        except (discord.Forbidden, discord.HTTPException) as exc:
            print(f'[RARESPAWN DELIVERY ERROR] guild={guild.id} channel={rare_id}: {type(exc).__name__}: {exc}')


class NPCBattleView(TimedView):
    def __init__(self,uid,row,enemy,boss=False,boss_shiny=False,active_boss_battles=None,raid=False):
        super().__init__(timeout=None, timeout_text=''); self.raid=raid; self.uid=uid; self.row=row; self.enemy=enemy; self.player_hp=row[8]; self.enemy_base_hp=max_hp(enemy,enemy['_level']); self.enemy_max_hp=self.enemy_base_hp*(4 if raid else 1); self.enemy_hp=self.enemy_max_hp; self.player_status=(row[11] or '') if len(row)>11 else ''; self.enemy_status=''; self.moves=[]; self.choice_lock=''; self.busy=False; self.boss=boss; self.boss_shiny=boss_shiny; self.party=[]; self.energy_by_pokemon={row[0]:0}; self.focus_sash_used=set(); self.active_boss_battles=active_boss_battles; self.trainer_mode=False; self.trainer_team=[]; self.trainer_index=0
    async def on_timeout(self):
        if self.boss and self.active_boss_battles is not None:
            self.active_boss_battles.discard(self.uid)
        await super().on_timeout()
    async def build(self):
        # Rebuild controls every turn so unavailable moves are disabled immediately.
        self.clear_items()
        self.moves=await saved_battle_moves(self.row)
        self.energy=getattr(self,'energy',0)
        if getattr(self,'trainer_mode',False):
            with db() as c:
                rows=c.execute('SELECT DISTINCT p.* FROM team t JOIN pokemon p ON p.instance_id=t.instance_id WHERE t.user_id=? AND p.hp>0 ORDER BY t.slot',(self.uid,)).fetchall()
            self.party=list(rows)
            for party_row in self.party: self.energy_by_pokemon.setdefault(party_row[0],0)
        elif self.boss or self.raid:
            party_table='raid_party' if self.raid else 'boss_party'
            with db() as c: rows=c.execute(f'SELECT p.* FROM {party_table} bp JOIN pokemon p ON p.instance_id=bp.instance_id WHERE bp.user_id=? ORDER BY bp.slot',(self.uid,)).fetchall()
            self.party=list(rows)
            for party_row in self.party: self.energy_by_pokemon.setdefault(party_row[0],0)
        # Put the actual available moves directly on the battle message.
        if self.player_hp > 0:
            for i,m in enumerate(self.moves):
                kind=m.get('_battle_kind','fast')
                locked=(kind=='charged' and self.energy<2) or (kind=='fast' and self.energy>=2)
                prefix='⚡ ' if kind=='fast' else '🔋 '
                button=discord.ui.Button(label=(prefix+m['name'].replace('-', ' ').title())[:80],style=discord.ButtonStyle.primary,disabled=locked,row=0 if i<5 else 1)
                async def pick(inter,index=i):
                    if inter.user.id!=self.uid:return await inter.response.send_message('This is not your battle.',ephemeral=True)
                    if self.busy:return await inter.response.send_message('Wait for the turn to finish.',ephemeral=True)
                    if self.player_hp<=0:return await inter.response.send_message('💥 This Pokémon fainted. Switch to a healthy teammate.',ephemeral=True)
                    move=self.moves[index]
                    if (move.get('_battle_kind')=='charged' and self.energy<2) or (move.get('_battle_kind')=='fast' and self.energy>=2):
                        return await inter.response.send_message('That move is not available yet.',ephemeral=True)
                    self.busy=True
                    try:
                        # Acknowledge immediately to keep turns responsive and avoid Discord interaction timeouts.
                        await inter.response.defer()
                        await self.turn(inter,move)
                    except Exception as e:
                        if not inter.response.is_done(): await inter.response.send_message(f'Battle error: `{e}`',ephemeral=True)
                        else: print(f'Battle turn failed: {e!r}')
                    finally:self.busy=False
                button.callback=pick; self.add_item(button)
        if self.boss or self.raid or getattr(self,'trainer_mode',False):
            healthy=[r for r in self.party if r[0]!=self.row[0] and r[8]>0]
            if healthy:
                switch=discord.ui.Button(label='Switch Pokémon',style=discord.ButtonStyle.secondary,row=2 if self.player_hp>0 else 0,emoji='🔄')
                async def open_switch(inter):
                    if inter.user.id!=self.uid:return await inter.response.send_message('This is not your battle.',ephemeral=True)
                    if self.busy:return await inter.response.send_message('Wait for the turn to finish.',ephemeral=True)
                    await inter.response.send_message('Select the healthy Pokémon to switch in:',view=PartySwitchPicker(self),ephemeral=True)
                switch.callback=open_switch; self.add_item(switch)
    def switch_cb(self,i):
        async def f(inter):
            if inter.user.id!=self.uid:return await inter.response.send_message('This is not your battle.',ephemeral=True)
            if self.busy:return await inter.response.send_message('Wait for the turn to finish.',ephemeral=True)
            await self.perform_switch(self.party[i], interaction=inter)
        return f
    async def perform_switch(self,target,interaction=None):
        if target[0]==self.row[0]:
            if interaction and not interaction.response.is_done():
                return await interaction.response.send_message('Choose a different, healthy teammate.',ephemeral=True)
            return
        # Party rows are snapshots. Re-read the selected teammate after saving the
        # outgoing Pokémon so switching back later cannot restore stale full HP.
        with db() as c:
            c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=? AND user_id=?',
                      (self.player_hp,self.player_status,self.row[0],self.uid))
            fresh_target=c.execute('SELECT * FROM pokemon WHERE instance_id=? AND user_id=?',
                                   (target[0],self.uid)).fetchone()
        if not fresh_target or fresh_target[8]<=0:
            if interaction and not interaction.response.is_done():
                return await interaction.response.send_message('That teammate is no longer available or has fainted. Choose another healthy Pokémon.',ephemeral=True)
            return
        target=fresh_target
        self.energy_by_pokemon[self.row[0]]=self.energy
        self.row=target; self.player_hp=target[8]; self.player_status=(target[11] or '') if len(target)>11 else ''
        self.energy=self.energy_by_pokemon.get(target[0],0); self.moves=await saved_battle_moves(target)
        for item in list(self.children): self.remove_item(item)
        await self.build()
        switch_title = '🌟 Raid Battle' if self.raid else ('🔥 Legendary Battle' if self.boss else (getattr(self,'trainer_label','Trainer Battle') if getattr(self,'trainer_mode',False) else 'Battle'))
        em=discord.Embed(title=f'{switch_title} — Pokémon switched!',description=f'**Active:** {target[3].title()} Lv.{target[4]}\nHP {hp_bar(self.player_hp,target[9])}\nStatus: **{status_label(self.player_status)}**\n**Opponent:** {display_name(self.enemy)} Lv.{self.enemy["_level"]}\nHP {hp_bar(self.enemy_hp,self.enemy_max_hp)}\nStatus: **{status_label(self.enemy_status)}**\n🎙️ **Commentator:** {target[3].title()} enters the arena. Use the move buttons below, or Switch Pokémon to select a healthy teammate.')
        boss_art = None
        try:
            boss_art = await battle_sprite_file(self.enemy, shiny=bool(getattr(self, 'boss_shiny', False) or self.enemy.get('_shiny') or self.enemy.get('shiny')), radiant=bool(self.enemy.get('_radiant') or self.enemy.get('radiant')))
            em.set_image(url=f'attachment://{boss_art.filename}')
        except Exception as exc:
            print(f'RADIANTDEX battle-switch artwork failed: {exc!r}')
        if self.message is not None:
            await self.message.edit(embed=em, attachments=[boss_art] if boss_art else [], view=self)
        if interaction is not None and not interaction.response.is_done(): await interaction.response.send_message(f'✅ Switched to **{target[3].title()}**.',ephemeral=True)
    def cb(self,i):
        async def f(inter):
            if inter.user.id!=self.uid:return await inter.response.send_message('This is not your battle.',ephemeral=True)
            if self.busy:return await inter.response.send_message('Wait for the turn.',ephemeral=True)
            if self.player_hp<=0:return await inter.response.send_message('💥 This Pokémon has fainted and cannot move. Switch to a teammate.',ephemeral=True)
            self.busy=True
            try: await self.turn(inter,self.moves[i])
            except Exception as e:
                if not inter.response.is_done(): await inter.response.send_message(f'Battle error: `{e}`',ephemeral=True)
            finally:self.busy=False
        return f
    async def update_battle(self, inter, **kwargs):
        if kwargs.get('view', 'keep') is self and self.message is not None:
            await self.build()
        if self.message is not None:
            content = kwargs.get('content')
            view = kwargs.get('view', self)
            if content is not None:
                lower_content = str(content).lower()
                is_defeat = any(marker in lower_content for marker in ('**defeat!**', 'raid failed', 'boss challenge lost'))
                is_victory = any(marker in lower_content for marker in ('victory', 'won the', 'you obtained', 'raid victory'))
                if view is None and (is_defeat or is_victory):
                    title = '💥 Battle Defeat' if is_defeat else '🏆 Battle Victory'
                    color = discord.Color.red() if is_defeat else discord.Color.gold()
                    if is_defeat:
                        if 'raid failed' in lower_content:
                            content = '💥 **Defeat!** The raid battle is over. Your Raid Pass was spent, and no rewards were granted.'
                        elif 'boss challenge lost' in lower_content:
                            content = '💥 **Defeat!** The legendary escaped. No rewards were granted. You are back to normal `!hunt` encounters; complete 10 more hunts to trigger another boss challenge.'
                        else:
                            content = '💥 **Defeat!** Your team was defeated. No rewards were granted. Heal your Pokémon and try again.'
                else:
                    title = '🌟 Shiny Raid Battle' if self.raid else ('🔥 Legendary Boss Battle' if self.boss else (getattr(self, 'trainer_label', 'Trainer Battle') if getattr(self, 'trainer_mode', False) else '⚔️ Pokémon Battle Arena'))
                    color = discord.Color.dark_red() if self.boss else discord.Color.red()
                e = discord.Embed(title=title, description=str(content)[:4096], color=color)
                own = await pokemon_data(self.row[2])
                own_art_files = []
                try:
                    own_art = await battle_sprite_file(
                        own,
                        shiny=bool(len(self.row) > 6 and self.row[6]),
                        radiant=bool(len(self.row) > 12 and self.row[12])
                    )
                    if own_art:
                        e.set_thumbnail(url=f'attachment://{own_art.filename}')
                        own_art_files.append(own_art)
                except Exception as exc:
                    print(f'Battle player artwork failed: {exc!r}')
                try:
                    enemy_art = await battle_sprite_file(
                        self.enemy,
                        shiny=bool(getattr(self, 'boss_shiny', False) or self.enemy.get('_shiny') or self.enemy.get('shiny')),
                        radiant=bool(self.enemy.get('_radiant') or self.enemy.get('radiant'))
                    )
                    if enemy_art:
                        e.set_image(url=f'attachment://{enemy_art.filename}')
                        own_art_files.append(enemy_art)
                except Exception as exc:
                    print(f'Battle opponent artwork failed: {exc!r}')
                await self.message.edit(content=None, embed=e, attachments=own_art_files, view=view)
            elif view is None:
                await self.message.edit(content=None, view=None)
            else:
                await self.message.edit(**kwargs)
        if kwargs.get('view', 'keep') is None:
            ACTIVE_VIEWS.pop(self.uid, None)
            if self.boss and self.active_boss_battles is not None:
                self.active_boss_battles.discard(self.uid)

    async def _advance_rpg_opponent(self, inter, msg):
        if not getattr(self, 'trainer_mode', False):
            return False
        team = getattr(self, 'trainer_team', [])
        next_index = getattr(self, 'trainer_index', 0) + 1
        if self.player_hp <= 0 and not any(r[0] != self.row[0] and r[8] > 0 for r in self.party):
            await self.update_battle(inter, content='💥 **Defeat!** Your active Pokémon fainted before the opposing team was cleared, and no healthy teammate remains. Heal your team and try again.', view=None)
            return True
        if next_index < len(team):
            self.trainer_index = next_index
            self.enemy = team[next_index]
            self.enemy_base_hp = max_hp(self.enemy, self.enemy['_level'])
            self.enemy_max_hp = self.enemy_base_hp
            self.enemy_hp = self.enemy_max_hp
            self.enemy_status = ''
            self.moves = await saved_battle_moves(self.row)
            await self.update_battle(inter, content=(f'🏅 **{getattr(self, "trainer_label", "Trainer")}** sent out '
                f'**{display_name(self.enemy)}** Lv.{self.enemy["_level"]}!\n{msg}\n\n'
                f'Your Pokémon: {hp_bar(self.player_hp,self.row[9])}\n'
                f'Opponent: {hp_bar(self.enemy_hp,self.enemy_max_hp)}'), view=self)
            return True
        callback = getattr(self, 'trainer_complete_callback', None)
        if callback and not getattr(self, 'trainer_rewards_done', False):
            self.trainer_rewards_done = True
            try:
                await callback(inter)
            except Exception as exc:
                print(f'[RPG ENCOUNTER REWARD ERROR] user={self.uid}: {exc!r}')
        return False

    async def turn(self,inter,move):
        p=await pokemon_data(self.row[2]); msg=''
        held=(self.row[10] or '') if len(self.row)>10 else ''
        enemyheld=self.enemy.get('_held_item','')
        move_name=move.get('name','').lower()
        battle_kind=move.get('_battle_kind','fast')
        if battle_kind=='charged' and self.energy<2: return await self.update_battle(inter,content='🔋 Your Charged Move is not ready. Use two Fast Moves first.')
        if battle_kind=='fast' and self.energy>=2: return await self.update_battle(inter,content='⚡ You have used two Fast Moves. Your Fast Move is locked until you use your Charged Move!')
        if battle_kind=='charged': self.energy=0
        else: self.energy=min(2,self.energy+1)
        self.energy_by_pokemon[self.row[0]]=self.energy
        healing_moves={'recover','roost','moonlight','synthesis','soft-boiled','slack-off','shore-up'}
        if move_name in healing_moves:
            before=self.player_hp
            heal=max(1,int(self.row[9]*0.5))
            self.player_hp=min(self.row[9],self.player_hp+heal)
            restored=self.player_hp-before
            msg=f'💚 **{self.row[3].title()}** used **{move_name.replace("-"," " ).title()}** and recovered **{restored} HP**!\nYour HP: {hp_bar(self.player_hp,self.row[9])}\n🎙️ **Commentator:** A timely recovery! {self.row[3].title()} regains its strength.'
        elif random.randint(1,100)>(move.get('accuracy') or 100): msg=f'💨 **{move["name"].title()}** missed!\n{battle_commentary(self.row[3], move, 0)}'
        else:
            dmg,eff,crit=calc_damage(p,self.enemy,move,self.row[4],attacker_ivs=pokemon_ivs(self.row),attacker_radiant=bool(len(self.row)>12 and self.row[12]))
            with db() as mega_conn:
                mega_active=mega_conn.execute('SELECT instance_id FROM pv_mega_active WHERE user_id=?',(self.uid,)).fetchone()
                mega_boost=bool(mega_active and int(mega_active[0])==int(self.row[0]))
            if mega_boost: dmg=int(dmg*1.25)
            dmg=int(dmg*held_damage_multiplier(held,move,eff))
            if self.raid: dmg=max(1,int(dmg*0.65))  # Raid bosses have raid-scale durability.
            # Simple species abilities with direct battle impact; Pokédex displays the full ability list.
            ability_names={a['ability']['name'] for a in p.get('abilities',[])}
            if 'adaptability' in ability_names and move.get('type',{}).get('name') in [t['type']['name'] for t in p['types']]: dmg=int(dmg*1.15)
            if 'huge-power' in ability_names or 'pure-power' in ability_names: dmg=int(dmg*1.15)
            dmg=max(1,int(dmg*held_incoming_multiplier(enemyheld,move)))
            if enemyheld=='focus-sash' and self.enemy_hp>=self.enemy_max_hp and dmg>=self.enemy_hp: dmg=max(0,self.enemy_hp-1)
            self.enemy_hp=max(0,self.enemy_hp-dmg)
            if enemyheld=='rocky-helmet' and dmg>0:self.player_hp=max(0,self.player_hp-max(1,int(dmg*.08)))
            status_msg=''
            inflicted=status_from_move(move)
            if inflicted and enemyheld!='safety-goggles' and not self.enemy_status:
                self.enemy_status=inflicted; status_msg=f'\n🧪 {display_name(self.enemy)} is now **{status_label(inflicted)}**!'
            if held=='shell-bell' and dmg>0:self.player_hp=min(self.row[9],self.player_hp+max(1,dmg//8))
            if held=='life-orb' and dmg>0:self.player_hp=max(0,self.player_hp-max(1,self.row[9]//10))
            msg=f'⚔️ **{move["name"].replace("-"," ").title()}** dealt **{dmg}** damage!'+status_msg
            if crit:msg+=' 💥 Critical hit!'
            if eff>1:msg+=' Super effective!'
            elif 0<eff<1:msg+=' Not very effective...'
            elif eff==0:msg+=' No effect!'
            msg += '\n' + battle_commentary(self.row[3], move, dmg, eff, crit, inflicted if inflicted and not status_msg == '' else '')
        if self.enemy_hp<=0:
            if await self._advance_rpg_opponent(inter, msg): return
            with db() as mega_conn: mega_conn.execute('DELETE FROM pv_mega_active WHERE user_id=?',(self.uid,))
            # Commit the active Pokémon's final HP/status on every completed battle,
            # regardless of whether the encounter was a regular, legendary, or raid battle.
            with db() as c:
                c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=? AND user_id=?',
                          (max(0, min(self.row[9], self.player_hp)), self.player_status or '', self.row[0], self.uid))
            x=random.randint(40,90);loot=grant_battle_reward(self.uid,xp=x)
            if self.raid:
                pv_record_activity(self.uid,'raid_win',1,getattr(inter.guild,'id',None))
            elif self.boss:
                pv_record_activity(self.uid,'legendary_win',1,getattr(inter.guild,'id',None))
            else:
                pv_record_activity(self.uid,'win',1,getattr(inter.guild,'id',None))
                pv_candy_quest_progress(self.uid, 'win')
            if self.raid:
                # Raid instructions promise 50 Rare Candies; grant them on every raid win.
                change_item(self.uid, 'rare-candy', 50)
                boss_level=int(self.enemy['_level']); caught_level=max(1,min(300,boss_level-75)); mh=max_hp(self.enemy,caught_level)
                with db() as c:
                    cur=c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp) VALUES(?,?,?,?,?,?,?)',(self.uid,self.enemy['id'],self.enemy['name'],caught_level,1,mh,mh)); iid=cur.lastrowid
                    rare_saved=bool(c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=? AND unclaimed=1',(iid,self.uid)).fetchone())
                    
                    c.execute('DELETE FROM raid_encounters WHERE user_id=?',(self.uid,)); c.execute('DELETE FROM raid_party WHERE user_id=?',(self.uid,))
                if self.active_boss_battles is not None:self.active_boss_battles.discard(self.uid)
                if inter.guild:
                    await log_rare_shiny_event(inter.guild, inter.user, display_name(self.enemy), action='won', level=caught_level, image_url=sprite(self.enemy, shiny=True))
                rare_note=f'📥 Saved in `!unclaimed` · Unclaimed ID `{iid}`.' if rare_saved else '⚠️ Unclaimed Storage was full (10/10), so the shiny boss vanished.'
                prize_text=(f'🎁 Random battle drop: **{loot}**' if loot else '🎁 Daily random battle-drop limit reached (5/5).')
                return await self.update_battle(inter,content=f'🏆 **RAID VICTORY!**\n{msg}\n\n✨ Shiny **{display_name(self.enemy)}** Lv.{caught_level} defeated!\n{rare_note}\n🍬 **+50 Rare Candies**\n{prize_text} • ⭐ +{x} XP',view=None)
            if self.boss:
                with db() as storage_conn:
                    owned_count, storage_capacity = pokemon_storage_status(storage_conn, self.uid)
                    if not self.boss_shiny and owned_count >= storage_capacity:
                        storage_conn.execute('DELETE FROM boss_encounters WHERE user_id=?', (self.uid,))
                        storage_conn.execute('DELETE FROM boss_party WHERE user_id=?', (self.uid,))
                        if self.active_boss_battles is not None: self.active_boss_battles.discard(self.uid)
                        return await self.update_battle(inter, content='🏆 **LEGENDARY VICTORY!**\nYour Pokémon Storage is full, so the boss Pokémon could not be added to your box. Your battle is complete.\n' + pokemon_storage_full_message(owned_count, storage_capacity), view=None)
                mh=self.enemy_max_hp
                with db() as c:
                    cur=c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp) VALUES(?,?,?,?,?,?,?)',(self.uid,self.enemy['id'],self.enemy['name'],self.enemy['_level'],int(self.boss_shiny),mh,mh)); iid=cur.lastrowid
                    boss_row=c.execute('SELECT unclaimed FROM pokemon WHERE instance_id=? AND user_id=?',(iid,self.uid)).fetchone()
                    boss_unclaimed=bool(boss_row and boss_row[0])
                    box_id=assign_box_id(c,self.uid,iid) if boss_row else None
                    if boss_row and not boss_unclaimed and not c.execute('SELECT 1 FROM team WHERE user_id=?',(self.uid,)).fetchone(): c.execute('INSERT OR REPLACE INTO team(user_id,slot,instance_id) VALUES(?,?,?)',(self.uid,1,iid))
                    c.execute('DELETE FROM boss_encounters WHERE user_id=?',(self.uid,))
                    c.execute('DELETE FROM boss_party WHERE user_id=?',(self.uid,))
                if self.active_boss_battles is not None:self.active_boss_battles.discard(self.uid)
                if self.boss_shiny and inter.guild:
                    await log_rare_shiny_event(inter.guild, inter.user, display_name(self.enemy), action='won', level=self.enemy.get('_level'), image_url=sprite(self.enemy, shiny=True))
                jackpot=1_000_000 if self.boss_shiny else 0
                if jackpot:
                    add_progress(self.uid, xp=500, coins=jackpot)
                    if inter.guild:
                        await send_developer_log(inter.client, 'coins', '🎰 Legendary Battle Jackpot Paid', f'<@{self.uid}> defeated shiny legendary **{display_name(self.enemy)}**.\n**Result:** +{jackpot:,} VantaCoins and +500 bonus XP.', guild=inter.guild, user=inter.user)
                jackpot_text=f'\n\n🎰 JACKPOT! **+{jackpot:,} VantaCoins** and **+500 bonus XP**!' if jackpot else ''
                if boss_unclaimed:
                    boss_storage_note=f'📥 Saved in `!unclaimed` · Unclaimed ID `{iid}`.'
                elif not boss_row:
                    boss_storage_note='⚠️ Unclaimed Storage was full (10/10), so the Shiny/Radiant reward vanished.'
                else:
                    boss_storage_note=f'Box ID `{box_id}`.'
                prize_text=(f'🎁 Random battle drop: **{loot}**' if loot else '🎁 Daily random battle-drop limit reached (5/5).')
                return await self.update_battle(inter, content=f'🏆 <@{self.uid}> won the legendary fight!\n{msg}\n\n🎉 You obtained {"✨ SHINY " if self.boss_shiny else ""}**{display_name(self.enemy)}** Lv. {self.enemy["_level"]}!\n{boss_storage_note}\n{prize_text} • ⭐ +{x} XP{jackpot_text}',view=None)
            prize_text=(f'🎁 Prize: **{loot}** • ⭐ +{x} XP' if loot else '🎁 Daily battle prize limit reached (5/5); battle completed with no prize.')
            return await self.update_battle(inter, content=f'🏆 **Victory!**\n{msg}\n\nYour Pokémon: {hp_bar(self.player_hp,self.row[9])}\nOpponent: {hp_bar(self.enemy_hp,self.enemy_max_hp)}\n\n{prize_text} • ⭐ +{x} XP',view=None)
        self.enemy_hp, tickmsg=status_tick(self.enemy_status,self.enemy_hp,self.enemy_max_hp)
        if tickmsg: msg+='\n'+tickmsg
        if self.enemy_hp<=0:
            if await self._advance_rpg_opponent(inter, msg): return
            with db() as mega_conn: mega_conn.execute('DELETE FROM pv_mega_active WHERE user_id=?',(self.uid,))
            with db() as c:
                c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=? AND user_id=?',
                          (max(0,min(self.row[9],self.player_hp)),self.player_status or '',self.row[0],self.uid))
            x=random.randint(40,90);loot=grant_battle_reward(self.uid,xp=x)
            if self.raid:
                pv_record_activity(self.uid,'raid_win',1,getattr(inter.guild,'id',None))
            elif self.boss:
                pv_record_activity(self.uid,'legendary_win',1,getattr(inter.guild,'id',None))
            else:
                pv_record_activity(self.uid,'win',1,getattr(inter.guild,'id',None))
                pv_candy_quest_progress(self.uid, 'win')
            if self.raid:
                # Raid instructions promise 50 Rare Candies; grant them on every raid win.
                change_item(self.uid, 'rare-candy', 50)
                boss_level=int(self.enemy['_level']); caught_level=max(1,min(300,boss_level-75)); mh=max_hp(self.enemy,caught_level)
                with db() as c:
                    cur=c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp) VALUES(?,?,?,?,?,?,?)',(self.uid,self.enemy['id'],self.enemy['name'],caught_level,1,mh,mh)); iid=cur.lastrowid
                    rare_saved=bool(c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=? AND unclaimed=1',(iid,self.uid)).fetchone())
                    
                    c.execute('DELETE FROM raid_encounters WHERE user_id=?',(self.uid,)); c.execute('DELETE FROM raid_party WHERE user_id=?',(self.uid,))
                if self.active_boss_battles is not None:self.active_boss_battles.discard(self.uid)
                if inter.guild:
                    await log_rare_shiny_event(inter.guild, inter.user, display_name(self.enemy), action='won', level=caught_level, image_url=sprite(self.enemy, shiny=True))
                rare_note=f'📥 Saved in `!unclaimed` · Unclaimed ID `{iid}`.' if rare_saved else '⚠️ Unclaimed Storage was full (10/10), so the shiny boss vanished.'
                prize_text=(f'🎁 Random battle drop: **{loot}**' if loot else '🎁 Daily random battle-drop limit reached (5/5).')
                return await self.update_battle(inter,content=f'🏆 **RAID VICTORY!**\n{msg}\n\n✨ Shiny **{display_name(self.enemy)}** Lv.{caught_level} defeated!\n{rare_note}\n🍬 **+50 Rare Candies**\n{prize_text} • ⭐ +{x} XP',view=None)
            if self.boss and self.active_boss_battles is not None:self.active_boss_battles.discard(self.uid)
            prize_text=(f'🎁 Prize: **{loot}** • ⭐ +{x} XP' if loot else '🎁 Daily battle prize limit reached (5/5); battle completed with no prize.')
            return await self.update_battle(inter, content=f'🏆 **Victory!**\n{msg}\n\nYour Pokémon: {hp_bar(self.player_hp,self.row[9])}\nOpponent: {hp_bar(self.enemy_hp,self.enemy_max_hp)}\n\n{prize_text} • ⭐ +{x} XP',view=None)
        em=random.choice(await move_pool(self.enemy['name'],True)); em['power']=max(10,int((em.get('power') or 40)*(0.95 if self.raid else 0.55))); dmg,eff,crit=calc_damage(self.enemy,p,em,self.enemy['_level'],defender_ivs=pokemon_ivs(self.row),defender_level=self.row[4],defender_radiant=bool(len(self.row)>12 and self.row[12]));dmg=int(dmg*held_damage_multiplier(enemyheld,em,eff))
        if self.raid: dmg=max(1,int(dmg*1.35))  # Raid boss strikes are substantially stronger.
        dmg=max(1,int(dmg*held_incoming_multiplier(held,em)))
        if held=='focus-sash' and self.row[0] not in self.focus_sash_used and self.player_hp>=self.row[9] and dmg>=self.player_hp:
            dmg=max(0,self.player_hp-1); self.focus_sash_used.add(self.row[0])
            with db() as sash_conn: sash_conn.execute("UPDATE pokemon SET held_item='' WHERE instance_id=?",(self.row[0],))
            held=''
        if held=='rocky-helmet': self.enemy_hp=max(0,self.enemy_hp-max(1,int(dmg*.08)))
        self.player_hp=max(0,self.player_hp-dmg)
        if enemyheld=='shell-bell' and dmg>0:self.enemy_hp=min(self.enemy_max_hp,self.enemy_hp+max(1,dmg//8))
        if enemyheld=='life-orb' and dmg>0:self.enemy_hp=max(0,self.enemy_hp-max(1,self.enemy_max_hp//10))
        if enemyheld=='leftovers' and self.enemy_hp>0:self.enemy_hp=min(self.enemy_max_hp,self.enemy_hp+max(1,self.enemy_max_hp//16))
        inflicted=status_from_move(em)
        if inflicted and not held_prevents_status(held) and not self.player_status:
            self.player_status=inflicted; msg+=f'\n🧪 **{self.row[3].title()}** is now **{status_label(inflicted)}**!'
        self.player_hp,tickmsg=status_tick(self.player_status,self.player_hp,self.row[9])
        if tickmsg: msg+='\n'+tickmsg
        if held=='leftovers' and self.player_hp>0:self.player_hp=min(self.row[9],self.player_hp+max(1,self.row[9]//16))
        msg+=f'\n🔥 **{display_name(self.enemy)}** used **{display_name(em)}** for **{dmg}** damage.'
        msg+='\n'+battle_commentary(self.enemy, em, dmg, eff, crit, inflicted if inflicted and not self.player_status == '' else '')
        if self.player_hp<=0:
            # Persist final HP and any status effect on defeat as well as victory.
            with db() as c:
                c.execute('UPDATE pokemon SET hp=0,status_condition=? WHERE instance_id=? AND user_id=?',
                          (self.player_status or '', self.row[0], self.uid))
            if (self.boss or self.raid or getattr(self,'trainer_mode',False)) and any(r[0]!=self.row[0] and r[8]>0 for r in self.party):
                for item in list(self.children): self.remove_item(item)
                await self.build()
                return await self.update_battle(inter, content=f'💥 **{self.row[3].title()} fainted!**\n{msg}\nUse **Switch Pokémon** and select a healthy teammate. Moves are unavailable until you switch.',view=self)
            with db() as mega_conn: mega_conn.execute('DELETE FROM pv_mega_active WHERE user_id=?',(self.uid,))
            if self.raid:
                with db() as c:
                    c.execute('DELETE FROM raid_encounters WHERE user_id=?',(self.uid,)); c.execute('DELETE FROM raid_party WHERE user_id=?',(self.uid,))
                if self.active_boss_battles is not None:self.active_boss_battles.discard(self.uid)
                return await self.update_battle(inter,content=f'💥 **Raid failed!**\n{msg}\n\nThe raid has ended. Your Raid Pass was spent, but no rewards were granted.',view=None)
            if self.boss:
                # A lost boss challenge is consumed: return to regular hunts, no retry.
                with db() as c:
                    c.execute('DELETE FROM boss_encounters WHERE user_id=?',(self.uid,))
                    c.execute('DELETE FROM boss_party WHERE user_id=?',(self.uid,))
                if self.active_boss_battles is not None:self.active_boss_battles.discard(self.uid)
                return await self.update_battle(inter, content=f'💥 **Boss challenge lost!**\n{msg}\n\nThe legendary escaped. You are back to normal `!hunt` encounters. Complete 10 more hunts to trigger another boss challenge.',view=None)
            return await self.update_battle(inter, content=f'💥 **Defeat!**\n{msg}\n\nYour Pokémon: {hp_bar(self.player_hp,self.row[9])}\nOpponent: {hp_bar(self.enemy_hp,self.enemy_max_hp)}\n\nUse `!useitem Potion <pokemon_id>` to heal HP.',view=None)
        with db() as c:c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=?',(self.player_hp,self.player_status,self.row[0]))
        await self.update_battle(inter, content=f'⚔️ **NPC Battle**\n{msg}\n\nYour Pokémon: {hp_bar(self.player_hp,self.row[9])}\nStatus: **{status_label(self.player_status)}**\n👾 Enemy: {hp_bar(self.enemy_hp,self.enemy_max_hp)}\nStatus: **{status_label(self.enemy_status)}**',view=self)

class PvPMovePicker(TimedView):
    """Ephemeral move menu: only the trainer who opened it can see/use these moves."""
    def __init__(self, battle, uid):
        super().__init__(timeout=None, timeout_text='')
        self.battle=battle; self.uid=uid
        for i,m in enumerate(battle.moves[uid]):
            button=discord.ui.Button(label=(('⚡ ' if m.get('_battle_kind')=='fast' else '🔋 ') + m['name'].replace('-', ' ').title())[:80], style=discord.ButtonStyle.primary, disabled=((m.get('_battle_kind')=='charged' and self.battle.energy[self.uid]<2) or (m.get('_battle_kind')=='fast' and self.battle.energy[self.uid]>=2)))
            async def pick(interaction, index=i):
                if interaction.user.id != self.uid:
                    return await interaction.response.send_message('These moves are private to the trainer who opened this menu.', ephemeral=True)
                if self.battle.over:
                    return await interaction.response.edit_message(content='This battle is already over.', view=None)
                row=self.battle.ra if self.uid==self.battle.a else self.battle.rb
                if self.battle.hp[self.uid]<=0:
                    return await interaction.response.edit_message(content='💥 Your Pokémon has fainted and cannot use another move.', view=None)
                held=(row[10] or '') if len(row)>10 else ''
                move_name=self.battle.moves[self.uid][index].get('name','').lower()
                if self.battle.moves[self.uid][index].get('_battle_kind')=='charged' and self.battle.energy[self.uid]<2:
                    return await interaction.response.send_message('🔋 Use two Fast Moves to charge this attack.',ephemeral=True)
                move_label=self.battle.moves[self.uid][index]["name"].replace('-', ' ').title()
                # Acknowledge immediately so later battle/API work cannot trigger an interaction timeout.
                await interaction.response.defer()
                try:
                    await interaction.edit_original_response(content=f'✅ You selected **{move_label}**.', view=None)
                except Exception as exc:
                    print(f'PvP picker response update failed for {self.uid}: {exc!r}')
                try:
                    await self.battle.submit_move(self.uid, index)
                except Exception as exc:
                    print(f'PvP move resolution failed: {exc!r}')
                    self.battle.last_text='⚠️ A temporary battle update error occurred. Please try choosing a move again.'
                    try:
                        if self.battle.message:
                            await self.battle.message.edit(embed=await self.battle.make_embed(), attachments=getattr(self.battle,'radiant_art_files',[]), view=self.battle.view())
                    except Exception as update_exc:
                        print(f'PvP recovery update failed: {update_exc!r}')
            button.callback=pick; self.add_item(button)

class PvPBattle:
    def __init__(self,a,b,ra,rb): self.a=a;self.b=b;self.ra=ra;self.rb=rb;self.hp={a:ra[8],b:rb[8]};self.status={a:(ra[11] or ''),b:(rb[11] or '')};self.moves={};self.energy={a:0,b:0};self.picks={};self.choice_locks={};self.focus_sash_used=set();self.message=None;self.lock=asyncio.Lock();self.over=False;self.last_text='🎙️ **Commentator:** The trainers step into the arena—this battle is underway!'
    async def setup(self):
        for uid,row in [(self.a,self.ra),(self.b,self.rb)]:self.moves[uid]=await saved_battle_moves(row)
    async def render(self):
        lines=[f'⚔️ **Pokémon Trainer Battle** <@{self.a}> vs <@{self.b}>','',f'🔴 **{self.ra[3].title()}** Lv.{self.ra[4]} — {hp_bar(self.hp[self.a],self.ra[9])}\nStatus: **{status_label(self.status[self.a])}**',f'🔵 **{self.rb[3].title()}** Lv.{self.rb[4]} — {hp_bar(self.hp[self.b],self.rb[9])}\nStatus: **{status_label(self.status[self.b])}**','',f'🎮 Moves selected: **{len(self.picks)}/2**',self.last_text,'Choose Move opens your private move buttons so the other trainer cannot see your selection.']
        return '\n'.join(lines)
    async def make_embed(self):
        e=discord.Embed(title='⚔️ Pokémon Battle Arena', description=await self.render(), color=discord.Color.red())
        da=await pokemon_data(self.ra[2]); dbb=await pokemon_data(self.rb[2])
        self.radiant_art_files=[]
        try:
            left_art=await battle_sprite_file(da, shiny=bool(len(self.ra)>6 and self.ra[6]), radiant=bool(len(self.ra)>12 and self.ra[12]))
            e.set_thumbnail(url=f'attachment://{left_art.filename}')
            self.radiant_art_files.append(left_art)
        except Exception as exc:
            print(f'RADIANTDEX PvP challenger artwork failed: {exc!r}')
        try:
            right_art=await battle_sprite_file(dbb, shiny=bool(len(self.rb)>6 and self.rb[6]), radiant=bool(len(self.rb)>12 and self.rb[12]))
            e.set_image(url=f'attachment://{right_art.filename}')
            self.radiant_art_files.append(right_art)
        except Exception as exc:
            print(f'RADIANTDEX PvP opponent artwork failed: {exc!r}')
        e.set_footer(text='Left sprite: challenger • Main sprite: opponent')
        return e
    def view(self):
        v=TimedView(timeout=None, timeout_text='')
        button=discord.ui.Button(label='Choose Move',style=discord.ButtonStyle.primary,disabled=(self.hp[self.a]<=0 or self.hp[self.b]<=0))
        async def open_picker(interaction):
            trainer=interaction.user.id
            if trainer not in (self.a,self.b):
                return await interaction.response.send_message('Only the two trainers can choose a move.', ephemeral=True)
            if self.over:
                return await interaction.response.send_message('This battle is over.', ephemeral=True)
            if trainer in self.picks:
                return await interaction.response.send_message('You already chose a move this turn. Wait for the other trainer.', ephemeral=True)
            await interaction.response.send_message('Choose one of your Pokémon’s moves (only you can see this menu):', view=PvPMovePicker(self,trainer), ephemeral=True)
        button.callback=open_picker;v.add_item(button)
        return v
    async def submit_move(self,uid,index):
        async with self.lock:
            if self.over or uid in self.picks:return
            self.picks[uid]=index
            if len(self.picks)<2:
                self.last_text=f'<@{uid}> has locked in a move. Waiting for the other trainer…'
                try:
                    await self.message.edit(embed=await self.make_embed(),attachments=getattr(self,'radiant_art_files',[]),view=self.view())
                except Exception as exc:
                    print(f'PvP waiting-state update failed: {exc!r}')
                    await self.message.edit(content=await self.render(), embed=None, attachments=[], view=self.view())
                return
            await self.resolve()
    async def resolve(self):
        speeds={}
        for uid in (self.a,self.b):
            row=self.ra if uid==self.a else self.rb
            speeds[uid]=iv_adjusted_stats(await pokemon_data(row[2]),pokemon_ivs(row),row[4]).get('speed',0)*(1.5 if len(row)>10 and row[10]=='choice-scarf' else 1)
        order=sorted([self.a,self.b],key=lambda u:speeds[u],reverse=True)
        # Keep action messages visible in the public battle log, but never reveal a move before both trainers have selected.
        log=[]
        for uid in order:
            if self.hp[uid]<=0:continue
            opp=self.b if uid==self.a else self.a; row=self.ra if uid==self.a else self.rb; orow=self.rb if uid==self.a else self.ra
            attacker=await pokemon_data(row[2]); defender=await pokemon_data(orow[2]); move=self.moves[uid][self.picks[uid]]
            if move.get('_battle_kind')=='charged':
                if self.energy[uid] < 2:
                    self.picks = {}
                    self.last_text = '🔋 Charged Move is not ready; use two Fast Moves first.'
                    await self.message.edit(embed=await self.make_embed(), attachments=getattr(self,'radiant_art_files',[]), view=self.view())
                    return
                self.energy[uid]=0
            else:
                if self.energy[uid] >= 2:
                    self.picks = {}
                    self.last_text = '⚡ Two Fast Moves used! The Fast Move is locked until you use your Charged Move.'
                    await self.message.edit(embed=await self.make_embed(), attachments=getattr(self,'radiant_art_files',[]), view=self.view())
                    return
                self.energy[uid]=min(2,self.energy[uid]+1)
            held=(row[10] or '') if len(row)>10 else ''
            enemyheld=(orow[10] or '') if len(orow)>10 else ''
            move_name=move.get('name','').lower()
            healing_moves={'recover','roost','moonlight','synthesis','soft-boiled','slack-off','shore-up'}
            if move_name in healing_moves:
                before=self.hp[uid]; maximum=row[9]; self.hp[uid]=min(maximum,self.hp[uid]+max(1,int(maximum*0.5))); restored=self.hp[uid]-before
                log.append(f'💚 **{row[3].title()}** used **{move_name.replace("-"," " ).title()}** and recovered **{restored} HP**!\nHP: {hp_bar(self.hp[uid],maximum)}\n🎙️ **Commentator:** A timely recovery! {row[3].title()} regains its strength.')
                if held=='leftovers' and self.hp[uid]>0:self.hp[uid]=min(row[9],self.hp[uid]+max(1,row[9]//16))
                continue
            if random.randint(1,100)>(move.get('accuracy') or 100):
                log.append(f'💨 **{row[3].title()}** used **{move["name"].title()}**, but missed!\n{battle_commentary(row[3], move, 0)}')
                if held=='leftovers' and self.hp[uid]>0:self.hp[uid]=min(row[9],self.hp[uid]+max(1,row[9]//16))
                continue
            before_hp=self.hp[opp]
            dmg,eff,crit=calc_damage(attacker,defender,move,row[4],attacker_ivs=pokemon_ivs(row),defender_ivs=pokemon_ivs(orow),defender_level=orow[4],attacker_radiant=bool(len(row)>12 and row[12]),defender_radiant=bool(len(orow)>12 and orow[12]));dmg=int(dmg*held_damage_multiplier(held,move,eff))
            dmg=max(1,int(dmg*held_incoming_multiplier(enemyheld,move)))
            if enemyheld=='focus-sash' and opp not in self.focus_sash_used and self.hp[opp]>=orow[9] and dmg>=self.hp[opp]:
                dmg=max(0,self.hp[opp]-1); self.focus_sash_used.add(opp)
                with db() as sash_conn: sash_conn.execute("UPDATE pokemon SET held_item='' WHERE instance_id=?",(orow[0],))
            self.hp[opp]=max(0,self.hp[opp]-dmg)
            if held=='shell-bell' and dmg>0:self.hp[uid]=min(row[9],self.hp[uid]+max(1,dmg//8))
            if held=='life-orb' and dmg>0:self.hp[uid]=max(0,self.hp[uid]-max(1,row[9]//10))
            if enemyheld=='rocky-helmet' and dmg>0:self.hp[uid]=max(0,self.hp[uid]-max(1,int(dmg*.08)))
            if held=='leftovers' and self.hp[uid]>0:self.hp[uid]=min(row[9],self.hp[uid]+max(1,row[9]//16))
            inflicted=status_from_move(move)
            status_msg=''
            if inflicted and not held_prevents_status(enemyheld) and not self.status[opp]:
                self.status[opp]=inflicted
                status_msg=f' 🧪 {orow[3].title()} is now **{status_label(inflicted)}**!'
            extra=' 💥 Critical hit!' if crit else ''
            if eff>1:extra+=' It was super effective!'
            elif eff==0:extra+=' It had no effect!'
            elif eff<1:extra+=' It was not very effective.'
            log.append(f'⚔️ **{row[3].title()}** used **{move["name"].replace("-", " ").title()}** → **{dmg} damage**!{extra}{status_msg}\n{orow[3].title()} HP: {hp_bar(self.hp[opp],orow[9])} (−{before_hp-self.hp[opp]} HP)')
            log.append(battle_commentary(row[3], move, dmg, eff, crit, inflicted if inflicted and not status_msg == '' else ''))
            if self.hp[opp]<=0:break
        for uid in (self.a,self.b):
            self.hp[uid], tickmsg=status_tick(self.status[uid],self.hp[uid],(self.ra if uid==self.a else self.rb)[9])
            if tickmsg: log.append(f'<@{uid}>: {tickmsg}')
        self.picks={};winner=None
        if self.hp[self.a]<=0:winner=self.b
        elif self.hp[self.b]<=0:winner=self.a
        self.last_text='\n'.join(log)
        if winner:
            self.over=True;ACTIVE_VIEWS.pop(self.a,None);ACTIVE_VIEWS.pop(self.b,None);loser=self.b if winner==self.a else self.a;loot=grant_battle_reward(winner,xp=100); prize_text=(f'🎁 Random battle drop: **{loot}**' if loot else '🎁 Daily random battle-drop limit reached (5/5).');self.last_text+='\n\n'+f'🏆 **Victory!** <@{winner}> won the fight!\n💥 **Defeat!** <@{loser}> lost the battle.\n{prize_text} • ⭐ +100 XP'
            with db() as c:
                c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=?',(self.hp[self.a],self.status[self.a],self.ra[0]));c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=?',(self.hp[self.b],self.status[self.b],self.rb[0]))
            await self.message.edit(embed=await self.make_embed(),attachments=getattr(self,'radiant_art_files',[]),view=None)
        else:
            await self.message.edit(embed=await self.make_embed(),attachments=getattr(self,'radiant_art_files',[]),view=self.view())


async def battle_sprite_file(d, shiny=False, radiant=False):
    """Return the correct battle artwork for normal, Shiny, or Radiant Pokémon."""
    if radiant:
        try:
            return await radiant_sprite_file(d, require_archive=True)
        except (FileNotFoundError, OSError, zipfile.BadZipFile) as exc:
            print(f'RADIANTDEX battle artwork unavailable for {d.get("name")}: {exc!r}')
    url = sprite(d, shiny=bool(shiny))
    if not url and not shiny:
        url = sprite(d, shiny=False)
    if not url:
        return None
    safe_name = re.sub(r'[^a-zA-Z0-9-]+', '-', str(d.get('name', 'pokemon'))).strip('-') or 'pokemon'
    timeout = aiohttp.ClientTimeout(total=20)
    try:
        async with aiohttp.ClientSession(timeout=timeout) as session:
            async with session.get(url) as response:
                if response.status != 200:
                    return None
                data = await response.read()
                if not data:
                    return None
                extension = '.webp' if '.webp' in url.lower() else '.png'
                prefix = 'shiny-' if shiny else ''
                return discord.File(io.BytesIO(data), filename=f'{prefix}{safe_name}{extension}')
    except (aiohttp.ClientError, asyncio.TimeoutError) as exc:
        print(f'Battle sprite download failed for {d.get("name")}: {exc!r}')
        return None

stats_cache={}

class ShopView(TimedView):
    """Paged shop catalogue with globally hosted item artwork (no server emoji setup)."""
    ITEMS_PER_PAGE = 10

    def __init__(self, owner_id, category='all', guild=None):
        super().__init__(timeout=180, timeout_text='⏰ This menu timed out. Run the command again to reopen it.')
        self.owner_id = owner_id
        self.category = category
        self.guild = guild
        self.entries = [(pid, item) for pid, item in SHOP_ITEMS.items() if self.matches_category(item[0])]
        self.page = 0
        self.pages = max(1, (len(self.entries) + self.ITEMS_PER_PAGE - 1) // self.ITEMS_PER_PAGE)
        self.update_buttons()

    def matches_category(self, key):
        if self.category == 'potions':
            return key in {'potion', 'super-potion', 'hyper-potion', 'max-potion', 'full-restore'}
        if self.category == 'storage':
            return key == 'pokemon-storage'
        if self.category == 'held':
            return key not in {'potion', 'super-potion', 'hyper-potion', 'max-potion', 'full-restore', 'pokemon-storage'}
        return True

    def update_buttons(self):
        self.previous.disabled = self.page <= 0
        self.next.disabled = self.page >= self.pages - 1

    def make_embed(self):
        """Render one Discord embed containing up to ten shop items."""
        start = self.page * self.ITEMS_PER_PAGE
        current = self.entries[start:start + self.ITEMS_PER_PAGE]
        labels = {'all': 'All Items', 'potions': 'Potions', 'held': 'Held Items', 'storage': 'Storage Upgrades'}
        embed = discord.Embed(
            title=f'🛒 Poké Mart — {labels.get(self.category, "All Items")}',
            color=discord.Color.orange()
        )
        if not current:
            embed.description = 'No items found in this category.'
        else:
            lines = []
            for pid, (key, label, cost, desc, shortform) in current:
                # Use the actual uploaded Discord custom emoji for this item.
                # ITEM_EMOJI is populated from item_emojis.json by !setupitememojis;
                # do not replace a missing custom mapping with a generic Unicode emoji.
                saved_item_emoji = SHOP_ITEM_EMOJI.get(key) or ITEM_EMOJI.get(key)
                emoji_prefix = f'{saved_item_emoji} ' if saved_item_emoji else '▫️ '
                lines.append(
                    f'{emoji_prefix}**{label}** — **{cost:,} {get_vantacoin_emoji()} VantaCoins**\n'
                    f'ID: `{pid}` • Shortform: `{shortform}`\n'
                    f'{desc}'
                )
            embed.description = '\n\n'.join(lines)[:4096]
        embed.set_footer(text=f'Page {self.page + 1}/{self.pages} • {len(self.entries)} items • Buy: !shop buy <item> [quantity]')
        return embed

    async def interaction_check(self, interaction):
        if interaction.user.id != self.owner_id:
            await interaction.response.send_message('Only the player who opened this shop can change pages.', ephemeral=True)
            return False
        return True

    @discord.ui.button(label='Previous', emoji='⬅️', style=discord.ButtonStyle.secondary)
    async def previous(self, interaction, button):
        self.page = max(0, self.page - 1)
        self.update_buttons()
        await interaction.response.edit_message(embed=self.make_embed(), view=self)

    @discord.ui.button(label='Next', emoji='➡️', style=discord.ButtonStyle.primary)
    async def next(self, interaction, button):
        self.page = min(self.pages - 1, self.page + 1)
        self.update_buttons()
        await interaction.response.edit_message(embed=self.make_embed(), view=self)


class InventoryView(TimedView):
    """Inventory pages show ten inventory/equipped entries at a time."""
    ITEMS_PER_PAGE = 10

    def __init__(self, owner_id, entries):
        super().__init__(timeout=180, timeout_text='⏰ This menu timed out. Run the command again to reopen it.')
        self.owner_id = owner_id
        self.entries = entries
        self.page = 0
        self.pages = max(1, (len(entries) + self.ITEMS_PER_PAGE - 1) // self.ITEMS_PER_PAGE)
        self.update_buttons()

    def update_buttons(self):
        self.previous.disabled = self.page <= 0
        self.next.disabled = self.page >= self.pages - 1

    def make_embed(self):
        embed = discord.Embed(title='🎒 Pokémon Inventory', color=discord.Color.green())
        start = self.page * self.ITEMS_PER_PAGE
        current = self.entries[start:start + self.ITEMS_PER_PAGE]
        if current:
            for label, detail in current:
                embed.add_field(name=label[:256], value=detail[:1024], inline=False)
        else:
            embed.description = 'Your inventory is empty. Visit `!shop` to buy items.'
        embed.set_footer(text=f'Page {self.page + 1}/{self.pages} • 10 entries per page')
        return embed

    async def interaction_check(self, interaction):
        if interaction.user.id != self.owner_id:
            await interaction.response.send_message('Only the player who opened this inventory can change pages.', ephemeral=True)
            return False
        return True

    @discord.ui.button(label='Previous', emoji='⬅️', style=discord.ButtonStyle.secondary)
    async def previous(self, interaction, button):
        self.page = max(0, self.page - 1)
        self.update_buttons()
        await interaction.response.edit_message(embed=self.make_embed(), view=self)

    @discord.ui.button(label='Next', emoji='➡️', style=discord.ButtonStyle.primary)
    async def next(self, interaction, button):
        self.page = min(self.pages - 1, self.page + 1)
        self.update_buttons()
        await interaction.response.edit_message(embed=self.make_embed(), view=self)


async def ensure_box_pokemon_emojis(guild, entries):
    """Ensure current-page Pokémon have tiny inline custom emojis when server slots allow."""
    if guild is None or not getattr(guild, 'me', None):
        return
    try:
        if not guild.me.guild_permissions.manage_emojis_and_stickers and not guild.me.guild_permissions.manage_emojis:
            return
    except Exception:
        return
    # One emoji per species + variant; only current page is attempted to conserve slots.
    for row in entries:
        try:
            dex_id = int(row[8])
            shiny = bool(row[3])
            emoji_name = f"poke_{'shiny_' if shiny else ''}{dex_id}"
            if discord.utils.get(guild.emojis, name=emoji_name):
                continue
            sprite_url = (f'https://raw.githubusercontent.com/PokeAPI/sprites/master/sprites/pokemon/shiny/{dex_id}.png' if shiny else f'https://raw.githubusercontent.com/PokeAPI/sprites/master/sprites/pokemon/{dex_id}.png')
            async with aiohttp.ClientSession() as session:
                async with session.get(sprite_url, timeout=aiohttp.ClientTimeout(total=12)) as response:
                    if response.status != 200:
                        continue
                    image_bytes = await response.read()
            # Keep the image comfortably below Discord's emoji upload size limit.
            if len(image_bytes) > 256 * 1024:
                continue
            await guild.create_custom_emoji(name=emoji_name, image=image_bytes, reason='Inline Pokémon Box sprite')
            await asyncio.sleep(0.35)
        except Exception:
            # If slots/permissions/network prevent an upload, the box still works normally.
            continue

class BoxView(TimedView):
    """Paged Pokémon collection with ten Pokémon grouped into one embed per page."""
    ITEMS_PER_PAGE = 10
    def __init__(self, owner_id, entries, category='all', guild=None):
        super().__init__(timeout=180, timeout_text='⏰ This menu timed out. Run the command again to reopen it.')
        self.owner_id=owner_id; self.entries=entries; self.page=0; self.category=category; self.guild=guild
        self.pages=max(1, (len(entries)+self.ITEMS_PER_PAGE-1)//self.ITEMS_PER_PAGE)
        self.update_buttons()
    def update_buttons(self):
        self.previous.disabled=self.page<=0
        self.next.disabled=self.page>=self.pages-1
    def make_embed(self):
        labels={'all':'All Pokémon','hp':'Highest max HP first','status':'Pokémon with status conditions','legendary':'Legendary Pokémon','shiny':'Shiny Pokémon','radiant':'Radiant Pokémon','mythical':'Mythical Pokémon','ultrabeast':'Ultra Beasts','damaged':'Pokémon below max HP','items':'Pokémon Holding Items','name':'Named Pokémon'}
        current=self.entries[self.page*self.ITEMS_PER_PAGE:(self.page+1)*self.ITEMS_PER_PAGE]
        embed=discord.Embed(title=f'📦 Pokémon Box — {labels.get(self.category, "All Pokémon")}', color=discord.Color.blurple())
        if not current:
            embed.description='No Pokémon found for this category. Try `!box` to see your full collection.'
        else:
            for row in current:
                iid,name,level,shiny,held=row[:5]
                display=name.replace('-', ' ').title()
                details=f'**ID:** `{iid}`  •  **Level:** {level}'
                if len(row)>7:
                    hp,maxhp,status=row[5],row[6],row[7]
                    if self.category in ('hp','damaged'): details+=f'\n**HP:** {hp}/{maxhp}'
                    if status: details+=f'\n🧪 **Status:** {status.replace("-", " ").title()}'
                if held:
                    details+=f'\n{item_emoji(held)} **Held item:** {ITEM_BY_KEY[held][2] if held in ITEM_BY_KEY else held.replace(chr(45), chr(32)).title()}'
                dex_id = row[8] if len(row)>8 else None
                radiant = bool(row[9]) if len(row)>9 else False
                # Radiant and Shiny are separate collectible variants.
                variant_marker = RADIANT_EMOJI + ' ' if radiant else ('✨ ' if shiny else '')
                field_name=f'{variant_marker}{display}'.strip()
                embed.add_field(name=field_name[:256], value=details[:1024], inline=False)
        embed.set_footer(text=f'Pokémon Box — {labels.get(self.category, "All Pokémon")} • Page {self.page+1}/{self.pages} • {len(self.entries)} Pokémon')
        return embed
    async def render_page(self):
        # Box pages are intentionally text-only. A single Radiant artwork image
        # cannot represent a page containing multiple different Pokémon and was
        # causing unrelated artwork (for example Diglett) to appear.
        return self.make_embed(), None
    async def interaction_check(self, interaction):
        if interaction.user.id!=self.owner_id:
            await interaction.response.send_message('Only the player who opened this box can change pages.',ephemeral=True); return False
        return True
    @discord.ui.button(label='Previous',emoji='⬅️',style=discord.ButtonStyle.secondary)
    async def previous(self,interaction,button):
        self.page=max(0,self.page-1); self.update_buttons()
        embed, artwork = await self.render_page()
        await interaction.response.edit_message(embed=embed,attachments=[artwork] if artwork else [],view=self)
    @discord.ui.button(label='Next',emoji='➡️',style=discord.ButtonStyle.primary)
    async def next(self,interaction,button):
        self.page=min(self.pages-1,self.page+1); self.update_buttons()
        embed, artwork = await self.render_page()
        await interaction.response.edit_message(embed=embed,attachments=[artwork] if artwork else [],view=self)


class DexView(TimedView):
    """Paginated Pokédex showing registered and missing species together."""
    ITEMS_PER_PAGE = 25
    def __init__(self, owner_id, entries, shiny, title, registered_count, total_count, id_prefix=""):
        super().__init__(timeout=180, timeout_text='⏰ Pokédex pages expired. Run the same `!dex` command again.')
        self.owner_id=owner_id
        self.entries=entries  # (dex_id, name, registered)
        self.shiny=shiny
        self.dex_title=title
        self.registered_count=registered_count
        self.total_count=total_count
        self.id_prefix=id_prefix
        self.page=0
        self.pages=max(1,(len(entries)+self.ITEMS_PER_PAGE-1)//self.ITEMS_PER_PAGE)
        self.update_buttons()
    def update_buttons(self):
        self.previous.disabled=self.page<=0
        self.next.disabled=self.page>=self.pages-1
    def make_embed(self):
        current=self.entries[self.page*self.ITEMS_PER_PAGE:(self.page+1)*self.ITEMS_PER_PAGE]
        embed=discord.Embed(title=('✨ Shiny ' if self.shiny else '📘 ')+self.dex_title,
            color=discord.Color.from_rgb(145, 65, 230) if self.id_prefix else (discord.Color.gold() if self.shiny else discord.Color.blurple()))
        embed.description=(f'**Registered:** {self.registered_count}/{self.total_count}  •  **Missing:** {self.total_count-self.registered_count}\n'
            f'**Entries — page {self.page+1}/{self.pages}**\n' +
            ('\n'.join(f"{'✅' if caught else '⬜'} `{self.id_prefix + format(dex_id, '04d') if self.id_prefix else '#' + format(dex_id, '04d')}` {name.replace('-', ' ').title()}" for dex_id,name,caught in current) if current else 'No species found for this category.'))
        embed.set_footer(text='Radiant Dex IDs are separate from National Dex IDs' if self.id_prefix else '✅ Registered • ⬜ Not registered • Normal and shiny entries are separate')
        return embed
    async def render_page(self):
        embed = self.make_embed()
        artwork = None
        current = self.entries[self.page*self.ITEMS_PER_PAGE:(self.page+1)*self.ITEMS_PER_PAGE]
        if self.id_prefix == 'R' and current:
            try:
                pokemon = await pokemon_data(str(current[0][1]))
                artwork = await radiant_sprite_file(pokemon, require_archive=True)
                embed.set_image(url=f'attachment://{artwork.filename}')
            except Exception as exc:
                print(f'RADIANTDEX Pokédex page artwork failed: {exc!r}')
        return embed, artwork
    async def interaction_check(self, interaction):
        if interaction.user.id != self.owner_id:
            await interaction.response.send_message('Only the player who opened this Pokédex can change pages.', ephemeral=True)
            return False
        return True
    @discord.ui.button(label='Previous',emoji='⬅️',style=discord.ButtonStyle.secondary)
    async def previous(self,interaction,button):
        self.page=max(0,self.page-1); self.update_buttons()
        embed, artwork = await self.render_page()
        await interaction.response.edit_message(embed=embed,attachments=[artwork] if artwork else [],view=self)
    @discord.ui.button(label='Next',emoji='➡️',style=discord.ButtonStyle.primary)
    async def next(self,interaction,button):
        self.page=min(self.pages-1,self.page+1); self.update_buttons()
        embed, artwork = await self.render_page()
        await interaction.response.edit_message(embed=embed,attachments=[artwork] if artwork else [],view=self)



# Interactive wild encounters: cooldowns are applied only after a completed catch
# or a wrong choice. The view claims synchronously before awaiting, so simultaneous
# button presses cannot award the same encounter twice.
HUNT_COOLDOWNS = {}
HUNT_COOLDOWN_SECONDS = 5


class HuntChoiceView(discord.ui.View):
    def __init__(self, cog, *, owner_id, dex_id, answer, options, global_spawn=False):
        super().__init__(timeout=30)
        self.cog = cog
        self.owner_id = owner_id
        self.dex_id = int(dex_id)
        self.answer = str(answer).lower()
        self.global_spawn = bool(global_spawn)
        self.claimed = False
        self.message = None
        for option in options[:4]:
            button = discord.ui.Button(
                label=str(option).replace('-', ' ').title()[:80],
                style=discord.ButtonStyle.primary,
                custom_id=f"hunt:{self.dex_id}:{len(self.children)}"
            )
            button.callback = self._make_callback(str(option).lower())
            self.add_item(button)

    async def interaction_check(self, interaction):
        if not self.global_spawn and interaction.user.id != self.owner_id:
            await interaction.response.send_message(
                "These Pokémon choices belong to the trainer who started this hunt.",
                ephemeral=True
            )
            return False
        remaining = HUNT_COOLDOWNS.get(interaction.user.id, 0) - time.monotonic()
        if remaining > 0:
            await interaction.response.send_message(
                f"⏳ Wait **{remaining:.1f}s** before trying another catch.",
                ephemeral=True
            )
            return False
        if self.claimed:
            await interaction.response.send_message(
                "This encounter has already been claimed or escaped.",
                ephemeral=True
            )
            return False
        return True

    def _make_callback(self, selected):
        async def callback(interaction):
            # No await before this assignment: the first interaction wins the race.
            if self.claimed:
                if not interaction.response.is_done():
                    await interaction.response.send_message("This encounter is already resolved.", ephemeral=True)
                return
            self.claimed = True
            for child in self.children:
                child.disabled = True
            if selected != self.answer:
                HUNT_COOLDOWNS[interaction.user.id] = time.monotonic() + HUNT_COOLDOWN_SECONDS
                with db() as conn:
                    if self.global_spawn:
                        conn.execute("DELETE FROM global_encounter WHERE id=1 AND dex_id=?", (self.dex_id,))
                    else:
                        conn.execute("DELETE FROM encounters WHERE user_id=? AND dex_id=?", (self.owner_id, self.dex_id))
                await interaction.response.edit_message(
                    content="💨 **Wrong choice!** The Pokémon escaped. Try `!hunt` again in 5 seconds.",
                    embed=None, view=None, attachments=[]
                )
                self.stop()
                ACTIVE_VIEWS.pop(self.owner_id, None)
                return

            HUNT_COOLDOWNS[interaction.user.id] = time.monotonic() + HUNT_COOLDOWN_SECONDS
            await interaction.response.defer()
            if self.message:
                try:
                    await self.message.edit(view=None)
                except Exception:
                    pass

            class InteractionContext:
                def __init__(self, inter, is_global):
                    self.author = inter.user
                    self.guild = inter.guild
                    self.channel = inter.channel
                    self.button_catch = True
                    self.button_global = is_global
                async def send(self, *args, **kwargs):
                    return await interaction.followup.send(*args, **kwargs)

            fake_ctx = InteractionContext(interaction, self.global_spawn)
            try:
                await self.cog.catch.callback(self.cog, fake_ctx, name=selected)
            except Exception as exc:
                print(f"Button catch failed for user {interaction.user.id}: {exc!r}")
                await interaction.followup.send("⚠️ Catch processing failed. Please contact a developer.")
            self.stop()
            ACTIVE_VIEWS.pop(self.owner_id, None)
        return callback

    async def on_timeout(self):
        if not self.claimed:
            self.claimed = True
            with db() as conn:
                if self.global_spawn:
                    conn.execute("DELETE FROM global_encounter WHERE id=1 AND dex_id=?", (self.dex_id,))
                else:
                    conn.execute("DELETE FROM encounters WHERE user_id=? AND dex_id=?", (self.owner_id, self.dex_id))
            if self.message:
                try:
                    await self.message.edit(
                        content="⌛ **The Pokémon got away!** The 30-second choices have expired. Use `!hunt` to search again.",
                        embed=None, view=None, attachments=[]
                    )
                except Exception:
                    pass
            ACTIVE_VIEWS.pop(self.owner_id, None)


class Game(commands.Cog):
    def __init__(self,bot):self.bot=bot;self.challenges={};self.coin_bets={};self.active_boss_battles=set();self.active_npc_battle_starts=set()

    @commands.hybrid_command(name='boosterperks', aliases=['boostperks', 'serverboostperks'], description='View the rewards for boosting this server.')
    async def booster_perks(self, ctx):
        """Explain server booster perks and show whether the caller currently qualifies."""
        if not ctx.guild:
            return await ctx.send('This command is available inside a PokéVanta server.')
        active = is_server_booster(ctx.author)
        embed = discord.Embed(
            title='💜 PokéVanta Server Booster Perks',
            description=(
                ('💜 **Your server boost is active!** Your booster perks are enabled.\n\n' if active else '**Support PokéVanta by boosting this server** to unlock these perks.\n\n')
                + '**Booster-exclusive perk**\n'
                + '• **+10,000 VantaCoins** every time you claim `!daily`\n\n'
                + '**Daily reward for all trainers**\n'
                + f'• {item_display("raid-pass", "2 Raid Passes")} and {item_display("rare-candy", "3 Rare Candies")} per daily claim, plus a Pokémon\n\n'
                + 'Perks are checked automatically and remain active only while you are boosting this server. '
                + 'These benefits are separate from donation packages and do not unlock donor-tier Radiant privileges.'
            ),
            color=discord.Color.purple() if active else discord.Color.blurple()
        )
        embed.set_footer(text='Thank you for supporting the PokéVanta community!')
        await ctx.send(embed=embed)

    @commands.hybrid_command(name='donate', aliases=['donation', 'support', 'supporting'], description='View PokéVanta donation packages and VantaCoin support options.')
    async def donation_page(self, ctx):
        """Show the official VantaCoin donation packages and developer contact."""
        coin = get_vantacoin_emoji()
        embed = discord.Embed(
            title='💜 Support PokéVanta',
            description=(
                'Thank you for supporting PokéVanta! Your contribution helps keep the bot running and supports future development.\n\n'
                '**Available VantaCoin Packages**'
            ),
            color=discord.Color.blurple()
        )
        embed.add_field(
            name='🪙 Supporter Package — $1.11',
            value=f'**1,000,000 {coin} VantaCoins**',
            inline=False
        )
        embed.add_field(
            name='💎 Supporter Plus — $8.88',
            value=f'**10,000,000 {coin} VantaCoins**',
            inline=False
        )
        embed.add_field(
            name='👑 Mega Supporter — $17.99',
            value=f'**20,000,000 {coin} VantaCoins**',
            inline=False
        )
        embed.add_field(
            name='📩 Donations & More Details',
            value='**DM the bot developer: `.mufasaisback`** for donations and more details.',
            inline=False
        )
        embed.set_footer(text='Thank you for helping PokéVanta grow!')
        await ctx.send(embed=embed)

    async def cog_check(self, ctx):
        """Only hunt, legendary battle, and raid battle exclude one another; all other commands stay usable."""
        uid = ctx.author.id
        name = ctx.command.qualified_name.lower() if ctx.command else ''
        action = str(ctx.kwargs.get('action', '') or '').strip().lower()
        message_content = (getattr(getattr(ctx, 'message', None), 'content', '') or '').strip().lower()
        root_name = ctx.command.root_parent.name.lower() if ctx.command and ctx.command.root_parent else (ctx.command.name.lower() if ctx.command else '')

        # Only gameplay is paused. Setup, moderation, utility, and the on/off controls remain available.
        if name not in {'gameoff', 'gameon', 'maintenance'} and root_name not in {'gameoff', 'gameon', 'maintenance'} and GAMEPLAY_MAINTENANCE_ENABLED:
            maintenance_gameplay = {
                'start', 'hunt', 'hint', 'catch', 'cancel', 'legendarybattle', 'battle', 'challenge',
                'setteam', 'select', 'team', 'usetm', 'raid', 'candy', 'candyquests',
                'fish', 'shop', 'market', 'giveitem', 'takeitem', 'useitem', 'inventory', 'daily',
                'bet', 'trade', 'tradeadd', 'traderemove', 'tradeconfirm', 'tradeaccept',
                'pokemonadd', 'addboss', 'removeboss', 'pokedex', 'dex', 'box', 'info', 'moves',
                'leaderboard', 'coinsadd', 'removecoins', 'removepokemon', 'pass', 'balance', 'give',
                'profile'
            }
            if root_name in maintenance_gameplay:
                await ctx.send('🛠️ **PokéVanta is currently under maintenance.** Please try again after some time.')
                return False

        # Players must explicitly start their adventure before gameplay commands.
        # Utility/moderation commands and the onboarding/profile commands remain available.
        gameplay_commands = {
            'hunt','h','search','hint','i','clue','catch','c','guess','cancel','stop','quit',
            'fix','repair','legendarybattle','lbattle','lgbattle','bossfight','battle','fight','b',
            'challenge','pvp','duel','chall','setteam','teamset','slotteam',
            'select','s','sel','team','myteam','tm','usetm','tmuse','shop','market','store','giveitem','equip','holditem',
            'takeitem','unequip','removehelditem','useitem','use','itemuse','inventory','inv','bag','raid','candy',
            'daily','d','claim','fish','fish inventory','fish sell','balance','bal','money','bet','trade','tradeadd','ta','traderemove','tr','tradeconfirm',
            'tradeaccept','trconfirm','pokemonadd','pokeadd','addboss','bossadd','removeboss','bossremove',
            'pokedex','pd','dex','box','pokemon','pc','storage','info','pinfo','stats','moves','pmoves',
            'leaderboard','lb','top','coinsadd','addcoins','removecoins','takecoins','removepokemon','removepoke',
            'usetm','tmuse','pass','raid','hint','i','clue','profile','prof','me'
        }
        if name in gameplay_commands:
            with db() as c:
                row = c.execute('SELECT started FROM players WHERE user_id=?', (uid,)).fetchone()
            if not row or not row[0]:
                await ctx.send('🧭 You need to start your adventure first! Use `!start` to begin.')
                return False

        # Normalize the three mutually exclusive encounter activities.
        is_hunt = name in {'hunt', 'h', 'search'}
        is_legendary = name in {'legendarybattle', 'lbattle', 'lgbattle', 'bossfight'}
        is_raid_battle = (name == 'raid' and action in {'battle', 'fight'}) or message_content in {'!raid battle', '!raid fight', '/raid battle', '/raid fight'}

        with db() as c:
            raid_encounter_exists = bool(c.execute('SELECT 1 FROM raid_encounters WHERE user_id=?', (uid,)).fetchone())
            legendary_active = bool(c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?', (uid,)).fetchone())
            hunt_active = bool(c.execute('SELECT 1 FROM encounters WHERE user_id=?', (uid,)).fetchone())

        # A spawned raid encounter is waiting to be battled; only its live battle
        # view means the raid battle itself has already started.
        view = ACTIVE_VIEWS.get(uid)
        raid_battle_active = isinstance(view, NPCBattleView) and bool(getattr(view, 'raid', False))
        legendary_battle_active = (uid in self.active_boss_battles and isinstance(view, NPCBattleView) and bool(getattr(view, 'boss', False)) and not bool(getattr(view, 'raid', False)))
        npc_battle_active = isinstance(view, NPCBattleView) and not getattr(view, 'boss', False) and not getattr(view, 'raid', False)
        pvp_battle_active = isinstance(view, PvPBattle) or (view is not None and not isinstance(view, (HuntChoiceView, NPCBattleView)))
        hunt_active = hunt_active or npc_battle_active
        raid_active = raid_encounter_exists or raid_battle_active
        legendary_active = legendary_active or legendary_battle_active

        if is_hunt and (legendary_active or raid_active or pvp_battle_active):
            await ctx.send('⚠️ You cannot start a hunt while a legendary battle, raid or PvP battle is active. Finish that activity first.')
            return False
        if is_legendary and (hunt_active or raid_active or pvp_battle_active):
            await ctx.send('⚠️ You cannot start a legendary battle while a hunt, raid or PvP battle is active. Finish that activity first.')
            return False
        if is_raid_battle and (hunt_active or legendary_active or pvp_battle_active):
            await ctx.send('⚠️ You cannot start a raid battle while a hunt, legendary battle or PvP battle is active. Finish that activity first.')
            return False

        # IMPORTANT: An active encounter must not lock ordinary commands.
        # Players can still use !box, !add, !daily, inventory, profile, etc.
        # Only the mutual-exclusion checks above prevent starting conflicting encounters.
        # Prevent restarting the same activity while it is active.
        if is_hunt and hunt_active:
            await ctx.send('⚠️ You already have an active hunt. Finish it or use `!cancel` first.')
            return False
        # A pending boss_encounters row is the setup state for a Legendary battle:
        # players must be able to use !add to build the 3-Pokémon boss party and
        # then invoke !lbattle. Block only when the actual battle view is running.
        if is_legendary and legendary_battle_active:
            await ctx.send('⚠️ You already have an active legendary battle. Finish it or use `!cancel` first.')
            return False
        if is_raid_battle and raid_battle_active:
            await ctx.send('⚠️ You already have an active raid battle. Finish it or use `!cancel` first.')
            return False
        return True

    @commands.command(name='gameoff', aliases=['maintenanceon'], description='Developer-only: pause Pokémon gameplay during maintenance.')
    async def gameoff(self, ctx):
        global GAMEPLAY_MAINTENANCE_ENABLED
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('❌ This command is restricted to the configured PokéVanta developers.')
        if GAMEPLAY_MAINTENANCE_ENABLED:
            return await ctx.send('🛠️ Gameplay maintenance is already **ON**. Use `!gameon` when maintenance is complete.')
        try:
            _save_gameplay_maintenance(True, ctx.author.id)
        except OSError as exc:
            return await ctx.send(f'❌ Could not save maintenance mode: `{type(exc).__name__}`. Check the bot file folder permissions.')
        GAMEPLAY_MAINTENANCE_ENABLED = True
        embed = discord.Embed(title='🛠️ PokéVanta Gameplay Maintenance Enabled', description='Pokémon gameplay commands are now paused. Players who use gameplay commands will be told to try again later. Utility, setup, and moderation commands remain available.', color=discord.Color.orange())
        embed.set_footer(text='Use !gameon to restore gameplay')
        await ctx.send(embed=embed)

    @commands.command(name='gameon', aliases=['maintenanceoff'], description='Developer-only: resume Pokémon gameplay after maintenance.')
    async def gameon(self, ctx):
        global GAMEPLAY_MAINTENANCE_ENABLED
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('❌ This command is restricted to the configured PokéVanta developers.')
        if not GAMEPLAY_MAINTENANCE_ENABLED:
            return await ctx.send('✅ Gameplay is already **ON**. No maintenance pause is active.')
        try:
            _save_gameplay_maintenance(False, ctx.author.id)
        except OSError as exc:
            return await ctx.send(f'❌ Could not save maintenance mode: `{type(exc).__name__}`. Check the bot file folder permissions.')
        GAMEPLAY_MAINTENANCE_ENABLED = False
        embed = discord.Embed(title='✅ PokéVanta Gameplay Resumed', description='Maintenance mode is OFF. Pokémon gameplay commands are available again.', color=discord.Color.green())
        await ctx.send(embed=embed)

    @commands.command(name='start',aliases=['begin','st'],description='Start your adventure.')
    async def start(self,ctx):
        ensure_player(ctx.author.id)
        with db() as c:
            row=c.execute('SELECT started FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
            if row and row[0]:
                return await ctx.send('🧭 **Your journey is already started!** See `!profile` to view your adventure stats.')
            c.execute('UPDATE players SET started=1 WHERE user_id=?',(ctx.author.id,))
        e=discord.Embed(title='🎒 Adventure Started!', description=f'Welcome to **PokéVanta**, {ctx.author.mention}!\n\nYour adventure has begun and your trainer profile has been created.\n\n🌿 Use `!hunt` to find Pokémon\n👤 Use `!profile` to view your stats\n🪙 Use `!daily` to claim your daily reward\n🧭 Use `!rpg` for the full MMORPG adventure guide', color=discord.Color.green())
        e.set_thumbnail(url=ctx.author.display_avatar.url)
        await ctx.send(embed=e)

    @commands.command(name='profile',aliases=['prof','me'],description='View your trainer adventure profile.')
    async def profile(self,ctx,member:discord.Member=None):
        member=member or ctx.author
        with db() as c:
            row=c.execute('SELECT coins,xp,level,daily_streak,started FROM players WHERE user_id=?',(member.id,)).fetchone()
            pokemon_count=c.execute('SELECT COUNT(*) FROM pokemon WHERE user_id=?',(member.id,)).fetchone()[0]
            shiny_count=c.execute('SELECT COUNT(*) FROM pokemon WHERE user_id=? AND shiny=1',(member.id,)).fetchone()[0]
            dex_count=c.execute('SELECT COUNT(DISTINCT dex_id) FROM pokedex_entries WHERE user_id=?',(member.id,)).fetchone()[0]
            hunts=c.execute('SELECT count FROM hunt_counts WHERE user_id=?',(member.id,)).fetchone()
            team_count=c.execute('SELECT COUNT(*) FROM team WHERE user_id=?',(member.id,)).fetchone()[0]
        if not row:
            e=discord.Embed(title='🧭 Journey Not Started',description=f'{member.mention} has not started their adventure yet. Use `!start` first.',color=discord.Color.orange())
        else:
            coins,xp,level,streak,started=row
            e=discord.Embed(title=f'🧑‍🚀 {member.display_name}’s Trainer Profile',description='A snapshot of this trainer’s PokéVanta journey.',color=discord.Color.blurple())
            e.set_thumbnail(url=member.display_avatar.url)
            e.add_field(name='🌟 Progress', value=f'**Level:** {level}\n**XP:** {xp}/{max(1,level)*100}\n**Adventure:** {"Started ✅" if started else "Not started"}', inline=True)
            e.add_field(name='🪙 Wallet', value=f'**{coins:,}** VantaCoins\n**Daily streak:** {streak} day(s)', inline=True)
            e.add_field(name='📚 Collection', value=f'**Pokémon:** {pokemon_count}\n**✨ Shiny:** {shiny_count}\n**Pokédex:** {dex_count} species\n**Team slots:** {team_count}/6', inline=True)
            e.add_field(name='🌿 Exploration',value=f'**Successful hunts:** {hunts[0] if hunts else 0}',inline=True)
            e.set_footer(text='Keep exploring — your next discovery is waiting!')
        await ctx.send(embed=e)

    FISHING_CATCHES = [
        # key, display name, rarity, sell value, weight, contribution activity
        ('magikarp', 'Magikarp', 'Common', 35, 240, 'fish_common'),
        ('goldeen', 'Goldeen', 'Common', 45, 180, 'fish_common'),
        ('finneon', 'Finneon', 'Common', 55, 150, 'fish_common'),
        ('wishiwashi', 'Wishiwashi', 'Common', 40, 140, 'fish_common'),
        ('tentacool', 'Tentacool', 'Common', 50, 120, 'fish_common'),
        ('barboach', 'Barboach', 'Uncommon', 100, 100, 'fish_uncommon'),
        ('corphish', 'Corphish', 'Uncommon', 125, 85, 'fish_uncommon'),
        ('tynamo', 'Tynamo', 'Uncommon', 130, 75, 'fish_uncommon'),
        ('clauncher', 'Clauncher', 'Uncommon', 150, 65, 'fish_uncommon'),
        ('remoraid', 'Remoraid', 'Rare', 250, 45, 'fish_rare'),
        ('feebas', 'Feebas', 'Rare', 400, 35, 'fish_rare'),
        ('skrelp', 'Skrelp', 'Rare', 325, 32, 'fish_rare'),
        ('qwilfish', 'Qwilfish', 'Rare', 300, 30, 'fish_rare'),
        ('dratini', 'Dratini', 'Epic', 900, 18, 'fish_epic'),
        ('lapras', 'Lapras', 'Epic', 1500, 12, 'fish_epic'),
        ('milotic', 'Milotic', 'Epic', 1800, 10, 'fish_epic'),
        ('dragonair', 'Dragonair', 'Epic', 1300, 9, 'fish_epic'),
        ('gyarados', 'Gyarados', 'Legendary', 5000, 7, 'fish_legendary'),
        ('dhelmise', 'Dhelmise', 'Legendary', 4200, 6, 'fish_legendary'),
        ('walking-wake', 'Walking Wake', 'Ultra Rare', 8000, 3, 'fish_legendary'),
        ('manaphy', 'Manaphy', 'Mythical', 12000, 1, 'fish_legendary'),
        ('slowpoke', 'Slowpoke', 'Common', 42, 130, 'fish_common'),
        ('poliwag', 'Poliwag', 'Common', 48, 115, 'fish_common'),
        ('ducklett', 'Ducklett', 'Uncommon', 115, 78, 'fish_uncommon'),
        ('mareanie', 'Mareanie', 'Uncommon', 145, 68, 'fish_uncommon'),
        ('bruxish', 'Bruxish', 'Rare', 360, 27, 'fish_rare'),
        ('luvdisc', 'Luvdisc', 'Rare', 280, 33, 'fish_rare'),
        ('kingdra', 'Kingdra', 'Epic', 2100, 8, 'fish_epic'),
        ('wailord', 'Wailord', 'Epic', 1750, 9, 'fish_epic'),
        ('mantine', 'Mantine', 'Epic', 1450, 11, 'fish_epic'),
        ('kyogre', 'Kyogre', 'Legendary', 6500, 4, 'fish_legendary'),
        ('arrokuda', 'Arrokuda', 'Uncommon', 135, 72, 'fish_uncommon'),
        ('barraskewda', 'Barraskewda', 'Rare', 390, 25, 'fish_rare'),
    ]

    @commands.group(name='fish', aliases=['fishing','cast'], invoke_without_command=True, description='Cast your line, discover Pokémon of different rarities, and sell your fish for VantaCoins.')
    async def fish(self, ctx):
        uid = ctx.author.id
        now = int(time.time())
        cooldown = 30
        # Keep the write transaction strictly database-only: never await Discord
        # network I/O while holding SQLite's single-writer lock.
        remaining = 0
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                c.execute('INSERT OR IGNORE INTO pv_fishing_cooldowns(user_id,last_cast) VALUES(?,0)', (uid,))
                row = c.execute('SELECT last_cast FROM pv_fishing_cooldowns WHERE user_id=?', (uid,)).fetchone()
                last = int(row[0]) if row else 0
                if now - last < cooldown:
                    remaining = cooldown - (now - last)
                else:
                    c.execute('UPDATE pv_fishing_cooldowns SET last_cast=? WHERE user_id=?', (now, uid))
        except sqlite3.OperationalError as exc:
            if 'locked' in str(exc).lower() or 'busy' in str(exc).lower():
                return await ctx.send('⚠️ The game database is busy right now. Please retry in a few seconds. If this keeps happening, make sure only one PokéVanta process is running against this database.')
            raise
        if remaining > 0:
            return await ctx.send(f'🎣 Your line is still settling! Try again in **{remaining}s**.')

        # Chance-based fishing: most casts catch a Pokémon, while some have no bite
        # or the Pokémon escapes. A successful catch still uses the rarity-weighted table.
        outcome = random.randint(1, 100)
        if outcome <= 10:
            e = discord.Embed(
                title='🌊 The Water Was Quiet…',
                description='Your bobber drifted peacefully, but nothing took the bait this time.\n\n'
                            'No Pokémon was caught on this cast — try again when your line is ready! 🎣',
                color=discord.Color.from_rgb(70, 145, 190))
            e.set_footer(text='PokéVanta Fishing • 10% no-bite chance • Try again in 30 seconds')
            return await ctx.send(embed=e)
        if outcome <= 18:
            e = discord.Embed(
                title='💨 It Got Away!',
                description='Something tugged hard on your line, then slipped back beneath the waves!\n\n'
                            'The Pokémon escaped before you could reel it in. Better luck next cast!',
                color=discord.Color.from_rgb(110, 105, 190))
            e.set_footer(text='PokéVanta Fishing • 8% escape chance')
            return await ctx.send(embed=e)

        catches = self.FISHING_CATCHES
        pick = random.randint(1, sum(item[4] for item in catches))
        chosen = catches[-1]
        for item in catches:
            pick -= item[4]
            if pick <= 0:
                chosen = item
                break
        fish_key, fish_name, rarity, sell_value, weight, activity = chosen
        with db() as c:
            c.execute('INSERT INTO pv_fish_inventory(user_id,fish_key,fish_name,rarity,sell_value,amount) VALUES(?,?,?,?,?,1) ON CONFLICT(user_id,fish_key) DO UPDATE SET amount=amount+1,fish_name=excluded.fish_name,rarity=excluded.rarity,sell_value=excluded.sell_value', (uid, fish_key, fish_name, rarity, sell_value))
        pv_candy_quest_progress(uid, 'fish')
        pv_record_activity(uid, activity, 1, getattr(ctx.guild, 'id', None))

        # Give each catch a little story: location, conditions, and occasional bonus events.
        waters = [
            ('🌿 Viridian Brook', 'The clear stream ripples between mossy stones.'),
            ('🌙 Moonlit Lake', 'Silver light dances over the water.'),
            ('🌊 Cerulean Coast', 'Waves roll in with a salty breeze.'),
            ('🪸 Coral Shoals', 'Bright coral glimmers just beneath the surface.'),
            ('❄️ Frostpoint Bay', 'Cold mist drifts across the quiet water.'),
            ('⚡ Stormglass Pier', 'Tiny sparks flicker in the storm-charged air.'),
        ]
        water_name, water_flavor = random.choice(waters)
        rarity_style = {
            'Common': discord.Color.light_grey(), 'Uncommon': discord.Color.green(),
            'Rare': discord.Color.blue(), 'Epic': discord.Color.purple(),
            'Legendary': discord.Color.gold(), 'Ultra Rare': discord.Color.from_rgb(255, 95, 190),
            'Mythical': discord.Color.from_rgb(255, 80, 115)
        }
        rarity_emoji = {
            'Common':'🐟', 'Uncommon':'🐠', 'Rare':'💧', 'Epic':'✨',
            'Legendary':'🌟', 'Ultra Rare':'💎', 'Mythical':'🔮'
        }
        # Rare fishing moments give a small bonus without making normal fishing too difficult.
        bonus_text = ''
        roll = random.random()
        if roll < 0.08:
            bonus_item=random.choice(('rare-candy','super-potion','raid-pass','fast-tm','charged-tm'))
            bonus_qty=2 if rarity in ('Legendary','Ultra Rare','Mythical') else 1
            change_item(uid,bonus_item,bonus_qty)
            bonus_text = f'\n\n🧰 **Washed-up treasure!** You also found **{bonus_qty} × {bonus_item.replace("-"," ").title()}**.'
        elif roll < 0.15:
            bonus_text = '\n\n💫 **Perfect Reel!** Your timing was excellent — the catch is recorded as an Angler highlight!'
        elif roll < 0.19:
            bonus_text = '\n\n🌊 **Ripple Encounter!** You spotted shadows moving deeper in the water. Your next cast will be worth the wait!'
        e = discord.Embed(
            title=f'{rarity_emoji.get(rarity, "🐟")} Caught {fish_name}!',
            description=f'📍 {water_name}  •  **{rarity}**  •  **{sell_value:,} {get_vantacoin_emoji()} VantaCoins**\n'
                        f'Added to your Fish Basket.' + bonus_text,
            color=rarity_style.get(rarity, discord.Color.blurple()))
        await ctx.send(embed=e)

    @fish.command(name='inventory', aliases=['bag','inv'])
    async def fish_inventory(self, ctx):
        with db() as c:
            rows = c.execute("SELECT fish_name,rarity,sell_value,amount FROM pv_fish_inventory WHERE user_id=? AND amount>0 ORDER BY CASE rarity WHEN 'Mythical' THEN 7 WHEN 'Ultra Rare' THEN 6 WHEN 'Legendary' THEN 5 WHEN 'Epic' THEN 4 WHEN 'Rare' THEN 3 WHEN 'Uncommon' THEN 2 ELSE 1 END DESC,fish_name", (ctx.author.id,)).fetchall()
        if not rows:
            return await ctx.send(embed=discord.Embed(title='🎣 Empty Fish Basket', description='You have no fish yet. Use `!fish` to cast your line!', color=discord.Color.blurple()))
        total = sum(value * amount for _, _, value, amount in rows)
        lines = [f"{ {'Common':'🐟','Uncommon':'🐠','Rare':'💧','Epic':'✨','Legendary':'🌟','Ultra Rare':'💎','Mythical':'🔮'}.get(rarity,'🐟')} **{name}** ×{amount} · {rarity} · {value:,} each" for name, rarity, value, amount in rows]
        e = discord.Embed(title=f'🧺 {ctx.author.display_name}’s Fish Basket', description='\n'.join(lines), color=discord.Color.teal())
        e.add_field(name='Basket value', value=f'{total:,} {get_vantacoin_emoji()} VantaCoins', inline=False)
        e.set_footer(text='Use !fish sell all or !fish sell <quantity> • Rare catches are worth more')
        await ctx.send(embed=e)

    @fish.command(name='sell', aliases=['sellall'])
    async def fish_sell(self, ctx, quantity: str = 'all'):
        uid = ctx.author.id
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                rows = c.execute('SELECT fish_key,fish_name,sell_value,amount FROM pv_fish_inventory WHERE user_id=? AND amount>0 ORDER BY sell_value ASC', (uid,)).fetchall()
                total_fish = sum(row[3] for row in rows)
                if total_fish <= 0:
                    error = '🧺 Your fish basket is empty. Use `!fish` to catch something first.'
                else:
                    error = None
                    if quantity.lower() == 'all':
                        to_sell = total_fish
                    else:
                        try: to_sell = int(quantity)
                        except ValueError:
                            to_sell = 0
                            error = 'Usage: `!fish sell all` or `!fish sell <quantity>`.'
                        if error is None and to_sell <= 0:
                            error = 'Please choose a quantity greater than zero.'
                        if error is None and to_sell > total_fish:
                            error = f'You only have **{total_fish}** fish in your basket.'
                    if error is None:
                        remaining = to_sell
                        earned = 0
                        sold = []
                        for fish_key, fish_name, sell_value, amount in rows:
                            if remaining <= 0: break
                            take = min(amount, remaining)
                            cur = c.execute('UPDATE pv_fish_inventory SET amount=amount-? WHERE user_id=? AND fish_key=? AND amount>=?', (take, uid, fish_key, take))
                            if cur.rowcount != 1:
                                raise sqlite3.IntegrityError('Fish inventory changed during sale; retry the command.')
                            remaining -= take
                            earned += take * sell_value
                            sold.append(f'{fish_name} ×{take}')
                        c.execute('INSERT OR IGNORE INTO players(user_id) VALUES(?)', (uid,))
                        c.execute('UPDATE players SET coins=coins+? WHERE user_id=?', (earned, uid))
        except sqlite3.Error as exc:
            print(f'Fish sale failed for user {uid}: {exc!r}')
            return await ctx.send('❌ Your fish sale could not be completed. No fish or coins were changed; please try again.')
        if error:
            return await ctx.send(error)
        description = f"You sold **{to_sell}** fish for **{earned:,} {get_vantacoin_emoji()} VantaCoins**.\n\n" + ', '.join(sold[:8]) + (' …' if len(sold)>8 else '')
        e = discord.Embed(title='💰 Fish sold!', description=description, color=discord.Color.green())
        await ctx.send(embed=e)

    @fish.command(name='transfer', aliases=['to-box','tobox'])
    async def fish_transfer(self, ctx, *, pokemon_name: str):
        """Transfer one caught fish Pokémon from the fish basket into the normal Pokémon box."""
        uid = ctx.author.id
        key = pokemon_name.strip().lower().replace(' ', '-').replace('_', '-')
        match = next((item for item in self.FISHING_CATCHES if item[0] == key or item[1].lower() == pokemon_name.strip().lower()), None)
        if not match:
            return await ctx.send('❌ I could not find that species in the fishing collection. Use `!fish inventory` to see your catches, then `!fish transfer <Pokémon name>`.')
        fish_key, fish_name, rarity, sell_value, weight, activity = match
        # The species list is loaded during startup; use it to obtain the canonical Pokédex ID.
        normalized_name = fish_key.replace('-', ' ').lower()
        species = next((item for item in POKEMON_LIST if str(item.get('name', '')).replace('-', ' ').lower() == normalized_name and item.get('id') is not None), None)
        dex_id = None
        if species:
            try:
                dex_id = int(species.get('id'))
            except (TypeError, ValueError):
                dex_id = None
        if dex_id is None:
            try:
                details = await pokemon_data(fish_key)
                raw_id = details.get('id') if isinstance(details, dict) else None
                if raw_id is None:
                    raw_id = details.get('dex_id') if isinstance(details, dict) else None
                dex_id = int(raw_id)
            except (Exception, TypeError, ValueError):
                return await ctx.send('⚠️ Pokémon data did not include a valid Pokédex ID. Your fish is still in your Fish Basket; please try again shortly.')
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                owned_count, storage_capacity = pokemon_storage_status(c, uid)
                if owned_count >= storage_capacity:
                    transfer_error = pokemon_storage_full_message(owned_count, storage_capacity) + '\nYour fish remains in your Fish Basket.'
                    c.rollback()
                else:
                    row = c.execute('SELECT amount FROM pv_fish_inventory WHERE user_id=? AND fish_key=?', (uid, fish_key)).fetchone()
                    if not row or row[0] < 1:
                        transfer_error = f'🧺 You do not have **{fish_name}** in your Fish Basket.'
                        c.rollback()
                    else:
                        # Reserve the fish and create the box Pokémon in the same transaction.
                        cur = c.execute('UPDATE pv_fish_inventory SET amount=amount-1 WHERE user_id=? AND fish_key=? AND amount>0', (uid, fish_key))
                        if cur.rowcount != 1:
                            transfer_error = '🧺 That catch is no longer available in your basket.'
                            c.rollback()
                        else:
                            transfer_error = None
                            c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,xp,shiny,hp,max_hp,held_item,status_condition) VALUES(?,?,?,?,?,?,?,?,?,?)', (uid, dex_id, fish_name.lower(), 5, 0, 0, 20, 20, '', ''))
                            instance_id = c.execute('SELECT last_insert_rowid()').fetchone()[0]
                            existing = assign_box_id(c, uid, instance_id)
            if transfer_error:
                return await ctx.send(transfer_error)
        except sqlite3.Error as exc:
            return await ctx.send(f'❌ Database issue while transferring your catch. Your fish should remain safe; please try again. (`{type(exc).__name__}`)')
        e = discord.Embed(title='📦 Pokémon Transferred to Your Box!', description=f'**{fish_name}** ({rarity}) has left your Fish Basket and joined your Pokémon collection as a normal Pokémon.\n\n**Box ID:** `{existing}` · **Level:** 5\nUse `!box` to view it and `!team` to manage your team.', color=discord.Color.from_rgb(126, 82, 220))
        e.set_footer(text='PokéVanta Fishing • Fish are converted one at a time')
        await ctx.send(embed=e)

    @commands.command(name='hunt',aliases=['h','search'],description='Find a wild Pokémon and catch it by choosing from four buttons.')
    async def hunt(self,ctx):
        uid=ctx.author.id
        remaining=HUNT_COOLDOWNS.get(uid,0)-time.monotonic()
        if remaining>0:
            return await ctx.send(f'⏳ Catch cooldown: wait **{remaining:.1f}s** before hunting again.')
        try:
            with db() as c:
                wild=c.execute('SELECT dex_id,name FROM encounters WHERE user_id=?',(uid,)).fetchone()
                active=c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?',(uid,)).fetchone()
                if wild:
                    return await ctx.send('⚠️ You already have a Pokémon waiting. Choose one of its four buttons or use `!cancel`.')
                if active:
                    return await ctx.send('⚠️ You already have an active legendary boss! Defeat it with `!legendarybattle` before hunting again.')
                c.execute('INSERT OR IGNORE INTO hunt_counts(user_id,count) VALUES(?,0)',(uid,))
                count=c.execute('SELECT count FROM hunt_counts WHERE user_id=?',(uid,)).fetchone()[0]

            d=await random_pokemon()
            radiant=(random.randint(1,4096)==1)
            shiny=(not radiant and random.random()<1/2048)
            lvl=random.randint(3,20)
            with db() as c:
                c.execute('INSERT OR REPLACE INTO encounters(user_id,dex_id,name,shiny,level,hints_used,radiant) VALUES(?,?,?,?,?,0,?)',
                          (uid,d['id'],d['name'],int(shiny),lvl,int(radiant)))

            # Four distinct species; exactly one is the encountered Pokémon.
            pool=[p.get('name') for p in POKEMON_LIST if p.get('name') and p.get('name') != d['name']]
            distractors=random.sample(pool,min(3,len(pool)))
            options=[d['name']]+distractors
            random.shuffle(options)
            view=HuntChoiceView(self,owner_id=uid,dex_id=d['id'],answer=d['name'],options=options)
            pv_record_activity(uid,'hunt',1,getattr(ctx.guild,'id',None))

            title='🌿 A wild Pokémon appeared!'
            description=(f'**Catch progress:** {count}/50 • **Level:** {lvl}\n'
                         'Choose the correct Pokémon name below before it escapes!\n'
                         '⏱️ You have **30 seconds**. A wrong choice makes it escape.\n'
                         f'{RADIANT_EMOJI} **Radiant odds:** 1/4096 per hunt.')
            e=discord.Embed(title=title,description=description,color=discord.Color.green())
            if radiant:
                e.title=f'{RADIANT_EMOJI} A RADIANT Pokémon appeared!'
                e.description=f'{RADIANT_EMOJI} **INCREDIBLY RARE RADIANT ENCOUNTER!**\n'+description
                e.color=discord.Color.from_rgb(80,235,220)
                e.set_footer(text='RADIANT VARIANT • 1 in 4,096 hunt chance • Distinct from Shiny')
            elif shiny:
                e.description='✨ **A rare shiny Pokémon appeared!**\n'+description
                e.color=discord.Color.gold()

            attachment=None
            if radiant:
                try: attachment=await radiant_sprite_file(d,require_archive=True)
                except Exception as exc: print(f'RADIANTDEX hunt artwork failed for {d.get("name","unknown")}: {exc!r}')
            if attachment:
                e.set_image(url=f'attachment://{attachment.filename}')
                view.message=await ctx.reply(embed=e,file=attachment,view=view,mention_author=False)
            else:
                art=sprite(d,shiny=shiny)
                if art:e.set_image(url=art)
                view.message=await ctx.reply(embed=e,view=view,mention_author=False)
            ACTIVE_VIEWS[uid]=view
        except Exception as exc:
            await ctx.send(f'❌ Hunt error: `{exc}`')

    @commands.command(name='add',aliases=['addboss','bossadd'])
    async def add_boss_pokemon(self,ctx,*pokemon_ids:int):
        """Add owned Pokémon to the active raid team (six) or legendary boss team (three)."""
        uid=ctx.author.id
        if not pokemon_ids:
            return await ctx.send('Usage: `!add <pokemon_id> [pokemon_id ...]` — example: `!add 1 2 3`.')
        with db() as c:
            raid=c.execute('SELECT 1 FROM raid_encounters WHERE user_id=?',(uid,)).fetchone()
            boss=c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?',(uid,)).fetchone()
            if not raid and not boss:return await ctx.send('❌ Spawn a raid with `!raid spawn` or unlock a legendary boss first.')
            table='raid_party' if raid else 'boss_party'; limit=6 if raid else 3
            added=[]; errors=[]
            for requested_id in pokemon_ids:
                pokemon_id=resolve_box_id(c,uid,requested_id)
                if pokemon_id is None:
                    errors.append(f'ID `{requested_id}` is not yours (check `!box`)'); continue
                existing_rows=c.execute(f'SELECT slot,instance_id FROM {table} WHERE user_id=? ORDER BY slot',(uid,)).fetchall()
                if any(r[1]==pokemon_id for r in existing_rows):
                    errors.append(f'ID `{requested_id}` is already on the team'); continue
                if len(existing_rows)>=limit:
                    errors.append(f'ID `{requested_id}` not added: team is full'); continue
                row=c.execute('SELECT instance_id,name,level FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,uid)).fetchone()
                if not row:
                    errors.append(f'ID `{requested_id}` is not yours (check `!box`)'); continue
                used={r[0] for r in existing_rows}
                slot=next(i for i in range(1,limit+1) if i not in used)
                c.execute(f'INSERT INTO {table}(user_id,slot,instance_id) VALUES(?,?,?)',(uid,slot,pokemon_id))
                added.append(f'**{row[1].title()}** Lv.{row[2]} (ID `{requested_id}`)')
            count=c.execute(f'SELECT COUNT(*) FROM {table} WHERE user_id=?',(uid,)).fetchone()[0]
        lines=[]
        if added:
            team_label='Raid team' if raid else 'Boss team'
            lines.append('✅ Added: '+', '.join(added)+f'. {team_label}: **{count}/{limit}**.')
        if errors: lines.append('⚠️ '+ '; '.join(errors)+'.')
        if count==limit: lines.append('Team complete! Use `!raid battle`.' if raid else 'Team complete! Use `!legendarybattle`.')
        await ctx.send('\n'.join(lines) if lines else 'No Pokémon were added.')

    @commands.command(name='remove',aliases=['removeboss','bossremove'])
    async def remove_boss_pokemon(self,ctx,*args:str):
        """Remove Pokémon IDs from the boss team, or use !remove pass @user <quantity> as the developer."""
        uid=ctx.author.id
        if args and args[0].lower() == 'pass':
            if ctx.author.id not in OWNER_IDS:
                return await ctx.send('❌ This command is restricted to the bot developer.')
            mentions=list(getattr(ctx.message,'mentions',[]) or [])
            if len(args) != 3 or not mentions:
                return await ctx.send('Usage: `!remove pass @user <quantity>`.')
            try: quantity=int(args[2])
            except (TypeError,ValueError): return await ctx.send('❌ Quantity must be a whole number.')
            member=mentions[0]
            if quantity <= 0 or quantity > 100000:
                return await ctx.send('❌ Quantity must be between 1 and 100,000.')
            def remove_pass_action():
                with db() as c:
                    row=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='raid-pass'",(member.id,)).fetchone()
                    old=row[0] if row else 0
                    removed=min(old,quantity); new=old-removed
                    if row: c.execute("UPDATE inventory SET amount=? WHERE user_id=? AND item='raid-pass'",(new,member.id))
                return f'Removed **{removed:,} Raid Pass(es)** from {member.mention}. New balance: **{new:,}**.'
            with db() as c: current=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='raid-pass'",(member.id,)).fetchone()
            current_amount=current[0] if current else 0
            return await self.dev_confirmation(ctx,'Confirm Raid Pass removal',f'Remove up to **{quantity:,} Raid Pass(es)** from {member.mention}? Current balance: **{current_amount:,}**.',remove_pass_action)
        try: pokemon_ids=tuple(int(x) for x in args)
        except (TypeError,ValueError): return await ctx.send('Usage: `!remove <pokemon_id> [pokemon_id ...]` or `!remove pass @user <quantity>`.')
        if not pokemon_ids:
            return await ctx.send('Usage: `!remove <pokemon_id> [pokemon_id ...]` — example: `!remove 1 2`.')
        with db() as c:
            raid=c.execute('SELECT 1 FROM raid_encounters WHERE user_id=?',(uid,)).fetchone()
            boss=c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?',(uid,)).fetchone()
            if not raid and not boss:return await ctx.send('❌ You do not have an active raid or legendary encounter team to edit.')
            table='raid_party' if raid else 'boss_party'; limit=6 if raid else 3; label='Raid team' if raid else 'Boss team'
            removed=[]; missing=[]
            for requested_id in pokemon_ids:
                pokemon_id=resolve_box_id(c,uid,requested_id)
                if pokemon_id is None:
                    missing.append(str(requested_id)); continue
                row=c.execute(f'SELECT bp.slot,p.name FROM {table} bp JOIN pokemon p ON p.instance_id=bp.instance_id WHERE bp.user_id=? AND bp.instance_id=?',(uid,pokemon_id)).fetchone()
                if not row:
                    missing.append(str(requested_id)); continue
                c.execute(f'DELETE FROM {table} WHERE user_id=? AND instance_id=?',(uid,pokemon_id))
                removed.append(f'**{row[1].title()}** (ID `{requested_id}`)')
            # Re-pack slots so new additions fill the first available slots.
            remaining=c.execute(f'SELECT instance_id FROM {table} WHERE user_id=? ORDER BY slot',(uid,)).fetchall()
            c.execute(f'DELETE FROM {table} WHERE user_id=?',(uid,))
            for slot,row in enumerate(remaining,1):
                c.execute(f'INSERT INTO {table}(user_id,slot,instance_id) VALUES(?,?,?)',(uid,slot,row[0]))
            count=len(remaining)
        lines=[]
        if removed: lines.append('✅ Removed: '+', '.join(removed)+f'. {label}: **{count}/{limit}**.')
        if missing: lines.append('⚠️ Not on your active team: '+', '.join(f'`{x}`' for x in missing)+'.')
        if count<limit: lines.append('Add replacements with `!add <pokemon_id> [pokemon_id ...]`.')
        await ctx.send('\n'.join(lines) if lines else 'No Pokémon were removed.')

    @commands.command(name='legendarybattle',aliases=['lbattle','lgbattle','bossfight'],description='Fight your unlocked legendary boss; legendary battles have their own 60-second cooldown.')
    async def legendarybattle(self,ctx):
        uid=ctx.author.id
        dev_override=self.is_dev(ctx)
        if uid in self.active_boss_battles:
            return await ctx.send('⚔️ Your legendary battle is already in progress! Finish that battle before using `!legendarybattle` again.')
        with db() as c:
            boss=c.execute('SELECT dex_id,name,level,shiny FROM boss_encounters WHERE user_id=?',(uid,)).fetchone()
        # The configured dev can test boss battles without completing 10 hunts.
        # Dev-created/started bosses are guaranteed shiny, so winning grants the existing special item jackpot.
        if dev_override and not boss:
            candidates=[x for x in POKEMON_LIST if x['name'] in LEGENDARY_NAMES]
            if not candidates:
                return await ctx.send('❌ Legendary list is not loaded yet. Try `!legendarybattle` again shortly.')
            d=await pokemon_data(random.choice(candidates)['name'])
            with db() as c:
                c.execute('INSERT OR REPLACE INTO boss_encounters(user_id,dex_id,name,level,shiny) VALUES(?,?,?,?,1)',(uid,d['id'],d['name'],0))
                c.execute('DELETE FROM boss_party WHERE user_id=?',(uid,))
            boss=(d['id'],d['name'],0,1)
            await ctx.send(f'🛠️ **Dev override enabled:** you can start this boss without completing 10 hunts. This boss is guaranteed shiny; defeating it awards the boss Pokémon, normal battle rewards, and the **1,000,000 VantaCoin + 500 XP shiny jackpot**. Build your team with `!add <pokemon_id>` if needed.')
        elif dev_override and boss and not boss[3]:
            with db() as c:
                c.execute('UPDATE boss_encounters SET shiny=1 WHERE user_id=?',(uid,))
            boss=(boss[0],boss[1],boss[2],1)
            await ctx.send(f'🛠️ **Dev override enabled:** this boss is now guaranteed shiny. Defeating it awards the boss Pokémon, normal battle rewards, and the **1,000,000 VantaCoin + 500 XP shiny jackpot**.')
        with db() as c:
            # Re-read in case the dev override created/updated the encounter above.
            boss=c.execute('SELECT dex_id,name,level,shiny FROM boss_encounters WHERE user_id=?',(uid,)).fetchone()
            party=c.execute('SELECT p.* FROM boss_party bp JOIN pokemon p ON p.instance_id=bp.instance_id WHERE bp.user_id=? ORDER BY bp.slot',(uid,)).fetchall()
        if not boss:return await ctx.send('❌ No active boss encounter. Every 25th successful catch unlocks one (devs can use `!legendarybattle` directly).')
        if len(party)!=3:return await ctx.send(f'🧩 Your boss team has **{len(party)}/3 Pokémon**. Add them with `!add <pokemon_id>`; use `!box` to see IDs.')
        if all(r[8]<=0 for r in party):return await ctx.send('💤 All three Pokémon have fainted. Use a potion with `!useitem Potion <pokemon_id>` .')
        remaining = pv_battle_cooldown_remaining(uid, 'legendary')
        if remaining: return await ctx.send(f'⏳ Legendary battle cooldown: wait **{remaining}s** before starting another legendary battle.')
        lead=next((r for r in party if r[8]>0),party[0])
        # Scale boss level to the strongest of all three selected Pokémon, not the active lead.
        boss_level=min(300, max(r[4] for r in party)+random.randint(18,25))
        with db() as c:c.execute('UPDATE boss_encounters SET level=? WHERE user_id=?',(boss_level,uid))
        try:
            d=await pokemon_data(boss[0])
            d['_shiny']=bool(boss[3]);d['_level']=boss_level
        except Exception as exc:
            print(f'[LEGENDARY START] Boss data lookup failed for user={uid}: {exc!r}')
            return await ctx.send('⚠️ I could not load the Legendary boss right now. Your encounter and selected team are safe; try `!lbattle` again shortly.')
        with db() as c:
            encounter_still_exists=bool(c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?',(uid,)).fetchone())
        if not encounter_still_exists:
            return await ctx.send('🛑 Your Legendary encounter was cancelled while the battle was loading.')
        self.active_boss_battles.add(uid)
        v=NPCBattleView(uid,lead,d,boss=True,boss_shiny=bool(boss[3]),active_boss_battles=self.active_boss_battles)
        try:
            await v.build()
            e=discord.Embed(title='🔥 LEGENDARY BOSS — 3 VS 1',description=f'**Boss:** {display_name(d)} Lv. **{boss_level}**\nHP {hp_bar(max_hp(d,boss_level),max_hp(d,boss_level))}\nStatus: **Healthy**\n**Your squad:**\n'+'\n'.join(f'• **{r[3].title()}** Lv.{r[4]}\n  HP {hp_bar(r[8],r[9])}\n  Status: **{status_label(r[11] or "")}**' for r in party)+'\n\nChoose a move using the move buttons below. If a Pokémon faints, only the Switch button remains; select a healthy teammate to continue. Boss level is 18–25 levels above your highest-level teammate. Shiny status and odds were determined when this boss appeared.')
            e.color=discord.Color.dark_red()
            try: boss_art=await radiant_sprite_file(d)
            except Exception as exc:
                print(f'RADIANTDEX legendary boss artwork failed: {exc!r}')
                boss_art=None
            if boss_art: e.set_image(url=f'attachment://{boss_art.filename}')
            else:
                art=sprite(d,shiny=bool(boss[3]))
                if art:e.set_image(url=art)
            if uid not in self.active_boss_battles:
                v.stop()
                return await ctx.send('🛑 Your Legendary battle was cancelled while it was being prepared.')
            v.message=await ctx.send(embed=e,view=v,file=boss_art) if boss_art else await ctx.send(embed=e,view=v)
            if uid not in self.active_boss_battles:
                try: await v.message.edit(content='🛑 Legendary battle cancelled.',embed=None,view=None)
                except Exception: pass
                v.stop()
                return
            ACTIVE_VIEWS[uid]=v
            # Start the cooldown only after Discord successfully receives the battle.
            pv_start_battle_cooldown(uid, 'legendary')
        except Exception as exc:
            self.active_boss_battles.discard(uid)
            ACTIVE_VIEWS.pop(uid,None)
            print(f'[LEGENDARY START] Could not start battle for user={uid}: {exc!r}')
            return await ctx.send('⚠️ I could not post the Legendary battle controls. Your encounter and selected team are still saved; try `!lbattle` again shortly.')

    @commands.command(name='hint',aliases=['i','clue'],description='Get one of two hints for your current wild Pokémon.')
    async def hint(self,ctx):
        uid=ctx.author.id
        with db() as c:enc=c.execute('SELECT dex_id,name,shiny,level,hints_used,radiant FROM encounters WHERE user_id=?',(uid,)).fetchone()
        if not enc:return await ctx.send('❌ You have no active hunt. Use `!hunt` first.')
        if enc[4]>=2:return await ctx.send('❌ You have already used both hints for this Pokémon.')
        d=await pokemon_data(enc[0]); used=enc[4]
        # Progressive letter-reveal hints: both hints show missing letters inside the name.
        # Spaces and hyphens stay visible; hint 2 reveals more internal letters than hint 1.
        answer=display_name(d)
        chars=list(answer)
        letter_positions=[i for i,ch in enumerate(chars) if ch.isalpha()]
        if len(letter_positions)<=2:
            masked=''.join(ch if ch.isalpha() or not ch.isalpha() else ch for ch in chars)
        else:
            first,last=letter_positions[0],letter_positions[-1]
            for rank,pos in enumerate(letter_positions):
                if pos in (first,last):
                    continue
                # Hint 1 reveals about one third of inner letters; hint 2 reveals about two thirds.
                revealed = (rank % 3 == 0) if used == 0 else (rank % 3 == 0 or rank % 2 == 0)
                if not revealed:
                    chars[pos]='_'
            masked=' '.join(chars) if ' ' not in chars else ''.join(chars)
            # Keep the name readable with spaces between masked letters, e.g. P _ k _ _ n.
            if ' ' not in answer and '-' not in answer:
                masked=' '.join(chars)
        hint_number=used+1
        remaining=1-used
        msg=f'🔎 **Hint {hint_number}/2:** Pokémon name: **{masked}**'
        if used==0:
            msg+='\n*One more hint is available and will reveal more letters.*'
        with db() as c:c.execute('UPDATE encounters SET hints_used=? WHERE user_id=?',(used+1,uid))
        await ctx.send(msg)

    @commands.command(name='catch',aliases=['c','guess'],description='Guess and automatically catch a wild Pokémon.')
    async def catch(self,ctx,*,name:str):
        uid=ctx.author.id
        remaining=HUNT_COOLDOWNS.get(uid,0)-time.monotonic()
        if remaining>0 and not getattr(ctx,'button_catch',False):
            return await ctx.send(f'⏳ Catch cooldown: wait **{remaining:.1f}s**.')
        def norm(value):
            return re.sub(r'[^a-z0-9]', '', value.lower().replace('♀','f').replace('♂','m'))
        guess=norm(name)

        # Global shiny encounter takes priority. A SQLite write lock makes the
        # claim atomic, so only the first correct user can receive this Pokémon.
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            global_enc=None if (getattr(ctx,'button_catch',False) and not getattr(ctx,'button_global',False)) else c.execute('SELECT dex_id,name,shiny,level,iv_hp,iv_attack,iv_defense,iv_sp_attack,iv_sp_defense,iv_speed FROM global_encounter WHERE id=1').fetchone()
            if global_enc:
                if guess != norm(global_enc[1]) and guess != str(global_enc[0]):
                    c.commit()
                    return await ctx.send(f'❌ **{name}** is incorrect! The server-wide shiny is still available — keep guessing!')
                # Remove it while holding the write lock so no second user can claim it.
                c.execute('DELETE FROM global_encounter WHERE id=1')
                c.commit()
                enc=(global_enc[0],global_enc[1],global_enc[2],global_enc[3],0,0,*global_enc[4:10])
                is_global=True
            else:
                c.commit()
                enc=c.execute('SELECT dex_id,name,shiny,level,hints_used,radiant FROM encounters WHERE user_id=?',(uid,)).fetchone()
                is_global=False
        if not enc:
            return await ctx.send('❌ No active Pokémon to catch. Use `!hunt` — or wait for a server-wide shiny spawn!')
        if not is_global and guess != norm(enc[1]) and guess != str(enc[0]):
            return await ctx.send(f'❌ **{name}** is incorrect! The wild Pokémon is still there — try again or use `!hint`.')
        try:
            d=await pokemon_data(enc[0]); mh=max_hp(d,enc[3])
        except Exception as exc:
            # A server-wide encounter is reserved before the API lookup to prevent
            # two trainers claiming it. Restore that reservation if the lookup fails.
            if is_global:
                with db() as restore_conn:
                    restore_conn.execute(
                        'INSERT OR IGNORE INTO global_encounter(id,dex_id,name,shiny,level,spawned_by,iv_hp,iv_attack,iv_defense,iv_sp_attack,iv_sp_defense,iv_speed) VALUES(1,?,?,?,?,NULL,?,?,?,?,?,?)',
                        (enc[0],enc[1],enc[2],enc[3],*enc[6:12])
                    )
            print(f'Catch data lookup failed for user {uid}, dex_id={enc[0]!r}: {type(exc).__name__}: {exc}')
            return await ctx.send('⚠️ I could not load this Pokémon from PokéAPI right now. Your encounter has been restored—please try `!catch <name>` again in a moment.')
        radiant=bool(enc[5]) if len(enc)>5 else False
        rare_variant=bool(enc[2]) or radiant
        with db() as c:
            owned_count, storage_capacity = pokemon_storage_status(c, uid)
            if not rare_variant and owned_count >= storage_capacity:
                return await ctx.send(pokemon_storage_full_message(owned_count, storage_capacity) + '\nYour wild encounter has been kept. Catch it after making room.')
            ivs=tuple(enc[6:12]) if len(enc)>=12 and all(v is not None for v in enc[6:12]) else tuple(random.randint(0,31) for _ in range(6))
            cur=c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp,radiant,iv_hp,iv_attack,iv_defense,iv_sp_attack,iv_sp_defense,iv_speed) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)',(uid,d['id'],d['name'],enc[3],enc[2],mh,mh,int(radiant),*ivs)); iid=cur.lastrowid
            stored_row=c.execute('SELECT unclaimed FROM pokemon WHERE instance_id=? AND user_id=?',(iid,uid)).fetchone()
            stored=bool(stored_row)
            is_unclaimed=bool(stored_row and stored_row[0])
            box_id=assign_box_id(c,uid,iid) if stored else None
            # Register only Pokémon actually retained by the player.
            if stored:
                c.execute('INSERT OR IGNORE INTO pokedex_entries(user_id,dex_id,name,shiny) VALUES(?,?,?,?)',(uid,int(enc[0]),d['name'],int(bool(enc[2]))))
            radiant_dex_id = assign_radiant_dex_id(c,uid,int(enc[0]),d['name']) if radiant and stored else None
            if stored and not is_unclaimed and not c.execute('SELECT 1 FROM team WHERE user_id=?',(uid,)).fetchone():
                c.execute('INSERT OR REPLACE INTO team(user_id,slot,instance_id) VALUES(?,?,?)',(uid,1,iid))
            if not is_global:
                c.execute('DELETE FROM encounters WHERE user_id=?',(uid,))
        HUNT_COOLDOWNS[uid]=time.monotonic()+HUNT_COOLDOWN_SECONDS
        active_hunt_view=ACTIVE_VIEWS.pop(uid,None)
        if isinstance(active_hunt_view,HuntChoiceView):
            active_hunt_view.claimed=True
            active_hunt_view.stop()
            if active_hunt_view.message:
                try: await active_hunt_view.message.edit(view=None)
                except Exception: pass
        pv_record_activity(uid,'catch',1,getattr(ctx.guild,'id',None))
        pv_candy_quest_progress(uid, 'catch')
        if bool(enc[2]):
            pv_record_activity(uid,'shiny_catch',1,getattr(ctx.guild,'id',None))
        fossil_species = {'omanyte','omastar','kabuto','kabutops','aerodactyl','lileep','cradily','anorith','armaldo','cranidos','rampardos','shieldon','bastiodon','tirtouga','carracosta','archen','archeops','tyrunt','tyrantrum','amaura','aurorus'}
        if str(d.get('name','')).strip().lower().replace(' ','-') in fossil_species:
            pv_record_activity(uid,'fossil_catch',1,getattr(ctx.guild,'id',None))
        # Every successful catch pays 100 VantaCoins and 25 XP. No random item drops.
        catch_coin_reward = 100
        add_progress(uid,coins=catch_coin_reward,xp=25)
        if is_global:
            change_item(uid,'rare-candy',5)
            change_item(uid,'elite-charged-tm',1)
        if bool(enc[2]) and ctx.guild:
            await log_rare_shiny_event(ctx.guild, ctx.author, display_name(d), action='caught', level=enc[3], image_url=sprite(d, shiny=True))
        boss_unlocked=False
        catch_progress=None
        if not is_global:
            with db() as c:
                c.execute('INSERT OR IGNORE INTO hunt_counts(user_id,count) VALUES(?,0)',(uid,))
                previous=c.execute('SELECT count FROM hunt_counts WHERE user_id=?',(uid,)).fetchone()[0]
                progressed=previous+1
                # Every 25th successful catch unlocks a boss, including catch 50.
                # The 50th catch also receives the improved 1/250 shiny odds.
                # After the 50th catch, progress rolls over to 0 for the next cycle.
                boss_unlocked = (progressed % 25 == 0)
                catch_progress = progressed % 50
                is_fiftieth_catch = (progressed == 50)
                c.execute('UPDATE hunt_counts SET count=? WHERE user_id=?',(catch_progress,uid))
        note=' **You were the first to guess it!**' if is_global else ''
        variant=(RADIANT_EMOJI + ' RADIANT ') if radiant else ('✨ SHINY ' if enc[2] else '')
        if is_unclaimed:
            storage_note=f'\n📥 Saved in `!unclaimed` · Unclaimed ID: `{iid}`.'
        elif rare_variant and not stored:
            storage_note='\n⚠️ Your Unclaimed Storage is full (10/10), so this rare Pokémon vanished.'
        else:
            storage_note=f' ID: `{box_id}`'
        response=f'🎉 {ctx.author.mention} caught {variant}{display_name(d)}!{note}{storage_note}' + (f' • Radiant Dex ID: `R{radiant_dex_id:04d}`' if radiant_dex_id else '') + '\n💰 Reward: **+'+str(catch_coin_reward)+' coins**' + ' • ⭐ **+25 XP**'
        if is_global:
            response += '\n🎁 Server-wide reward: **5 Rare Candies + 1 Elite Charged TM**.'
        if not is_global:
            response+=f'\n📈 Catch progress: **{catch_progress}/50**.'
        if boss_unlocked:
            candidates=[x for x in POKEMON_LIST if x['name'] in LEGENDARY_NAMES]
            if candidates:
                boss_data=await pokemon_data(random.choice(candidates)['name'])
                # The 50th successful catch gets improved shiny odds for its boss: 1/250.
                shiny_denominator = 250 if is_fiftieth_catch else 1000
                boss_shiny = (random.randint(1, shiny_denominator) == 1)
                with db() as c:
                    c.execute('INSERT OR REPLACE INTO boss_encounters(user_id,dex_id,name,level,shiny) VALUES(?,?,?,?,?)',(uid,boss_data['id'],boss_data['name'],0,int(boss_shiny)))
                    c.execute('DELETE FROM boss_party WHERE user_id=?',(uid,))
                odds_text = '1/250 (50th-catch bonus!)' if is_fiftieth_catch else '1/1000'
                boss_embed=discord.Embed(title='🔥 LEGENDARY BOSS CHALLENGE UNLOCKED!',description=f'**{display_name(boss_data)}** has appeared!\n**Type:** {type_text(boss_data)}\n**Boss level will be revealed after you select all 3 Pokémon.**\nShiny odds: **{odds_text}**.\n\nYou completed {progressed} successful catches in this cycle! Build a team of exactly **3 Pokémon** with `!add <pokemon_id>` (use `!box` for IDs), then start with `!legendarybattle`. The boss level will be 18–25 levels higher than your highest-level teammate.')
                if sprite(boss_data,shiny=boss_shiny): boss_embed.set_image(url=sprite(boss_data,shiny=boss_shiny))
                response+='\n\n'+f'🔥 **Legendary boss unlocked!** Your next encounter is ready — use `!add <pokemon_id>` to select three Pokémon, then `!legendarybattle`.'
                await ctx.send(response)
                return await ctx.send(embed=boss_embed)
        # Successful catches use a compact text-only confirmation.
        # Do not attach Pokémon artwork or create a catch embed for any variant.
        return await ctx.send(response)

    @commands.command(name='cancel',aliases=['stop','quit'])
    async def cancel(self,ctx):
        """Cancel a scheduled match, trade, or this user's pending encounter/battle."""
        # Match announcements share this existing !cancel command to avoid duplicate registration.
        if ctx.guild:
            active = getattr(self.bot, 'active_match_announces', {})
            state = active.get(ctx.guild.id)
            # Only a member with Manage Server may cancel the server-wide
            # announcement. Other users must still be able to cancel their own
            # Pokémon battle/trade/encounter while an announcement is scheduled.
            can_manage_match = bool(ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild)
            if state and can_manage_match:
                task = state.get('task')
                if task and task is not asyncio.current_task():
                    task.cancel()
                    return await ctx.send('🛑 Match setup/schedule cancelled.')
        trade = ACTIVE_TRADES.get(TRADE_BY_USER.get(ctx.author.id))
        if trade:
            await end_trade(trade, f'🚫 Trade cancelled by <@{ctx.author.id}>. No Pokémon or VantaCoins were transferred.')
            return
        uid=ctx.author.id; changes=[]
        # Inspect first; leave non-hunt battle views registered until the shared
        # cleanup block below can retrieve and stop them. Popping here used to
        # make the later NPC/PvP/Legendary cancellation handler see None.
        hunt_view=ACTIVE_VIEWS.get(uid)
        if isinstance(hunt_view,HuntChoiceView):
            ACTIVE_VIEWS.pop(uid,None)
            hunt_view.claimed=True
            hunt_view.stop()
            if hunt_view.message:
                try: await hunt_view.message.edit(content='🛑 Hunt cancelled. Use `!hunt` when ready.',embed=None,view=None)
                except Exception: pass
            changes.append('wild hunt buttons')
        with db() as c:
            if c.execute('DELETE FROM encounters WHERE user_id=?',(uid,)).rowcount: changes.append('wild hunt')
            if c.execute('DELETE FROM boss_encounters WHERE user_id=?',(uid,)).rowcount: changes.append('boss encounter')
            c.execute('DELETE FROM boss_party WHERE user_id=?',(uid,))
            if c.execute('DELETE FROM raid_encounters WHERE user_id=?',(uid,)).rowcount:
                c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'raid-pass', 1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1",(uid,))
                changes.append('raid (Raid Pass refunded)')
            c.execute('DELETE FROM raid_party WHERE user_id=?',(uid,))
        self.active_boss_battles.discard(uid)
        partner=self.challenges.pop(uid,None)
        if partner is not None:
            self.challenges.pop(partner,None)
            # Both participants reference the same invitation view; remove the
            # partner's registry entry too so RPG commands are not falsely locked.
            ACTIVE_VIEWS.pop(partner,None)
            changes.append('challenge')
        view=ACTIVE_VIEWS.pop(uid,None)
        if view:
            try:
                if isinstance(view,PvPBattle):
                    view.over=True
                    ACTIVE_VIEWS.pop(view.a,None);ACTIVE_VIEWS.pop(view.b,None)
                    if view.message: await view.message.edit(content=f'🛑 Battle cancelled by <@{uid}>.',embed=None,view=None)
                elif getattr(view,'message',None):
                    if hasattr(view,'active_boss_battles') and view.active_boss_battles is not None:view.active_boss_battles.discard(uid)
                    await view.message.edit(content=f'🛑 Battle cancelled by <@{uid}>.',embed=None,view=None)
                    if isinstance(view, discord.ui.View): view.stop()
                else:view.stop()
                changes.append('battle/menu')
            except Exception: pass
        if changes:return await ctx.send('🛑 Cancelled: **'+', '.join(changes)+'**. You can start again whenever you are ready.')
        await ctx.send('ℹ️ You do not have an active hunt, challenge, or battle to cancel.')

    @commands.command(name='fix',aliases=['repair'])
    async def fix(self,ctx):
        """Dev-only recovery tool; reply to the bot's stuck message with !fix."""
        if not self.is_dev(ctx): return
        ref=ctx.message.reference
        if not ref or not ref.message_id:
            return await ctx.send('Reply directly to the bot message that is stuck, then type `!fix`.')
        try: target=ref.resolved or await ctx.channel.fetch_message(ref.message_id)
        except Exception:return await ctx.send('❌ I could not access that replied-to message. Check bot permissions and try again.')
        if target.author.id != self.bot.user.id:
            return await ctx.send('❌ Reply to a message sent by this bot, then run `!fix`.')
        # Recover temporary state for the dev; for another user's stuck interaction, mention that user in the bot message.
        affected=ctx.author.id
        target_text=(target.content or '')+'\n'+'\n'.join((e.description or '') for e in target.embeds)
        match=re.search(r'<@!?(\d+)>',target_text)
        if match: affected=int(match.group(1))
        changes=[]
        with db() as c:
            if c.execute('DELETE FROM encounters WHERE user_id=?',(affected,)).rowcount:changes.append('wild encounter')
            if c.execute('DELETE FROM boss_encounters WHERE user_id=?',(affected,)).rowcount:changes.append('boss encounter')
            c.execute('DELETE FROM boss_party WHERE user_id=?',(affected,))
        partner=self.challenges.pop(affected,None)
        if partner is not None:self.challenges.pop(partner,None);changes.append('challenge state')
        view=ACTIVE_VIEWS.pop(affected,None)
        if view:
            try:
                if isinstance(view,PvPBattle):
                    view.over=True;ACTIVE_VIEWS.pop(view.a,None);ACTIVE_VIEWS.pop(view.b,None)
                    if view.message:await view.message.edit(content='🛠️ This battle was reset by a developer. Start a new one.',embed=None,view=None)
                elif getattr(view,'message',None):
                    if hasattr(view,'active_boss_battles') and view.active_boss_battles is not None:view.active_boss_battles.discard(affected)
                    await view.message.edit(content='🛠️ This interaction was reset by a developer. Run the command again.',embed=None,view=None)
                else:view.stop()
                changes.append('stuck buttons/battle')
            except Exception:pass
        if not changes:changes.append('temporary state checked; no stuck state was found')
        await ctx.send(f'🛠️ **Fix applied for <@{affected}>:** '+', '.join(changes)+'. This resets common temporary glitches; it cannot automatically repair every possible code/database error.')

    @commands.command(name='help', aliases=['commands', '?'], description='Show help categories, or all commands in one category.')
    async def help_command(self, ctx, *, category: str = None):
        """Show one general help embed, or one embed for a selected category."""
        developer_only = {
            'add', 'remove', 'pokemonadd', 'mufasa', 'pass', 'banbot', 'unbanbot',
            'ban', 'unban', 'coinsadd', 'removecoins', 'removepokemon',
            'setupitememojis', 'setupvantacoin', 'tagset', 'tagdelete', 'ccset',
            'ccdelete', 'eventimage', 'eventtoken', 'eventitem', 'gamelogs'
        }
        categories = {
            'start': 'Adventure', 'profile': 'Adventure', 'rpg': 'Exploration & Quests', 'rpgprofile': 'Exploration & Quests', 'trainers': 'Exploration & Quests', 'trainer': 'Exploration & Quests', 'gyms': 'Exploration & Quests', 'gym': 'Exploration & Quests', 'badges': 'Exploration & Quests', 'rival': 'Exploration & Quests', 'regions': 'Exploration & Quests', 'region': 'Exploration & Quests', 'travel': 'Exploration & Quests', 'explore': 'Exploration & Quests', 'hidden': 'Exploration & Quests', 'cave': 'Exploration & Quests', 'typemaster': 'Exploration & Quests', 'typequiz': 'Exploration & Quests', 'explorem': 'Exploration & Quests', 'egg': 'Exploration & Quests', 'eggs': 'Exploration & Quests', 'dungeon': 'Exploration & Quests', 'mega': 'Exploration & Quests', 'quest': 'Exploration & Quests', 'quests': 'Exploration & Quests', 'guild': 'Exploration & Quests', 'fish': 'Fishing & Events', 'events': 'Fishing & Events', 'event': 'Fishing & Events', 'eventhelp': 'Fishing & Events', 'missions': 'Fishing & Events', 'missionclaim': 'Fishing & Events', 'missionboard': 'Fishing & Events', 'mprewards': 'Fishing & Events', 'mpclaim': 'Fishing & Events', 'hunt': 'Adventure', 'hint': 'Adventure', 'catch': 'Adventure', 'cancel': 'Adventure', 'fix': 'Adventure',
            'pokedex': 'Box & Pokédex', 'dex': 'Box & Pokédex', 'box': 'Box & Pokédex', 'unclaimed': 'Box & Pokédex', 'info': 'Box & Pokédex', 'moves': 'Box & Pokédex',
            'select': 'Teams & Battles', 'setteam': 'Teams & Battles', 'team': 'Teams & Battles', 'legendarybattle': 'Teams & Battles', 'battle': 'Teams & Battles', 'challenge': 'Teams & Battles',
            'raid': 'Raids & Candies', 'candy': 'Raids & Candies', 'candyquests': 'Raids & Candies',
            'add': 'Developer Controls', 'remove': 'Developer Controls',
            'trade': 'Trading', 'tradeadd': 'Trading', 'traderemove': 'Trading', 'tradeconfirm': 'Trading',
            'shop': 'Coins & Shop', 'market': 'Coins & Shop', 'give': 'Coins & Shop', 'daily': 'Coins & Shop', 'balance': 'Coins & Shop', 'bal': 'Coins & Shop', 'leaderboard': 'Coins & Shop', 'bet': 'Coins & Shop', 'speak': 'Server Setup',
            'inventory': 'Inventory & Items', 'giveitem': 'Inventory & Items', 'takeitem': 'Inventory & Items', 'useitem': 'Inventory & Items', 'usetm': 'Inventory & Items',
            'roll': 'Utilities', 'choose': 'Utilities', 'poll': 'Utilities', 'serverinfo': 'Utilities', 'userinfo': 'Utilities', 'remind': 'Utilities',
            'tag': 'Tags & Custom Commands', 'tags': 'Tags & Custom Commands', 'tagset': 'Tags & Custom Commands', 'tagdelete': 'Tags & Custom Commands', 'ccset': 'Tags & Custom Commands', 'ccdelete': 'Tags & Custom Commands',
            'mute': 'Moderation', 'unmute': 'Moderation', 'kick': 'Moderation', 'clear': 'Moderation', 'slowmode': 'Moderation', 'lock': 'Moderation', 'unlock': 'Moderation', 'warn': 'Moderation', 'warnings': 'Moderation', 'clearwarnings': 'Moderation', 'removewarn': 'Moderation', 'role': 'Moderation', 'dump': 'Moderation',
            'ping': 'Utilities',
            'setwelcome': 'Server Setup', 'setgoodbye': 'Server Setup', 'setlog': 'Server Setup', 'setautorole': 'Server Setup', 'setstarboard': 'Server Setup', 'rradd': 'Server Setup', 'rrremove': 'Server Setup', 'automodword': 'Server Setup', 'automodwords': 'Server Setup', 'setnick': 'Server Setup', 'roleadd': 'Server Setup', 'roleremove': 'Server Setup', 'rolecreate': 'Server Setup', 'roledelete': 'Server Setup', 'announce': 'Server Setup',
            'banbot': 'Developer Controls', 'unbanbot': 'Developer Controls', 'ban': 'Developer Controls', 'unban': 'Developer Controls', 'coinsadd': 'Developer Controls', 'removecoins': 'Developer Controls', 'removepokemon': 'Developer Controls', 'pokemonadd': 'Developer Controls', 'mufasa': 'Developer Controls', 'pass': 'Developer Controls', 'eventimage': 'Developer Controls', 'eventtoken': 'Developer Controls', 'eventitem': 'Developer Controls', 'gamelogs': 'Developer Controls', 'devhelp': 'Developer Controls', 'setupitememojis': 'Developer Setup', 'setupvantacoin': 'Developer Setup'
        }
        category_aliases = {
            'box': 'Box & Pokédex', 'dex': 'Box & Pokédex', 'pokedex': 'Box & Pokédex', 'pokemon': 'Box & Pokédex',
            'adventure': 'Adventure', 'exploration': 'Exploration & Quests', 'world': 'Exploration & Quests', 'event': 'Fishing & Events', 'events': 'Fishing & Events', 'fishing': 'Fishing & Events', 'angler': 'Fishing & Events', 'hunt': 'Adventure', 'battle': 'Teams & Battles', 'teams': 'Teams & Battles',
            'raid': 'Raids & Candies', 'candy': 'Raids & Candies', 'candyquests': 'Raids & Candies', 'candyquest': 'Raids & Candies', 'candytrail': 'Raids & Candies', 'trade': 'Trading', 'shop': 'Coins & Shop', 'market': 'Coins & Shop', 'm': 'Coins & Shop', 'coins': 'Coins & Shop',
            'items': 'Inventory & Items', 'inventory': 'Inventory & Items', 'utility': 'Utilities', 'utilities': 'Utilities', 'fun': 'Utilities',
            'tags': 'Tags & Custom Commands', 'custom': 'Tags & Custom Commands', 'mod': 'Moderation', 'moderation': 'Moderation',
            'config': 'Server Setup', 'setup': 'Server Setup', 'server': 'Server Setup', 'dev': 'Developer Controls', 'developer': 'Developer Controls',
            'developer setup': 'Developer Setup', 'exploration': 'Exploration & Quests', 'world': 'Exploration & Quests', 'explore': 'Exploration & Quests', 'egg': 'Exploration & Quests', 'eggs': 'Exploration & Quests', 'dungeon': 'Exploration & Quests', 'mega': 'Exploration & Quests', 'quest': 'Exploration & Quests', 'quests': 'Exploration & Quests', 'guild': 'Exploration & Quests', 'giveaway': 'Giveaways', 'giveawaystart': 'Giveaways', 'gstart': 'Giveaways', 'giveawayend': 'Giveaways', 'gend': 'Giveaways', 'giveawayreroll': 'Giveaways', 'greroll': 'Giveaways', 'removewarn': 'Moderation', 'removewarning': 'Moderation', 'delwarn': 'Moderation', 'rwarn': 'Moderation'
        }
        requested = (category or '').strip().lower()
        requested_category = category_aliases.get(requested)
        if requested and not requested_category:
            requested_category = next((v for v in set(categories.values()) if v.lower() == requested), None)
        if requested and not requested_category:
            requested_category = None
        if requested and not requested_category:
            return await ctx.send('Unknown help category. Use `!help` to see the available categories. Example: `!help box`.')

        command_rows = []
        for command in self.bot.walk_commands():
            if command.hidden:
                continue
            root_name = command.qualified_name.split()[0]
            cat = categories.get(root_name, 'Utilities')
            if requested_category and cat != requested_category:
                continue
            is_dev = root_name in developer_only
            # Build readable usage from registered parameters; avoid exposing generic <args> placeholders.
            signature = (getattr(command, 'signature', '') or '').strip()
            params = getattr(command, 'clean_params', {}) or {}
            if params:
                usage_parts = []
                for param_name, param in params.items():
                    name = param_name.replace('_', ' ')
                    annotation = getattr(param, 'annotation', None)
                    if annotation is discord.Member or annotation is discord.User:
                        name = 'user'
                    elif annotation is int:
                        name = 'number' if name in ('amount', 'count', 'quantity', 'seconds') else name
                    if getattr(param, 'kind', None) == inspect.Parameter.KEYWORD_ONLY:
                        usage_parts.append(f'<{name}...>')
                    elif getattr(param, 'default', inspect.Parameter.empty) is not inspect.Parameter.empty:
                        usage_parts.append(f'[{name}]')
                    else:
                        usage_parts.append(f'<{name}>')
                usage = f'!{command.qualified_name} ' + ' '.join(usage_parts)
            else:
                usage = f'!{command.qualified_name}'
            desc = next((line.strip() for line in (command.help or command.description or '').splitlines() if line.strip()), '')
            if not desc:
                known_descriptions = {
                    'box': 'View your Pokémon collection and manage stored Pokémon.',
                    'pokedex': 'Look up a Pokémon species, stats, types, abilities, and artwork.',
                    'dex': 'Browse the Pokédex by generation or category.',
                    'select': 'Select a Pokémon from your collection for your active team.',
                    'setteam': 'Set a Pokémon into a team slot.',
                    'team': 'View your current Pokémon team.',
                    'start': 'Begin your PokéVanta adventure.',
                    'hunt': 'Search for a wild Pokémon encounter.',
                    'fish': 'Fish for Pokémon, manage your Fish Basket, sell catches, or transfer one into your normal box.',
                    'event': 'View global event progress, join events, and claim event rewards.',
                    'events': 'Browse global event types and their rewards.',
                    'eventhelp': 'View the complete event and fishing command guide.',
                    'hint': 'Get a hint about the current encounter.',
                    'catch': 'Attempt to catch the currently encountered Pokémon.',
                    'cancel': 'Cancel your current hunt, challenge, or battle.',
                    'raid': 'View or start available raid content.',
                    'candy': f'Use {item_display("rare-candy", "Rare Candies")} to level up a Pokémon.',
                    'candyquests': f'Complete daily catching, battle, and fishing challenges to earn up to 20 {item_emoji("rare-candy")} Rare Candies per day.',
                    'trade': 'Start a Pokémon trade with another trainer.',
                    'tradeadd': 'Add one of your Pokémon or items to the active trade.',
                    'traderemove': 'Remove an offer from the active trade.',
                    'tradeconfirm': 'Confirm the active trade when both trainers are ready.',
                    'shop': 'Browse the shop and purchase available items.',
                    'market': 'Browse the player-to-player Pokémon market. Use !m as a short alias; supports view, offer, buy, listings, remove, and claim.',
                    'give': 'Transfer VantaCoins to another trainer from your balance.',
                    'profile': 'View your adventure stats, trainer progress, coins, and Pokémon collection.',
                    'speak': 'Post an announcement embed with text and optional attached GIF, image, or video to a chosen channel.',
                    'daily': 'Claim your daily rewards.',
                    'balance': 'View your VantaCoin balance and trainer progress.',
                    'inventory': 'View items in your inventory.',
                    'giveitem': 'Give an item to a Pokémon in your collection.',
                    'takeitem': 'Remove a held item from a Pokémon.',
                    'useitem': 'Use an item on a Pokémon.',
                    'usetm': 'Teach a Pokémon a move using a TM.',
                    'lock': 'Prevent the default server role from sending messages in this channel.',
                    'unlock': 'Restore the default server role’s normal channel permissions.',
                    'slowmode': 'Set the channel slowmode delay.',
                    'clear': 'Delete a specified number of recent messages.',
                    'kick': 'Kick a member from this server.',
                    'mute': 'Timeout a member in this server.',
                    'unmute': 'Remove a member timeout.',
                    'warn': 'Issue a moderation warning to a member.',
                    'warnings': 'View a member’s moderation warnings.',
                    'clearwarnings': 'Clear a member’s stored warnings.',
                    'role': 'Toggle a role for a member. Requires Manage Roles and respects role hierarchy.',
                    'dump': 'List usernames and user IDs of everyone with a role, without mentioning them.',
                    'ping': 'Show WebSocket latency and command response time.',
                    'serverinfo': 'Show information about this server.',
                    'userinfo': 'Show information about a server member.',
                    'roll': 'Roll a random number.',
                    'choose': 'Choose one option at random from the provided choices.',
                    'poll': 'Create a poll for server members.',
                    'leaderboard': 'Show the top trainers by VantaCoins.',
                    'fix': 'Developer-only tool to reset common stuck game interactions.',
                    'regions': 'View the nine-region world atlas and your unlocks.',
                    'region': 'View or travel to an unlocked Pokémon region.',
                    'travel': 'Travel between discovered locations in your current region.',
                    'explore': 'Explore your current location for Pokémon, eggs, useful items, interactive Pokémon riddles and treasure-search mini-games.',
                    'egg': 'Claim a starter egg, view egg commands or hatch an incubated egg.',
                    'eggs': 'View your egg collection and incubation progress.',
                    'dungeon': 'Explore persistent multi-floor Mystery Dungeon runs.',
                    'mega': 'Manage Mega Stones and prepare a temporary Mega Evolution.',
                    'quest': 'View or claim a legendary questline objective.',
                    'quests': 'View all legendary questlines and their progress.',
                    'guild': 'Create, join, view and contribute to multiplayer Trainer Guilds.',
                    'rpg': 'Show the complete MMORPG guide and the recommended order for playing the new adventure system.',
                    'rpgprofile': 'View your separate MMORPG Trainer Level, Trainer XP, trainer wins, badges and rival victories.',
                    'trainers': 'Show trainers available at your current region location.',
                    'trainer': 'Challenge location-specific regional trainers using your selected Pokémon team.',
                    'trainer challenge': 'Battle a trainer at your current location. Defeat all of their Pokémon to earn rewards.',
                    'gyms': 'View regional gym leaders, badge requirements and your trainer progress.',
                    'gym': 'Challenge the regional gym after defeating its three trainers.',
                    'gym challenge': 'Battle your current region gym leader after meeting the trainer and location requirements.',
                    'badges': 'View the gym badges earned across all nine regions.',
                    'rival': 'Challenge your regional rival after earning the local gym badge.',
                    'egg claim': 'Claim your one-time Starter Egg. Additional eggs can be discovered through exploration and dungeons.',
                    'egg hatch': 'Hatch an egg after it has reached its required incubation progress.',
                    'dungeon list': 'Browse the four Mystery Dungeons and their floor counts.',
                    'dungeon enter': 'Enter a Mystery Dungeon. You need at least one healthy Pokémon on your selected team.',
                    'dungeon status': 'Check your saved Mystery Dungeon run and current floor.',
                    'dungeon explore': 'Start a real Pokémon battle for the current floor. Win to advance and earn dungeon rewards.',
                    'dungeon leave': 'Leave your active Mystery Dungeon while keeping rewards already earned.',
                    'mega stones': 'View the Mega Stones in your collection.',
                    'mega activate': 'Use a matching Mega Stone to prepare a temporary Mega boost for a supported battle.',
                    'quests': 'View all five Legendary Questlines and your regional exploration progress.',
                    'quest': 'View a quest, claim its completed objective, or summon its Legendary guardian.',
                    'guild create': 'Found a Trainer Guild for 5,000,000 VantaCoins. The fee is deducted only if creation succeeds.',
                    'guild join': 'Join an existing Trainer Guild by its name.',
                    'guild leave': 'Leave your current Trainer Guild. Guild leaders must transfer leadership if members remain.',
                    'guild info': 'View your guild level, XP, leader and member list.',
                    'guild contribute': 'Contribute 100–100,000 VantaCoins to your guild in exchange for guild XP.',
                    'guild transfer': 'Transfer guild leadership to another member of your guild.',
                    'guild missions': 'View weekly shared guild objectives for exploration, trainer victories and dungeon floors.',
                    'guild mission': 'Claim completed weekly guild objectives as the Guild Leader.',
                    'guild mission claim': 'Claim a completed weekly guild mission for Guild XP.',
                    'guild boss': 'View your guild’s weekly boss challenge progress.',
                    'guild boss challenge': 'Battle the weekly guild boss. Five different member victories defeat it and award Guild XP.',
                    'guild leaderboard': 'View the top Trainer Guilds by level and XP.',
                    'regions': 'View the world atlas, region unlocks and your exploration progress.',
                    'region': 'View your current region or details about an unlocked region.',
                    'travel': 'Travel to a known location in your current region.',
                    'explore': 'Explore your current location for Pokémon, eggs and useful items. Find interactive Pokémon riddles and treasure-search mini-games; exploration also incubates eggs and advances regional questlines.',
                    'eggs': 'View your unhatched eggs, their region and incubation progress.',
                }
                desc = known_descriptions.get(command.qualified_name.lower(), known_descriptions.get(root_name, f'{root_name.replace("_", " ").capitalize()} command. See its usage above for the required arguments.'))
            alias_list = [f'!{a}' for a in getattr(command, 'aliases', []) if a]
            alias_text = f" (aliases: {', '.join(alias_list)})" if alias_list else ''
            access = ' **[BOT DEVELOPERS ONLY]**' if is_dev else ''
            command_rows.append((cat, f'`{usage}`{alias_text}{access} — {desc[:130]}'))

        embed = discord.Embed(color=discord.Color.blurple())
        if not requested:
            embed.title = '📘 PokéVanta Help'
            embed.description = ('Choose a category below. Run the matching command to see every command in that category, all in one embed.\n'
                                 'Example: `!help box` · `!help coins`\nMarket shortcut: `!m view recent`, `!m offer <Pokémon ID> <price>`, `!m buy <listing ID>`, `!m claim <listing ID>`.\n\n'
                                 '**Developer-only commands are marked clearly and can only be used by configured PokéVanta bot developers.**')
            all_categories = sorted({cat for cat, _ in command_rows}, key=lambda x: x.lower())
            for cat in all_categories:
                shortcut = cat.lower().replace('&', '').replace('é', 'e').replace(' ', '-')
                # Friendly, short category commands are accepted by the alias map above.
                example = {
                    'Box & Pokédex': '`!help box`', 'Adventure': '`!help adventure`',
                    'Teams & Battles': '`!help battle`', 'Raids & Candies': '`!help raid`',
                    'Trading': '`!help trade`', 'Coins & Shop': '`!help shop`',
                    'Inventory & Items': '`!help items`', 'Exploration & Quests': '`!help exploration`', 'Fishing & Events': '`!help event`', 'Utilities': '`!help utilities`',
                    'Tags & Custom Commands': '`!help tags`', 'Moderation': '`!help moderation`',
                    'Server Setup': '`!help setup`', 'Developer Controls': '`!help developer`',
                    'Developer Setup': '`!help developer setup`', 'Giveaways': '`!help giveaways`'
                }.get(cat, f'`!help {shortcut}`')
                embed.add_field(name=cat, value=example, inline=True)
        else:
            embed.title = f'📘 PokéVanta Help — {requested_category}'
            rows = [line for cat, line in command_rows if cat == requested_category]
            if not rows:
                rows = ['No visible commands are registered in this category.']
            # Keep all category commands in one embed, using multiple fields if needed.
            chunks, current, current_len = [], [], 0
            for line in rows:
                if current and (current_len + len(line) + 1 > 1000):
                    chunks.append(current); current = []; current_len = 0
                current.append(line); current_len += len(line) + 1
            if current:
                chunks.append(current)
            for index, chunk in enumerate(chunks[:25], 1):
                embed.add_field(name=f'Commands' + (f' ({index})' if len(chunks) > 1 else ''), value='\n'.join(chunk), inline=False)
            embed.description = 'Commands marked **[BOT DEVELOPERS ONLY]** are restricted to configured PokéVanta bot developers. Server setup and moderation commands use the relevant Discord permissions.'
        embed.set_footer(text='Prefix: ! • Use !help <category> for category commands')
        await ctx.send(embed=embed)

    @commands.command(name='pokedex',aliases=['pd'],description='View normal or shiny Pokémon species information.')
    async def pokedex(self,ctx,*,name:str):
        try:
            shiny=name.lower().replace(' ', '').startswith('shiny')
            lookup=name[5:] if shiny else name
            lookup=lookup.strip().replace(' ','-')
            d=await pokemon_data(lookup); s=stats(d)
            species=await api_get(f'/pokemon-species/{d["id"]}')
            gen=species.get('generation',{}).get('name','unknown-generation').replace('generation-', '').upper()
            gen_label={'I':'Generation I','II':'Generation II','III':'Generation III','IV':'Generation IV','V':'Generation V','VI':'Generation VI','VII':'Generation VII','VIII':'Generation VIII','IX':'Generation IX'}.get(gen, f'Generation {gen}')
            label=('✨ Shiny ' if shiny else '')+display_name(d)
            abilities=', '.join(a['ability']['name'].replace('-', ' ').title() + (' (Hidden)' if a.get('is_hidden') else '') for a in d.get('abilities',[])) or 'Unknown'
            e=discord.Embed(title=f'#{d["id"]} — {label}',description=f'**Type:** {type_text(d)}\n**BST:** {sum(s.values())}\n**Generation:** {gen_label}\n**Abilities:** {abilities}')
            for k,l in [('hp','❤️ HP'),('attack','⚔️ Attack'),('defense','🛡️ Defense'),('special-attack','✨ Sp. Atk'),('special-defense','🔰 Sp. Def'),('speed','💨 Speed')]:e.add_field(name=l,value=str(s[k]))
            # This command displays Normal or Shiny species artwork only.
            # The Radiant archive must never override the requested shiny sprite.
            art=sprite(d,shiny=shiny)
            if art:e.set_image(url=art)
            await ctx.send(embed=e)
        except Exception: await ctx.send('❌ Pokémon not found. Try `!pokedex eternatus` or `!pokedex shinyeternatus`.')
    @commands.command(name='dex',description='View normal/shiny Pokédex by generation or category.')
    async def dex(self,ctx,*,query:str=''):
        query=query.lower().strip().replace('_',' ').replace('-',' ')
        # Bare !dex and !dex shiny are command menus, not full dex listings.
        if not query:
            e=discord.Embed(title='📘 Normal Pokédex Commands', color=discord.Color.blue(), description=(
                '`!dex kanto` / `!dex gen 1` — Kanto\n'
                '`!dex johto` / `!dex gen 2` — Johto\n'
                '`!dex hoenn` / `!dex gen 3` — Hoenn\n'
                '`!dex sinnoh` / `!dex gen 4` — Sinnoh\n'
                '`!dex unova` / `!dex gen 5` — Unova\n'
                '`!dex kalos` / `!dex gen 6` — Kalos\n'
                '`!dex alola` / `!dex gen 7` — Alola\n'
                '`!dex galar` / `!dex gen 8` — Galar\n'
                '`!dex paldea` / `!dex gen 9` — Paldea\n'
                '`!dex legendary` — Legendary Pokémon\n'
                '`!dex mythical` — Mythical Pokémon\n'
                '`!dex ultrabeast` — Ultra Beasts\n'
                '`!dex radiant` — Full Radiant Pokédex (IDs R0001–R1025)\n\n'
                '`!dex <pokemon name>` — Pokémon stats and info\n'
                'Each Pokédex page shows 25 entries. ✅ = registered; ⬜ = not registered.\n'
                'Use `!dex shiny` to see shiny Pokédex commands.'
            ))
            return await ctx.send(embed=e)
        if query.strip().lower() in ('shiny', 'shinies'):
            e=discord.Embed(title='✨ Shiny Pokédex Commands', color=discord.Color.gold(), description=(
                '`!dex shiny kanto` / `!dex shiny gen 1` — Kanto shinies\n'
                '`!dex shiny johto` / `!dex shiny gen 2` — Johto shinies\n'
                '`!dex shiny hoenn` / `!dex shiny gen 3` — Hoenn shinies\n'
                '`!dex shiny sinnoh` / `!dex shiny gen 4` — Sinnoh shinies\n'
                '`!dex shiny unova` / `!dex shiny gen 5` — Unova shinies\n'
                '`!dex shiny kalos` / `!dex shiny gen 6` — Kalos shinies\n'
                '`!dex shiny alola` / `!dex shiny gen 7` — Alola shinies\n'
                '`!dex shiny galar` / `!dex shiny gen 8` — Galar shinies\n'
                '`!dex shiny paldea` / `!dex shiny gen 9` — Paldea shinies\n'
                '`!dex shiny legendary` — Shiny Legendary Pokémon\n'
                '`!dex shiny mythical` — Shiny Mythical Pokémon\n'
                '`!dex shiny ultrabeast` — Shiny Ultra Beasts\n\n'
                '`!dex shiny <pokemon name>` — Shiny Pokémon stats and info\n'
                'Each Pokédex page shows 25 entries. ✅ = registered; ⬜ = not registered.'
            ))
            return await ctx.send(embed=e)
        tokens=query.split()
        shiny=False
        if tokens and tokens[0] in ('shiny','shinies'):
            shiny=True; tokens=tokens[1:]
        elif tokens and tokens[-1] in ('shiny','shinies'):
            shiny=True; tokens=tokens[:-1]
        key=' '.join(tokens).strip()

        # Direct Radiant species lookup: !dex radiant pikachu, !dex R0025, !dex R25.
        radiant_lookup = False
        radiant_species_key = ''
        radiant_id_match = re.fullmatch(r'r0*(\d{1,4})', key, re.I)
        if radiant_id_match:
            radiant_lookup = True
            radiant_species_key = str(int(radiant_id_match.group(1)))
        elif key.startswith('radiant '):
            radiant_lookup = True
            radiant_species_key = key[len('radiant '):].strip()
        if radiant_lookup:
            try:
                d = await pokemon_data(radiant_species_key)
                base_stats = stats(d)
                radiant_stats = radiant_adjusted_stats(d)
                species_data = await api_get(f'/pokemon-species/{d["id"]}')
                gen = species_data.get('generation', {}).get('name', 'unknown-generation').replace('generation-', '').upper()
                gen_label = {'I':'Generation I','II':'Generation II','III':'Generation III','IV':'Generation IV','V':'Generation V','VI':'Generation VI','VII':'Generation VII','VIII':'Generation VIII','IX':'Generation IX'}.get(gen, f'Generation {gen}')
                multiplier = radiant_stat_multiplier(d)
                abilities = ', '.join(a['ability']['name'].replace('-', ' ').title() + (' (Hidden)' if a.get('is_hidden') else '') for a in d.get('abilities', [])) or 'Unknown'
                base_total = sum(base_stats.values())
                radiant_total = sum(radiant_stats.values())
                e = discord.Embed(
                    title=f'{RADIANT_EMOJI} R{int(d["id"]):04d} — Radiant {display_name(d)}',
                    description=(f'**Type:** {type_text(d)}\n**Generation:** {gen_label}\n**Abilities:** {abilities}\n'
                                 f'**Average stat modifier:** ×{multiplier:.2f}  •  **BST:** {base_total} → **{radiant_total}**\n'
                                 '**Radiant stats are individually balanced:** some stats/species are boosted and others are nerfed.')
                )
                for stat_key, stat_label in [('hp','❤️ HP'),('attack','⚔️ Attack'),('defense','🛡️ Defense'),('special-attack','✨ Sp. Atk'),('special-defense','🔰 Sp. Def'),('speed','💨 Speed')]:
                    e.add_field(name=stat_label, value=f'**{radiant_stats[stat_key]}**  _(Normal: {base_stats[stat_key]})_', inline=True)
                e.set_footer(text='Radiant Dex ID is separate: R + National Dex number')
                radiant_art = None
                try:
                    radiant_art = await radiant_sprite_file(d, require_archive=True)
                except FileNotFoundError as art_exc:
                    print(f'RADIANTDEX individual artwork missing: {art_exc!r}')
                if radiant_art:
                    e.set_image(url=f'attachment://{radiant_art.filename}')
                    return await ctx.send(embed=e, file=radiant_art)
                # Keep the Radiant stat entry usable even if the local artwork ZIP
                # is missing; never silently pretend normal art is Radiant art.
                e.description += '\n\n⚠️ Radiant artwork file is missing from the installed artwork archive.'
                normal_art = sprite(d)
                if normal_art:
                    e.set_image(url=normal_art)
                return await ctx.send(embed=e)
            except Exception as exc:
                print(f'RADIANTDEX individual lookup failed: {type(exc).__name__}: {exc}')
                return await ctx.send('❌ Radiant Pokémon not found. Try `!dex radiant pikachu`, `!dex R0025`, or `!dex R25`.')

        if key in ('radiant','radiants'):
            # Every National Dex species has a permanent Radiant entry; only owned Radiants are checked.
            if not POKEMON_LIST:
                await load_pokemon_list()
            radiant_species=[]
            for item in POKEMON_LIST:
                match=re.search(r'/pokemon-species/(\d+)/?$',item.get('url',''))
                if match:
                    species_id=int(match.group(1))
                    if 1 <= species_id <= 1025:
                        radiant_species.append((species_id,item['name']))
            radiant_species=sorted({dex_id:name for dex_id,name in radiant_species}.items())
            if not radiant_species:
                return await ctx.send('⚠️ I could not load the Radiant Pokédex species list. Please try again shortly.')
            with db() as c:
                radiant_rows=c.execute('SELECT dex_id,name FROM radiant_pokedex_entries WHERE user_id=?',(ctx.author.id,)).fetchall()
            registered={int(row[0]):str(row[1]) for row in radiant_rows}
            entries=[(dex_id,name,dex_id in registered) for dex_id,name in radiant_species]
            registered_count=sum(1 for _,_,caught in entries if caught)
            view=DexView(ctx.author.id,entries,False,'Radiant Pokédex',registered_count,len(entries),id_prefix='R')
            dex_embed,dex_artwork=await view.render_page()
            msg=await ctx.send(embed=dex_embed,view=view,file=dex_artwork) if dex_artwork else await ctx.send(embed=dex_embed,view=view)
            view.message=msg
            return
        gen_ranges={1:(1,151,'Kanto (Gen 1)'),2:(152,251,'Johto (Gen 2)'),3:(252,386,'Hoenn (Gen 3)'),4:(387,493,'Sinnoh (Gen 4)'),5:(494,649,'Unova (Gen 5)'),6:(650,721,'Kalos (Gen 6)'),7:(722,809,'Alola (Gen 7)'),8:(810,905,'Galar (Gen 8)'),9:(906,1025,'Paldea (Gen 9)')}
        region_aliases={'kanto':1,'johto':2,'hoenn':3,'sinnoh':4,'unova':5,'kalos':6,'alola':7,'galar':8,'paldea':9}
        if key in region_aliases: key=f'gen {region_aliases[key]}'
        if key.startswith('generation '): key='gen '+key.split()[-1]
        category_ids={
            'ultrabeast':{793,794,795,796,797,798,799,803,804,805,806},
            'mythical':set()
        }
        # Explicit National Dex lists for special species categories.
        category_ids['mythical']={151,251,385,386,489,490,491,492,493,494,647,648,649,719,720,721,801,802,807,808,809,1025}
        category_ids['legendary']={144,145,146,150,243,244,245,249,250,377,378,379,380,381,382,383,384,480,481,482,483,484,485,486,487,488}
        category_ids['legendary'].update({638,639,640,641,642,643,644,645,646,716,717,718,772,773,785,786,787,788,789,790,791,792,800,888,889,890,891,892,894,895,896,897,898,905,1001,1002,1003,1004,1007,1008,1012,1013,1024})
        valid_dex_query = key in ('', 'all', 'national', 'legendary', 'mythical', 'ultrabeast') or (key.startswith('gen ') and key[4:].isdigit())
        if not valid_dex_query:
            # Backward-compatible species lookup: !dex pikachu / !dex shiny pikachu.
            try:
                lookup=key.strip().replace(' ','-')
                d=await pokemon_data(lookup); s=stats(d)
                species_data=await api_get(f'/pokemon-species/{d["id"]}')
                gen=species_data.get('generation',{}).get('name','unknown-generation').replace('generation-', '').upper()
                gen_label={'I':'Generation I','II':'Generation II','III':'Generation III','IV':'Generation IV','V':'Generation V','VI':'Generation VI','VII':'Generation VII','VIII':'Generation VIII','IX':'Generation IX'}.get(gen, f'Generation {gen}')
                label=('✨ Shiny ' if shiny else '')+display_name(d)
                abilities=', '.join(a['ability']['name'].replace('-', ' ').title() + (' (Hidden)' if a.get('is_hidden') else '') for a in d.get('abilities',[])) or 'Unknown'
                e=discord.Embed(title=f'#{d["id"]} — {label}',description=f'**Type:** {type_text(d)}\n**BST:** {sum(s.values())}\n**Generation:** {gen_label}\n**Abilities:** {abilities}')
                for stat_key,stat_label in [('hp','❤️ HP'),('attack','⚔️ Attack'),('defense','🛡️ Defense'),('special-attack','✨ Sp. Atk'),('special-defense','🔰 Sp. Def'),('speed','💨 Speed')]: e.add_field(name=stat_label,value=str(s[stat_key]))
                # Direct species lookup respects the requested variant.
                # Do not call the Radiant artwork loader for Normal/Shiny entries.
                art=sprite(d,shiny=shiny)
                if art: e.set_image(url=art)
                return await ctx.send(embed=e)
            except Exception:
                return await ctx.send('❌ Pokémon not found. Try `!dex pikachu`, `!dex shiny pikachu`, or `!pokedex pikachu`.')
        if key.startswith('gen ') and (not key[4:].isdigit() or int(key[4:]) not in gen_ranges):
            return await ctx.send('❌ Generation must be from 1 to 9.')
        try:
            if not POKEMON_LIST: await load_pokemon_list()
            species=[]
            for item in POKEMON_LIST:
                match=re.search(r'/pokemon-species/(\d+)/?$',item.get('url',''))
                if match:
                    dex_id=int(match.group(1))
                    if 1 <= dex_id <= 1025: species.append((dex_id,item['name']))
            species=sorted({i:n for i,n in species}.items())
            if not species: return await ctx.send('⚠️ I could not load the National Pokédex list. Please try again shortly.')
            title='National Pokédex'
            if key.startswith('gen '):
                lo,hi,title=gen_ranges[int(key[4:])]; species=[x for x in species if lo<=x[0]<=hi]
            elif key in ('legendary','mythical','ultrabeast'):
                ids=category_ids[key]; species=[x for x in species if x[0] in ids]; title={'ultrabeast':'Ultra Beasts','mythical':'Mythical Pokémon','legendary':'Legendary Pokémon'}[key]
            with db() as c:
                # Migrate old catches into the separate normal/shiny registries, without duplicates.
                c.execute('INSERT OR IGNORE INTO pokedex_entries(user_id,dex_id,name,shiny) SELECT user_id,dex_id,name,shiny FROM pokemon WHERE user_id=? AND dex_id BETWEEN 1 AND 1025',(ctx.author.id,))
                rows=c.execute('SELECT dex_id FROM pokedex_entries WHERE user_id=? AND shiny=?',(ctx.author.id,int(shiny))).fetchall()
            registered={int(r[0]) for r in rows}
            entries=[(i,n,i in registered) for i,n in species]
            count=sum(1 for _,_,caught in entries if caught)
            view=DexView(ctx.author.id,entries,shiny,title,count,len(entries))
            msg=await ctx.send(embed=view.make_embed(),view=view); view.message=msg
        except Exception as exc:
            print(f'Pokédex lookup failed for user {ctx.author.id}: {type(exc).__name__}: {exc}')
            await ctx.send('⚠️ Could not load your Pokédex right now. Please try again.')

    @commands.command(name='box',aliases=['pokemon','pc','storage'],description='View or sort your Pokémon collection.')
    async def box(self,ctx,category:str='all',*,pokemon_name:str=None):
        category=category.lower().replace('-', '').replace('_','')
        if category == 'name' and not pokemon_name:
            return await ctx.send('Usage: `!box name <pokemon>` — for example, `!box name Pikachu`.')
        aliases={'hl':'highlevel','highlevels':'highlevel','highlevelpokemon':'highlevel','maxhp':'hp','highesthp':'hp','condition':'status','statuscondition':'status','legendaries':'legendary','shinies':'shiny','ultrabeasts':'ultrabeast','injured':'damaged','notfullhp':'damaged','belowmaxhp':'damaged','helditems':'items','item':'items','radiants':'radiant'}
        category=aliases.get(category,category)
        allowed={'all','hp','status','legendary','shiny','radiant','mythical','ultrabeast','damaged','items','highlevel','name'}
        if category not in allowed:
            return await ctx.send('❌ Unknown box category. Try: `!box all`, `!box hp`, `!box status`, `!box legendary`, `!box shiny`, `!box mythical`, `!box ultrabeast`, `!box radiant`, or `!box damaged`, or `!box items`, `!box highlevel` / `!box hl` (level above 50), or `!box name <pokemon>`.')
        with db() as c:
            rows=c.execute('SELECT box_id,dex_id,name,level,shiny,held_item,hp,max_hp,status_condition,radiant FROM pokemon WHERE user_id=? AND COALESCE(unclaimed,0)=0 ORDER BY box_id',(ctx.author.id,)).fetchall()
            owned_count, storage_capacity = pokemon_storage_status(c, ctx.author.id)
        if not rows:return await ctx.send(f'📦 Your box is empty. Storage: **{owned_count}/{storage_capacity}**. Use `!hunt` to find Pokémon!')
        if category == 'name':
            wanted=pokemon_name.strip().lower().replace('-', ' ')
            rows=[r for r in rows if r[2].strip().lower().replace('-', ' ') == wanted]
            if not rows:
                return await ctx.send(f'❌ No Pokémon named **{pokemon_name.strip()}** found in your box. Check the spelling or run `!box` to browse your collection.')
        ultra_ids=set(range(793,807))
        if category=='items': rows=[r for r in rows if r[5]]
        elif category=='highlevel': rows=sorted([r for r in rows if (r[3] or 0)>50],key=lambda r:(r[3],r[2].lower()),reverse=True)
        elif category=='hp': rows=sorted(rows,key=lambda r:(r[7] or 0,r[6] or 0),reverse=True)
        elif category=='status': rows=[r for r in rows if r[8]]
        elif category=='shiny': rows=[r for r in rows if r[4]]
        elif category=='radiant': rows=[r for r in rows if r[9]]
        elif category=='damaged': rows=[r for r in rows if (r[6] or 0)<(r[7] or 0)]
        elif category=='ultrabeast': rows=[r for r in rows if r[1] in ultra_ids]
        elif category in ('legendary','mythical'):
            filtered=[]
            for r in rows:
                try:
                    species=await api_get(f'/pokemon-species/{r[1]}')
                    if species.get('is_legendary' if category=='legendary' else 'is_mythical'): filtered.append(r)
                except Exception: continue
            rows=filtered
        if category=='items' and not rows:
            return await ctx.send('🎒 None of your Pokémon are holding items yet. Use `!giveitem <item> <pokemon_id>` to equip one.')
        entries=[(r[0],r[2],r[3],r[4],r[5],r[6],r[7],r[8],r[1],r[9]) for r in rows]
        await ensure_box_pokemon_emojis(ctx.guild, entries[:BoxView.ITEMS_PER_PAGE])
        view=BoxView(ctx.author.id,entries,category,ctx.guild)
        box_embed, box_artwork = await view.render_page()
        box_embed.set_footer(text=(box_embed.footer.text + f' • Storage: {owned_count}/{storage_capacity} (max 200)') if box_embed.footer.text else f'Storage: {owned_count}/{storage_capacity} (max 200)')
        view.message=await ctx.send(embed=box_embed,view=view,file=box_artwork) if box_artwork else await ctx.send(embed=box_embed,view=view)

    @commands.command(name='unclaimed', aliases=['uc'], description='View and claim your Shiny/Radiant Pokémon.')
    async def unclaimed(self, ctx, action: str = None, pokemon_id: int = None):
        uid = ctx.author.id
        if action and action.lower() == 'claim':
            if pokemon_id is None:
                return await ctx.send('Usage: `!unclaimed claim <unclaimed_id>`')
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                row = c.execute('SELECT instance_id,name,level,shiny,radiant FROM pokemon WHERE user_id=? AND instance_id=? AND unclaimed=1', (uid,pokemon_id)).fetchone()
                if not row:
                    c.rollback()
                    return await ctx.send('❌ That Unclaimed ID does not exist in your collection.')
                owned, capacity = pokemon_storage_status(c, uid)
                if owned >= capacity:
                    c.rollback()
                    return await ctx.send(pokemon_storage_full_message(owned, capacity) + '\nYour Pokémon is still safe in `!unclaimed`.')
                c.execute('UPDATE pokemon SET unclaimed=0 WHERE instance_id=? AND user_id=? AND unclaimed=1', (pokemon_id,uid))
                box_id = assign_box_id(c, uid, pokemon_id)
                if not c.execute('SELECT 1 FROM team WHERE user_id=?', (uid,)).fetchone():
                    c.execute('INSERT OR REPLACE INTO team(user_id,slot,instance_id) VALUES(?,?,?)', (uid,1,pokemon_id))
                c.commit()
            variant = 'Radiant' if row[4] else 'Shiny'
            return await ctx.send(f'✅ **{variant} {row[1].title()}** Lv. {row[2]} moved into your Pokémon Box!\nBox ID: `{box_id}` · Storage: **{owned+1}/{capacity}**')
        with db() as c:
            rows = c.execute('SELECT instance_id,dex_id,name,level,shiny,radiant FROM pokemon WHERE user_id=? AND unclaimed=1 ORDER BY instance_id', (uid,)).fetchall()
            owned, capacity = pokemon_storage_status(c, uid)
        if not rows:
            return await ctx.send('✨ Your Unclaimed Storage is empty. New Shiny and Radiant Pokémon will appear here automatically.')
        lines=[]
        for iid,dex,name,level,shiny,radiant in rows:
            variant = '🌌 **RADIANT**' if radiant else '✨ **SHINY**'
            lines.append(f'`{iid}` · {variant} **{name.title()}** Lv. {level} · Dex #{dex}')
        embed=discord.Embed(title=f'✨ Unclaimed Pokémon ({len(rows)}/10)', description='\n'.join(lines), color=discord.Color.from_rgb(125,85,220))
        embed.add_field(name='Claim a Pokémon', value='`!unclaimed claim <ID>` — move it into your regular Box.\nRegular Box storage: **{}/{}**'.format(owned,capacity), inline=False)
        embed.set_footer(text='Only Shiny and Radiant Pokémon are kept here. Extra rare rewards vanish when all 10 slots are occupied.')
        await ctx.send(embed=embed)

    @commands.command(name='info',aliases=['pinfo','stats'],description="Show a Pokémon's current HP, stats and status conditions.")
    async def info(self,ctx,pokemon_id:Optional[int]=None):
        with db() as c:
            if pokemon_id is None:
                row=c.execute('SELECT p.instance_id,p.dex_id,p.name,p.level,p.shiny,p.hp,p.max_hp,p.held_item,p.status_condition,p.iv_hp,p.iv_attack,p.iv_defense,p.iv_sp_attack,p.iv_sp_defense,p.iv_speed,p.radiant FROM pokemon p JOIN team t ON t.instance_id=p.instance_id WHERE p.user_id=? ORDER BY CASE WHEN t.slot=1 THEN 0 ELSE 1 END,t.slot LIMIT 1',(ctx.author.id,)).fetchone()
            else:
                internal_id=resolve_box_id(c,ctx.author.id,pokemon_id)
                row=c.execute('SELECT instance_id,dex_id,name,level,shiny,hp,max_hp,held_item,status_condition,iv_hp,iv_attack,iv_defense,iv_sp_attack,iv_sp_defense,iv_speed,radiant FROM pokemon WHERE instance_id=? AND user_id=?',(internal_id,ctx.author.id)).fetchone() if internal_id else None
        if not row:
            return await ctx.send('❌ No Pokémon selected/found. Use `!select <ID>` first, or `!info <ID>`.')
        iid,dex_id,name,level,shiny,hp,maxhp,held,status,*tail=row
        iv_values=tail[:6]
        radiant=bool(tail[6]) if len(tail)>6 else False
        with db() as c: display_iid=get_box_id(c,ctx.author.id,iid) or iid
        try:
            d=await pokemon_data(str(dex_id)); iv_map=dict(zip(('hp','attack','defense','special-attack','special-defense','speed'),iv_values)); base=iv_adjusted_stats(d,iv_map,level); types=type_text(d); abilities=', '.join(a['ability']['name'].replace('-',' ').title() for a in d.get('abilities',[])) or 'Unknown'
        except Exception:
            base={}; types='Unknown'; abilities='Unknown'; d=None
        hp=max(0,min(hp,maxhp)); maxhp=max(1,maxhp); ratio=hp/maxhp
        filled=max(0,min(10,round(ratio*10))); bar='▰'*filled+'▱'*(10-filled)
        variant=(RADIANT_EMOJI + ' Radiant ') if radiant else ('✨ Shiny ' if shiny else '')
        with db() as c: radiant_id=get_radiant_dex_id(c,ctx.author.id,dex_id) if radiant else None
        radiant_line=f'\n**Radiant Dex ID:** `R{radiant_id:04d}`' if radiant_id else ''
        e=discord.Embed(title=f'{variant}{name.replace("-"," ").title()} · Lv. {level}',description=f'**Pokémon ID:** `{display_iid}`{radiant_line}\n**Production ID (internal):** `{iid}`\n**Type:** {types}\n**HP** `{hp}/{maxhp}`\n`{bar}` **{round(ratio*100)}%**',color=discord.Color.from_rgb(80,235,220) if radiant else (discord.Color.gold() if shiny else (discord.Color.green() if ratio>.5 else discord.Color.orange() if hp>0 else discord.Color.dark_red())))
        e.add_field(name='Battle Stats',value='\n'.join(f'**{label}:** {base.get(key,"?")}' for key,label in [('hp','HP Base'),('attack','Attack'),('defense','Defense'),('special-attack','Sp. Attack'),('special-defense','Sp. Defense'),('speed','Speed')]),inline=True)
        iv_total=sum(max(0,min(31,int(v or 0))) for v in iv_values)
        iv_percent=iv_total/186*100
        e.add_field(name='IV Potential',value=f'**{iv_percent:.1f}%** · `{iv_total}/186` total IVs',inline=False)
        held_label=(ITEM_BY_KEY[held][2] if held in ITEM_BY_KEY else held.replace('-', ' ').title()) if held else 'None'
        e.add_field(name='Condition',value=f'**Status:** {(status or "healthy").replace("-"," ").title()}\n**Held item:** {item_emoji(held) + " " if held else ""}{held_label}\n**Ability:** {abilities}',inline=True)
        # Set art before move lookup, so move/API/DB errors cannot remove the Pokémon picture.
        radiant_file = None
        if d:
            try:
                radiant_file = await radiant_sprite_file(d, require_archive=radiant)
            except Exception as exc:
                print(f'RADIANTDEX info artwork failed for {d.get("name", "unknown")}: {exc!r}')
            if radiant_file:
                e.set_image(url=f'attachment://{radiant_file.filename}')
            elif not radiant:
                art = sprite(d, shiny=bool(shiny))
                if art: e.set_image(url=art)
        footer=f'Pokémon species / National Dex ID: {dex_id} • Live collection data • !info defaults to your selected Pokémon'
        if radiant and not radiant_file: footer += ' • Radiant artwork conversion failed; see bot logs'
        e.set_footer(text=footer)
        if radiant_file: await ctx.send(embed=e, file=radiant_file)
        else: await ctx.send(embed=e)

    @commands.command(name='moves', aliases=['pmoves'], description="Show a Pokémon's saved Fast and Charged Moves.")
    async def moves(self, ctx, pokemon_id: Optional[int] = None):
        with db() as c:
            if pokemon_id is None:
                row = c.execute('SELECT *,radiant FROM pokemon WHERE user_id=? AND instance_id IN (SELECT instance_id FROM team WHERE user_id=? ORDER BY slot LIMIT 1)', (ctx.author.id, ctx.author.id)).fetchone()
            else:
                internal_id=resolve_box_id(c,ctx.author.id,pokemon_id)
                row = c.execute('SELECT *,radiant FROM pokemon WHERE instance_id=? AND user_id=?', (internal_id, ctx.author.id)).fetchone() if internal_id else None
        if not row:
            return await ctx.send('❌ Pokémon not found. Use `!moves <pokemon_id>` or add a Pokémon to your team first.')
        try:
            fast_display, charged_display = await saved_move_details(row, ctx.guild)
            # Read names from the saved row, then show useful battle stats for each move.
            with db() as c:
                saved = c.execute('SELECT fast_move, charged_move FROM pokemon WHERE instance_id=?', (row[0],)).fetchone()
            fast = await move_data(saved[0])
            charged = await move_data(saved[1])
        except Exception:
            return await ctx.send('❌ Could not load this Pokémon’s saved moves. Try again in a moment.')
        shiny = (RADIANT_EMOJI + ' Radiant ') if bool(row[-1]) else ('✨ Shiny ' if row[6] else '')
        with db() as c: display_iid=get_box_id(c,ctx.author.id,row[0]) or row[0]
        name = str(row[3]).replace('-', ' ').title()
        description = (
            f"**Pokémon ID:** `{display_iid}`  •  **Level:** {row[4]}\n\n"
            f"⚡ **FAST MOVE**\n{fast_display}\n"
            f"{fast.get('power') if fast.get('power') is not None else '—'} base power  •  {fast.get('accuracy') or '—'}% accuracy\n\n"
            f"🔋 **CHARGED MOVE**\n{charged_display}\n"
            f"{charged.get('power') if charged.get('power') is not None else '—'} base power  •  {charged.get('accuracy') or '—'}% accuracy"
        )
        embed = discord.Embed(title=f'{shiny}{name} · Move Set', description=description, color=discord.Color.blurple())
        embed.add_field(name='Battle flow', value='Use **Fast Move twice** to charge your attack. Then the Fast Move locks and the **Charged Move** becomes available. Using the Charged Move resets the cycle.', inline=False)
        embed.add_field(name='Changing moves', value='Your moves are saved permanently for this Pokémon. They only change when you use a matching TM: `!usetm fast-tm <pokemon_id>` or `!usetm charged-tm <pokemon_id>`. Elite Charged TM lets you choose the new Charged Move.', inline=False)
        radiant_file = None
        try:
            d = await pokemon_data(str(row[2]))
            if bool(row[-1]):
                radiant_file = await radiant_sprite_file(d, require_archive=True)
                if radiant_file:
                    embed.set_thumbnail(url=f'attachment://{radiant_file.filename}')
            else:
                image_url = sprite(d, shiny=bool(row[6]))
                if image_url: embed.set_thumbnail(url=image_url)
            embed.add_field(name='Type', value=type_text(d), inline=True)
        except Exception as exc:
            print(f'Pokémon moves artwork failed: {exc!r}')
        embed.set_footer(text='Saved moves • !moves defaults to your team lead')
        if radiant_file: await ctx.send(embed=embed, file=radiant_file)
        else: await ctx.send(embed=embed)

    @commands.command(name='pokemonadd',aliases=['pokeadd'],description='Developer-only: add a normal, shiny, or radiant Pokémon to a trainer after confirmation.')
    async def pokemonadd(self,ctx,member:discord.Member,*,pokemon_name:str):
        if not self.is_dev(ctx):
            return await ctx.send('🔒 Developer access denied. Configure your Discord user ID in OWNER_IDS / DISCORD_OWNER_IDS, then restart the bot.')
        raw_name=pokemon_name.strip()
        radiant=bool(re.match(r'^radiant(?:\s+|[-_:]*)', raw_name, re.I))
        shiny=bool(re.match(r'^shiny(?:\s+|[-_:]*)', raw_name, re.I))
        if radiant:
            lookup=re.sub(r'^radiant(?:\s+|[-_:]*)', '', raw_name, flags=re.I)
        elif shiny:
            lookup=re.sub(r'^shiny(?:\s+|[-_:]*)', '', raw_name, flags=re.I)
        else:
            lookup=raw_name
        lookup=lookup.strip().lower().replace(' ','-')
        try:
            d=await pokemon_data(lookup)
        except Exception:
            return await ctx.send('❌ Pokémon not found. Examples: `!pokemonadd @user shiny eternatus` or `!pokemonadd @user radiant pikachu`')
        mh=max_hp(d,50); label=((RADIANT_EMOJI + ' Radiant ') if radiant else ('✨ Shiny ' if shiny else ''))+display_name(d)
        with db() as c:
            owned_count, storage_capacity = pokemon_storage_status(c, member.id)
        if owned_count >= storage_capacity:
            return await ctx.send(f'❌ {member.mention} cannot receive another Pokémon. ' + pokemon_storage_full_message(owned_count, storage_capacity))
        # Admin Pokémon-add confirmations stay available until confirmed or cancelled.
        view=TimedView(timeout=None, timeout_text='')
        yes=discord.ui.Button(label='Confirm add',style=discord.ButtonStyle.success)
        no=discord.ui.Button(label='Cancel',style=discord.ButtonStyle.danger)
        async def yes_cb(interaction):
            if interaction.user.id != ctx.author.id:
                return await interaction.response.send_message('Only the command user can confirm this.',ephemeral=True)
            await interaction.response.defer()
            for button in view.children:
                button.disabled = True
            try:
                with db() as c:
                    owned_count, storage_capacity = pokemon_storage_status(c, member.id)
                    if owned_count >= storage_capacity:
                        raise ValueError('POKEMON_STORAGE_FULL')
                    # Insert as normal first so the automatic rare-reward trigger
                    # does not divert developer-granted Shiny/Radiant Pokémon to
                    # Unclaimed. Then set the variant flags; the route trigger is
                    # INSERT-only, so the Pokémon remains claimed in the Box.
                    cur=c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp,radiant) VALUES(?,?,?,?,?,?,?,?)',(member.id,d['id'],d['name'],50,0,mh,mh,0))
                    iid=cur.lastrowid
                    c.execute('UPDATE pokemon SET shiny=?,radiant=? WHERE instance_id=? AND user_id=?',(int(shiny),int(radiant),iid,member.id))
                    stored_row=c.execute('SELECT unclaimed FROM pokemon WHERE instance_id=? AND user_id=?',(iid,member.id)).fetchone()
                    assign_box_id(c,member.id,iid) if stored_row else None
                    radiant_id=assign_radiant_dex_id(c,member.id,int(d['id']),d['name']) if radiant and stored_row else None
                    public_id=get_box_id(c,member.id,iid) if stored_row else None
                    if stored_row and not c.execute('SELECT 1 FROM team WHERE user_id=?',(member.id,)).fetchone():
                        c.execute('INSERT OR REPLACE INTO team(user_id,slot,instance_id) VALUES(?,?,?)',(member.id,1,iid))
                if not stored_row:
                    result=f'❌ {label} could not be added to the regular Box. Check the trainer storage capacity and try again.'
                else:
                    result=f'✅ Added **{label}** directly to {member.mention}\'s regular Box (ID `{public_id}`)' + (f' • Radiant Dex ID: `R{radiant_id:04d}`.' if radiant_id else '.')
            except Exception as exc:
                if 'POKEMON_STORAGE_FULL' in str(exc):
                    result=f'❌ {member.mention} Pokémon Storage became full before confirmation. Upgrade storage or make room first.'
                else:
                    result=f'❌ Add failed: `{type(exc).__name__}: {exc}`'
            await interaction.message.edit(content=result,embed=None,view=view)
        async def no_cb(interaction):
            if interaction.user.id != ctx.author.id:
                return await interaction.response.send_message('Only the command user can cancel this.',ephemeral=True)
            await interaction.response.defer()
            for button in view.children:
                button.disabled = True
            await interaction.message.edit(content='❎ Addition cancelled.',embed=None,view=view)
        yes.callback=yes_cb; no.callback=no_cb; view.add_item(yes); view.add_item(no)
        embed=discord.Embed(title='Confirm Pokémon addition',description=f'Add **{label}** Lv. 50 to {member.mention}?')
        
        try:
            if radiant:
                radiant_file = await radiant_sprite_file(d, require_archive=True)
            else:
                radiant_file = None
        except Exception as exc:
            print(f'RADIANTDEX Pokémon-add preview failed: {type(exc).__name__}: {exc}')
            if radiant:
                embed.add_field(name='Radiant artwork could not be loaded', value=f'`{type(exc).__name__}: {str(exc)[:700]}`', inline=False)
            radiant_file = None
        if radiant_file:
            embed.set_image(url=f'attachment://{radiant_file.filename}')
        elif not radiant:
            art=sprite(d,shiny=shiny)
            if art: embed.set_image(url=art)
        if radiant_file:
            view.message=await ctx.send(embed=embed,view=view,file=radiant_file)
        else:
            view.message=await ctx.send(embed=embed,view=view)

    @commands.command(name='radiantremove', aliases=['removeradiant'])
    async def radiantremove(self, ctx, member: discord.Member, pokemon_id: int):
        if not self.is_dev(ctx):
            return await ctx.send('🔒 Developer access denied. Configure your Discord user ID in OWNER_IDS / DISCORD_OWNER_IDS, then restart the bot.')
        with db() as c:
            internal_id = resolve_box_id(c, member.id, pokemon_id)
            row = c.execute('SELECT instance_id,name,level,radiant FROM pokemon WHERE instance_id=? AND user_id=?', (internal_id, member.id)).fetchone() if internal_id else None
        if not row:
            return await ctx.send('❌ That Pokémon ID is not in that trainer’s box.')
        if not row[3]:
            return await ctx.send('❌ That Pokémon is not Radiant. Use `!box radiant` to find Radiant Pokémon.')
        def action():
            with db() as c:
                c.execute('DELETE FROM team WHERE instance_id=?', (row[0],))
                c.execute('DELETE FROM pokemon WHERE instance_id=? AND user_id=?', (row[0], member.id))
                compact_box_ids(c, member.id)
            return f'Removed {RADIANT_EMOJI} **{row[1].title()}** Lv. {row[2]} (ID `{pokemon_id}`) from {member.mention}.'
        await self.dev_confirmation(ctx, 'Confirm Radiant Pokémon removal', f'Remove {RADIANT_EMOJI} **{row[1].title()}** (ID `{pokemon_id}`) from {member.mention}?', action)


    @commands.command(name='mufasa')
    async def mufasa(self,ctx,*,arguments:str=None):
        """Developer: spawn a server-wide shiny. Syntax: !mufasa <pokemon name> <IV percentage> <level>; no args = random shiny."""
        if not self.is_dev(ctx):
            return await ctx.send('🔒 `!mufasa` is restricted to configured developers.')
        if not POKEMON_LIST:
            return await ctx.send('Pokémon data is still loading. Try again shortly.')

        def percentage_to_ivs(percent):
            # Existing battle/storage uses six 0–31 stat IVs. Convert the requested
            # overall percentage into an exact total out of 186, then distribute it.
            total=max(0,min(186,round(float(percent)*186/100)))
            values=[0]*6
            for _ in range(total):
                choices=[i for i,v in enumerate(values) if v<31]
                values[random.choice(choices)]+=1
            return values

        if not arguments:
            d=await random_pokemon()
            ivs=[random.randint(0,31) for _ in range(6)]
            iv_percent=sum(ivs)/186*100
            level=random.randint(1,100)
        else:
            parts=arguments.rsplit(maxsplit=2)
            if len(parts)!=3:
                return await ctx.send('Usage: `!mufasa <pokemon name> <IV percentage> <level>`\nExample: `!mufasa pikachu 87% 50`')
            pokemon_name,raw_percent,raw_level=parts
            try:
                iv_percent=float(raw_percent.strip().removesuffix('%'))
                level=int(raw_level)
                if not 0<=iv_percent<=100 or not 1<=level<=100: raise ValueError
                ivs=percentage_to_ivs(iv_percent)
            except ValueError:
                return await ctx.send('❌ IV percentage must be from 0% to 100%, and level must be 1–100.')
            try: d=await pokemon_data(pokemon_name.strip().lower().replace(' ','-'))
            except Exception: return await ctx.send('❌ Pokémon not found. Example: `!mufasa pikachu 87% 50`.')

        with db() as c:
            existing=c.execute('SELECT name FROM global_encounter WHERE id=1').fetchone()
            if existing:
                return await ctx.send(f'⚠️ A server-wide encounter (**{existing[0].title()}**) is already active.')
            c.execute(
                'INSERT INTO global_encounter(id,dex_id,name,shiny,level,spawned_by,iv_hp,iv_attack,iv_defense,iv_sp_attack,iv_sp_defense,iv_speed) VALUES(1,?,?,1,?,?,?,?,?,?,?,?)',
                (d['id'],d['name'],level,ctx.author.id,*ivs)
            )
        options=[d['name']]
        pool=[p.get('name') for p in POKEMON_LIST if p.get('name') and p.get('name')!=d['name']]
        options += random.sample(pool,min(3,len(pool)))
        random.shuffle(options)
        view=HuntChoiceView(self,owner_id=0,dex_id=d['id'],answer=d['name'],options=options,global_spawn=True)
        e=discord.Embed(
            title='✨ SERVER-WIDE SHINY ENCOUNTER!',
            description=f'**{display_name(d)}** appeared at **Level {level}** with **{iv_percent:.1f}% IVs**!\nChoose the correct name. The first correct click wins; you have **30 seconds**.\n🎁 Reward: **5 Rare Candies + 1 Elite Charged TM**.',
            color=discord.Color.gold()
        )
        art=sprite(d,shiny=True)
        if art:e.set_image(url=art)
        view.message=await ctx.send(embed=e,view=view)
        ACTIVE_VIEWS[0]=view

    @commands.command(name='setteam',aliases=['teamset','slotteam'],description='Set a Pokémon into team slot 1-6.')
    async def setteam(self,ctx,pokemon_id:int,slot:int):
        if slot not in range(1,7):return await ctx.send('❌ Slot must be 1-6.')
        with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
        if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Use `!box` to check your personal IDs.')
        with db() as c:r=c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
        if not r:return await ctx.send('❌ That Pokémon ID is not yours.')
        with db() as c:c.execute('INSERT OR REPLACE INTO team VALUES(?,?,?)',(ctx.author.id,slot,pokemon_id))
        await ctx.send(f'✅ Team slot {slot} updated.')
    @commands.command(name='select',aliases=['s','sel'],description='Select one of your Pokémon as your active battle Pokémon.')
    async def select(self,ctx,pokemon_id:Optional[int]=None):
        if pokemon_id is None:return await ctx.send('Usage: `!select <id>` — use `!box` to see your Pokémon IDs.')
        with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
        if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not in your collection. Check `!box`.')
        with db() as c: row=c.execute('SELECT instance_id,name,level,hp,max_hp,shiny FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
        if not row:return await ctx.send('❌ That Pokémon ID is not in your collection. Check `!box`.')
        with db() as c:c.execute('INSERT OR REPLACE INTO team(user_id,slot,instance_id) VALUES(?,?,?)',(ctx.author.id,1,pokemon_id))
        shiny_marker = '✨ ' if bool(row[5]) else ''
        await ctx.send(f'✅ Selected {shiny_marker}**{row[1].replace(chr(45), chr(32)).title()}** Lv. {row[2]} (ID `{pokemon_id}`) as your active battle Pokémon.')

    @commands.command(name='team',aliases=['myteam','tm'],description='Show or edit your team.')
    async def team(self,ctx,action:Optional[str]=None,pokemon_id:Optional[int]=None,slot:Optional[int]=None):
        action=(action or 'show').lower()
        if action in ('add','remove') and pokemon_id is not None:
            with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
            if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Check `!box`.')
        if action=='add':
            if pokemon_id is None or slot is None:return await ctx.send('Usage: `!team add <pokemon_id> <slot>`')
            if slot not in range(1,7):return await ctx.send('❌ Slot must be 1-6.')
            with db() as c:
                owned=c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
                if not owned:return await ctx.send('❌ That Pokémon ID is not yours.')
                c.execute('DELETE FROM team WHERE user_id=? AND instance_id=?',(ctx.author.id,pokemon_id))
                c.execute('INSERT OR REPLACE INTO team(user_id,slot,instance_id) VALUES(?,?,?)',(ctx.author.id,slot,pokemon_id))
            return await ctx.send(f'✅ Added Pokémon ID `{pokemon_id}` to team slot **{slot}**.')
        if action=='remove':
            if pokemon_id is None:return await ctx.send('Usage: `!team remove <pokemon_id>`')
            with db() as c: cur=c.execute('DELETE FROM team WHERE user_id=? AND instance_id=?',(ctx.author.id,pokemon_id))
            return await ctx.send('✅ Pokémon removed from your team.' if cur.rowcount else '❌ That Pokémon is not in your team.')
        if action not in ('show','list','view'):return await ctx.send('Use `!team`, `!team add <pokemon_id> <slot>`, or `!team remove <pokemon_id>`.')
        with db() as c:r=c.execute('SELECT t.slot,p.box_id,p.name,p.level,p.shiny,p.hp,p.max_hp FROM team t JOIN pokemon p ON p.instance_id=t.instance_id WHERE t.user_id=? ORDER BY t.slot',(ctx.author.id,)).fetchall()
        embed=discord.Embed(title=f'🎒 {ctx.author.display_name}’s Team',description=('\n'.join(f'**Slot {x[0]}** · ID `{x[1]}` · {"✨ " if x[4] else ""}**{x[2].title()}** Lv.{x[3]}\n{hp_bar(x[5],x[6])}' for x in r) if r else 'Your team is empty. Use `!setteam <pokemon_id> <slot>` to add Pokémon.'),color=discord.Color.blurple())
        embed.set_footer(text=f'{len(r)}/6 slots filled • Pokémon level cap: 300')
        await ctx.send(embed=embed)

    @commands.command(name='usetm',aliases=['tmuse'])
    async def usetm(self,ctx,tm:str,pokemon_id:int,*,chosen_move:Optional[str]=None):
        public_box_id=pokemon_id
        pid=resolve_shop_product(tm)
        with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
        if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Check `!box`.')
        if pid not in (52,53,54):return await ctx.send('Usage: `!usetm fast-tm|charged-tm|elite-charged-tm <pokemon_id> [move name]`')
        item=SHOP_ITEMS[pid][0]
        with db() as c:
            row=c.execute('SELECT * FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
            inv=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,item)).fetchone()
            if not row:return await ctx.send('❌ That Pokémon ID is not yours.')
            if not inv or inv[0]<1:return await ctx.send(f'❌ You do not have a {SHOP_ITEMS[pid][1]}. Buy one with `!shop buy {item}`.')
        fast=pid==52; pool=await move_pool(row[2],fast=fast)
        if pid==54: pool=await move_pool(row[2],fast=False)
        if not pool:
            return await ctx.send('⚠️ No compatible moves were returned for this Pokémon. Your TM was not consumed; please try again later.')
        if chosen_move:
            target=chosen_move.lower().replace(' ','-')
            selected=next((m for m in pool if m['name'].lower()==target),None)
            if not selected:return await ctx.send('❌ That move is not available in this Pokémon’s move pool.')
        else:selected=random.choice(pool)
        column='fast_move' if fast else 'charged_move'
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            current=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,item)).fetchone()
            owned=c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
            if not owned:
                c.rollback()
                return await ctx.send('❌ That Pokémon is no longer in your box. Your TM was not consumed.')
            if not current or current[0]<1:
                c.rollback()
                return await ctx.send(f'❌ You no longer have a {SHOP_ITEMS[pid][1]}. Your TM was not consumed.')
            c.execute('UPDATE pokemon SET '+column+'=? WHERE instance_id=? AND user_id=?',(selected['name'],pokemon_id,ctx.author.id))
            c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=?',(ctx.author.id,item))
            c.execute('DELETE FROM inventory WHERE user_id=? AND item=? AND amount<=0',(ctx.author.id,item))
        return await ctx.send(f'✅ **{row[3].title()}** learned **{selected["name"].replace("-"," ").title()}** using {SHOP_ITEMS[pid][1]}.')
    @commands.command(name='battle',aliases=['fight','b'],description='Battle an NPC with move buttons; NPC battles have their own 60-second cooldown.')
    async def battle(self,ctx):
        if ACTIVE_VIEWS.get(ctx.author.id) is not None or ctx.author.id in self.active_npc_battle_starts:
            return await ctx.send('⚠️ You already have an active or starting battle. Finish it or use `!cancel` first.')
        with db() as c:
            pending=c.execute('SELECT 1 FROM encounters WHERE user_id=? UNION SELECT 1 FROM boss_encounters WHERE user_id=? UNION SELECT 1 FROM raid_encounters WHERE user_id=?',(ctx.author.id,ctx.author.id,ctx.author.id)).fetchone()
        if pending:
            return await ctx.send('⚠️ Resolve your active hunt, Legendary encounter or raid first. Use `!catch`, `!lbattle` or `!raid battle` as appropriate.')
        row=await owned_lead(ctx.author.id)
        if not row:return await ctx.send('❌ Catch a Pokémon and put it in your team with `!setteam ID 1`.')
        if row[8]<=0:return await ctx.send('❌ Your lead is fainted. Use `!useitem Potion <pokemon_id>` .')
        remaining = pv_battle_cooldown_remaining(ctx.author.id, 'npc')
        if remaining: return await ctx.send(f'⏳ NPC battle cooldown: wait **{remaining}s** before starting another NPC battle.')
        self.active_npc_battle_starts.add(ctx.author.id)
        try:
            status_message = await ctx.send('⚔️ Preparing your battle… loading Pokémon and moves.')
        except Exception:
            self.active_npc_battle_starts.discard(ctx.author.id)
            raise
        try:
            enemy=await random_pokemon()
            low=max(3,min(50,row[4]-2)); high=max(low,min(50,row[4]+3)); enemy['_level']=random.randint(low,high)
            v=NPCBattleView(ctx.author.id,row,enemy)
            await v.build()
            own_data=await pokemon_data(row[2])
            e=discord.Embed(title=f'⚔️ Pokémon Battle Arena — {row[3].title()} vs {display_name(enemy)}',description=f'''🔴 **Your Pokémon:** {row[3].title()} Lv. {row[4]}
HP {hp_bar(row[8],row[9])}

🔵 **Opponent:** {display_name(enemy)} Lv. {enemy['_level']}
HP {hp_bar(v.enemy_hp,max_hp(enemy,enemy['_level']))}
Type: **{type_text(enemy)}**

Click **Choose Move**. Your move options are private, just like trainer challenges.''')
            e.color=discord.Color.red()
            battle_art_files=[]
            try:
                own_art=await battle_sprite_file(own_data, shiny=bool(len(row)>6 and row[6]), radiant=bool(len(row)>12 and row[12]))
                e.set_thumbnail(url=f'attachment://{own_art.filename}')
                battle_art_files.append(own_art)
            except Exception as exc:
                print(f'RADIANTDEX NPC player artwork failed: {exc!r}')
            try:
                enemy_art=await battle_sprite_file(enemy, shiny=bool(enemy.get('_shiny') or enemy.get('shiny')), radiant=bool(enemy.get('_radiant') or enemy.get('radiant')))
                e.set_image(url=f'attachment://{enemy_art.filename}')
                battle_art_files.append(enemy_art)
            except Exception as exc:
                print(f'RADIANTDEX NPC opponent artwork failed: {exc!r}')
            v.message=status_message
            await status_message.edit(content=None, embed=e, view=v, attachments=battle_art_files)
            ACTIVE_VIEWS[ctx.author.id]=v
            pv_start_battle_cooldown(ctx.author.id, 'npc')
        except Exception as exc:
            ACTIVE_VIEWS.pop(ctx.author.id,None)
            print(f'[NPC BATTLE START] Could not start battle for user={ctx.author.id}: {exc!r}')
            try:
                await status_message.edit(content='⚠️ I could not prepare your battle. No cooldown was consumed; please try again shortly.',embed=None,view=None,attachments=[])
            except Exception:
                pass
        finally:
            self.active_npc_battle_starts.discard(ctx.author.id)
    @commands.command(name='challenge',aliases=['pvp','duel','chall'],description='Challenge another trainer to a PvP battle; PvP battles have their own 60-second cooldown.')
    async def challenge(self,ctx,opponent:discord.Member):
        if opponent.bot or opponent.id==ctx.author.id:return await ctx.send('❌ Choose another human trainer.')
        if opponent.id in self.challenges or ctx.author.id in self.challenges:return await ctx.send('❌ One of you is already in a challenge.')
        if ACTIVE_VIEWS.get(ctx.author.id) is not None or ACTIVE_VIEWS.get(opponent.id) is not None:
            return await ctx.send('⚠️ Both trainers must finish their current battle or encounter before starting PvP.')
        with db() as c:
            pending=c.execute('SELECT 1 FROM encounters WHERE user_id=? UNION SELECT 1 FROM boss_encounters WHERE user_id=? UNION SELECT 1 FROM raid_encounters WHERE user_id=?',(ctx.author.id,ctx.author.id,ctx.author.id)).fetchone()
            opponent_pending=c.execute('SELECT 1 FROM encounters WHERE user_id=? UNION SELECT 1 FROM boss_encounters WHERE user_id=? UNION SELECT 1 FROM raid_encounters WHERE user_id=?',(opponent.id,opponent.id,opponent.id)).fetchone()
        if pending or opponent_pending:
            return await ctx.send('⚠️ Both trainers must resolve any active hunt, Legendary encounter or raid before starting PvP.')
        ra,rb=await owned_lead(ctx.author.id),await owned_lead(opponent.id)
        if not ra or not rb:return await ctx.send('❌ Both trainers need a Pokémon in team slot 1.')
        if ra[8]<=0 or rb[8]<=0:return await ctx.send('❌ Both lead Pokémon must have HP.')
        self.challenges[ctx.author.id]=opponent.id;self.challenges[opponent.id]=ctx.author.id
        view=TimedView(timeout=30, timeout_text='⏰ Challenge timed out.');accept=discord.ui.Button(label='Accept Battle',style=discord.ButtonStyle.success);decline=discord.ui.Button(label='Decline',style=discord.ButtonStyle.danger);view.add_item(accept);view.add_item(decline)
        async def challenge_timeout():
            self.challenges.pop(ctx.author.id,None);self.challenges.pop(opponent.id,None)
            ACTIVE_VIEWS.pop(ctx.author.id,None);ACTIVE_VIEWS.pop(opponent.id,None)
            await TimedView.on_timeout(view)
        view.on_timeout=challenge_timeout
        async def acc(i):
            if i.user.id!=opponent.id:return await i.response.send_message('Only the challenged player can accept.',ephemeral=True)
            # Acknowledge before move data/sprite lookups, which can take longer than Discord's 3-second limit.
            await i.response.defer()
            view.stop()
            self.challenges.pop(ctx.author.id,None);self.challenges.pop(opponent.id,None)
            rem_a = pv_battle_cooldown_remaining(ctx.author.id, 'pvp')
            rem_b = pv_battle_cooldown_remaining(opponent.id, 'pvp')
            if rem_a or rem_b:
                ACTIVE_VIEWS.pop(ctx.author.id,None); ACTIVE_VIEWS.pop(opponent.id,None)
                wait = max(rem_a, rem_b)
                return await ctx.send(f'⏳ One trainer is on battle cooldown. Wait **{wait}s** before starting this battle.')
            p=PvPBattle(ctx.author.id,opponent.id,ra,rb)
            try:
                await p.setup()
                pv=p.view()
                p.message=i.message;pv.message=i.message
                await i.edit_original_response(content=None,embed=await p.make_embed(),attachments=getattr(p,'radiant_art_files',[]),view=pv)
                pv_start_battle_cooldown(ctx.author.id, 'pvp'); pv_start_battle_cooldown(opponent.id, 'pvp')
                ACTIVE_VIEWS[ctx.author.id]=p;ACTIVE_VIEWS[opponent.id]=p
            except Exception as exc:
                print(f'PvP challenge acceptance failed: {exc!r}')
                ACTIVE_VIEWS.pop(ctx.author.id,None);ACTIVE_VIEWS.pop(opponent.id,None)
                try:
                    await i.edit_original_response(content='⚠️ The battle could not load right now. Please run `!pvp @user` again.',embed=None,view=None)
                except Exception as update_exc:
                    print(f'PvP challenge recovery update failed: {update_exc!r}')
        async def dec(i):
            if i.user.id!=opponent.id:return await i.response.send_message('Only the challenged player can decline.',ephemeral=True)
            view.stop()
            self.challenges.pop(ctx.author.id,None);self.challenges.pop(opponent.id,None);ACTIVE_VIEWS.pop(ctx.author.id,None);ACTIVE_VIEWS.pop(opponent.id,None);await i.response.edit_message(content='❌ Challenge declined.',view=None)
        accept.callback=acc;decline.callback=dec
        view.message=await ctx.send(f'⚔️ <@{ctx.author.id}> challenged <@{opponent.id}> to a Pokémon battle!\n⏳ They have 30 seconds to accept or decline. After acceptance, the battle stays active until it ends or is cancelled.',view=view); ACTIVE_VIEWS[ctx.author.id]=view; ACTIVE_VIEWS[opponent.id]=view
    @commands.command(name='iteminfo', aliases=['item-info'], description='Show detailed information about a shop item.')
    async def iteminfo(self, ctx, *, name: str):
        """Show information for an item by its name or catalogue key."""
        query = name.strip().casefold().replace('_', ' ').replace('-', ' ')
        found = None
        for key, (slug, label, cost, description, short_id) in SHOP_ITEMS.items():
            if query in {slug.casefold().replace('-', ' '), label.casefold(), str(key), short_id.casefold()}:
                found = (key, slug, label, cost, description, short_id)
                break
        if not found:
            # Allow a unique partial item name, but never guess if multiple match.
            matches = [(key, slug, label, cost, description, short_id) for key, (slug, label, cost, description, short_id) in SHOP_ITEMS.items() if query in label.casefold() or query in slug.casefold().replace('-', ' ')]
            if len(matches) == 1:
                found = matches[0]
            elif len(matches) > 1:
                return await ctx.send('That matches multiple items. Please provide the full item name.')
        if not found:
            return await ctx.send(f'❌ Item **{discord.utils.escape_markdown(name)}** was not found. Use `!shop` to browse available items.')
        key, slug, label, cost, description, short_id = found
        e = discord.Embed(title=f'{item_emoji(slug)} {label}', description=description, color=discord.Color.blurple())
        e.add_field(name='Shop Price', value=f'**{cost:,}** {get_vantacoin_emoji()} VantaCoins', inline=True)
        e.add_field(name='Item ID', value=f'`{key}` · `{short_id}`', inline=True)
        category = 'Storage Upgrade' if slug == 'pokemon-storage' else ('Held Item' if slug in TYPE_HELD_ITEMS or slug in {'leftovers','choice-band','choice-specs','choice-scarf','life-orb','expert-belt','focus-sash','assault-vest','rocky-helmet','muscle-band','wise-glasses','shell-bell','safety-goggles','heavy-duty-boots'} else ('TM' if 'tm' in slug else 'Consumable'))
        e.add_field(name='Category', value=category, inline=True)
        e.set_footer(text='PokéVanta Item Guide')
        await ctx.send(embed=e)

    @commands.command(name='shop',aliases=['store'],description='Browse the item shop or buy items by name, shortform, or ID.')
    async def shop(self,ctx,action:Optional[str]=None,*,product:Optional[str]=None):
        if action and action.lower()=='buy':
            if not product:
                return await ctx.send('Usage: `!shop buy <item name|shortform|id>`\nExamples: `!shop buy Potion`, `!shop buy pot47`, `!shop buy 47`')
            quantity=1
            bits=product.rsplit(maxsplit=1)
            if len(bits)==2 and bits[1].isdigit(): product,quantity=bits[0],int(bits[1])
            if quantity<1 or quantity>1000:return await ctx.send('❌ Quantity must be between 1 and 1000.')
            product_id=resolve_shop_product(product)
            if product_id is None:
                return await ctx.send(f'❌ I could not find **{product}**. Use `!shop` to see item names, unique shortforms, and IDs.')
            key,label,cost,desc,shortform=SHOP_ITEMS[product_id]
            if key == 'pokemon-storage':
                try:
                    with db() as c:
                        c.execute('BEGIN IMMEDIATE')
                        owned, capacity = pokemon_storage_status(c, ctx.author.id)
                        new_capacity = min(POKEMON_STORAGE_MAX, capacity + (POKEMON_STORAGE_STEP * quantity))
                        upgrades = (new_capacity - capacity) // POKEMON_STORAGE_STEP
                        if upgrades <= 0:
                            c.rollback()
                            return await ctx.send(f'📦 Your Pokémon Storage is already at the maximum capacity of **{POKEMON_STORAGE_MAX}**.')
                        total = cost * upgrades
                        row=c.execute('SELECT coins FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
                        balance_before=row[0] if row else 0
                        if balance_before < total:
                            c.rollback()
                            return await ctx.send(f'❌ {label} ×{upgrades} costs **{total:,} VantaCoins**, but you have **{balance_before:,}**.')
                        c.execute('INSERT INTO pv_pokemon_storage(user_id,capacity) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET capacity=excluded.capacity', (ctx.author.id,new_capacity))
                        c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(total,ctx.author.id))
                        balance=balance_before-total
                        c.commit()
                except Exception as exc:
                    print(f'Pokémon storage purchase failed for user {ctx.author.id}: {exc!r}')
                    return await ctx.send('❌ Storage upgrade failed. No VantaCoins were charged; please try again.')
                return await ctx.send(f'📦 **Pokémon Storage upgraded!**\nCapacity: **{capacity} → {new_capacity}** Pokémon (+{new_capacity-capacity}).\nUpgrade cost: **{total:,} VantaCoins** · Remaining balance: **{balance:,}**.\nYou can upgrade up to **{POKEMON_STORAGE_MAX} Pokémon** total.')
            total=cost*quantity
            try:
                with db() as c:
                    c.execute('BEGIN IMMEDIATE')
                    row=c.execute('SELECT coins FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
                    balance_before=row[0] if row else 0
                    if balance_before < total:
                        c.rollback()
                        return await ctx.send(f'❌ {item_emoji(key)} **{label} ×{quantity}** costs {total:,} {get_vantacoin_emoji()} VantaCoins, but you have {balance_before:,}.')
                    c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(total,ctx.author.id))
                    c.execute('INSERT INTO inventory(user_id,item,amount) VALUES(?,?,?) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+excluded.amount',(ctx.author.id,key,quantity))
                    balance=balance_before-total
                    c.commit()
            except Exception as exc:
                print(f'Shop purchase failed for user {ctx.author.id}, product {product_id}: {exc!r}')
                return await ctx.send('❌ Purchase failed. Please try again; if it repeats, send the Termux error.')
            consumable = key in {'potion','super-potion','hyper-potion','max-potion','full-restore'}
            howto = f'Use `!useitem {shortform} <pokemon_id>`' if consumable else f'Equip with `!giveitem {shortform} <pokemon_id>`'
            return await ctx.send(f'🛒 **Purchase successful!**\nBought {item_emoji(key)} **{label} ×{quantity}** for **{total:,} {get_vantacoin_emoji()} VantaCoins**.\n🎒 Added to your inventory. Shortform: `{shortform}`.\n💰 Remaining balance: **{balance:,} {get_vantacoin_emoji()} VantaCoins**.\n{howto}.')
        if action and action.lower() in ('sell','sellback'):
            if not product:
                return await ctx.send('Usage: `!market sell <item name|shortform|id> [quantity]`')
            quantity=1
            bits=product.rsplit(maxsplit=1)
            if len(bits)==2 and bits[1].isdigit(): product,quantity=bits[0],int(bits[1])
            if quantity<1 or quantity>1000:
                return await ctx.send('❌ Quantity must be between 1 and 1000.')
            product_id=resolve_shop_product(product)
            if product_id is None:
                return await ctx.send(f'❌ I could not find **{product}**. Use `!market` to browse the market.')
            key,label,cost,desc,shortform=SHOP_ITEMS[product_id]
            if key == 'pokemon-storage':
                return await ctx.send('❌ Pokémon Storage upgrades are permanent and cannot be sold.')
            payout=max(1, cost//2)*quantity
            try:
                with db() as c:
                    c.execute('BEGIN IMMEDIATE')
                    row=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key)).fetchone()
                    owned=int(row[0]) if row else 0
                    if owned < quantity:
                        c.rollback()
                        return await ctx.send(f'❌ You only have **{owned}× {label}** to sell.')
                    if owned == quantity:
                        c.execute('DELETE FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key))
                    else:
                        c.execute('UPDATE inventory SET amount=amount-? WHERE user_id=? AND item=?',(quantity,ctx.author.id,key))
                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(payout,ctx.author.id))
                    c.commit()
            except sqlite3.Error:
                return await ctx.send('❌ Sale failed. Please try again.')
            e=discord.Embed(title='💎 Vanta Market — Sale Complete', description=f'Sold {item_emoji(key)} **{label} ×{quantity}** for **{payout:,} {get_vantacoin_emoji()} VantaCoins**.', color=discord.Color.green())
            e.set_footer(text='Market resale value: 50% of the listed purchase price.')
            return await ctx.send(embed=e)
        category = 'all'
        if action and action.lower() == 'view':
            requested = (product or 'all').strip().lower().replace('-', ' ').replace('_', ' ')
            aliases = {
                'all':'all', 'any':'all', 'ally':'all', 'everything':'all',
                'potion':'potions', 'potions':'potions',
                'held':'held', 'held item':'held', 'held items':'held', 'items':'held', 'equipment':'held',
                'storage':'storage', 'pokemon storage':'storage', 'pokémon storage':'storage', 'box upgrades':'storage'
            }
            category = aliases.get(requested)
            if category is None:
                return await ctx.send('❌ Category not found. Use `!shop view potions`, `!shop view held`, `!shop view storage`, or `!shop view all`.')
        view=ShopView(ctx.author.id, category, guild=ctx.guild)
        view.message=await ctx.send(embed=view.make_embed(),view=view)

    @commands.command(name='market', aliases=['m','trademarket','globaltrade'], description='List, browse, buy, or sell Pokémon on the Vanta global market.')
    async def market(self, ctx, action: Optional[str] = None, *, details: Optional[str] = None):
        """PokéMeow-inspired player-to-player Pokémon listings market."""
        with db() as c:
            c.execute("CREATE TABLE IF NOT EXISTS market_listings (listing_id INTEGER PRIMARY KEY AUTOINCREMENT, seller_id INTEGER NOT NULL, pokemon_id INTEGER NOT NULL, pokemon_name TEXT NOT NULL, price INTEGER NOT NULL, status TEXT NOT NULL DEFAULT 'active', buyer_id INTEGER, proceeds INTEGER NOT NULL DEFAULT 0, created_at INTEGER NOT NULL DEFAULT 0)")
            cols={r[1] for r in c.execute('PRAGMA table_info(market_listings)').fetchall()}
            if 'shiny' not in cols: c.execute('ALTER TABLE market_listings ADD COLUMN shiny INTEGER NOT NULL DEFAULT 0')
            if 'level' not in cols: c.execute('ALTER TABLE market_listings ADD COLUMN level INTEGER NOT NULL DEFAULT 1')
        action = (action or '').lower().strip()
        details = (details or '').strip()
        if not action:
            e=discord.Embed(title='🌐 Vanta Global Market',description='Trade Pokémon with other trainers using VantaCoins.',color=discord.Color.blurple())
            e.add_field(name='🔎 Browse',value='`!market view recent`\n`!market view <Pokémon name>`\n`!market view user @user`',inline=False)
            e.add_field(name='💰 List a Pokémon',value='`!market offer <Pokémon ID> <price>`\nExample: `!market offer 12 2500`',inline=False)
            e.add_field(name='🛒 Buy / your listings',value='`!market buy <listing ID>`\n`!market listings`',inline=True)
            e.add_field(name='↩️ Remove / claim',value='`!market remove <listing ID>`\n`!market claim <listing ID>`\n`!m claim all`',inline=True)
            e.set_footer(text='5% market fee applies when claiming sold listings. Use !shop for items.')
            return await ctx.send(embed=e)
        if action == 'offer':
            bits=details.split()
            if len(bits)!=2 or not all(x.isdigit() for x in bits): return await ctx.send('Usage: `!market offer <Pokémon ID> <price>`')
            pokemon_id,price=map(int,bits)
            if price<1 or price>2_000_000_000: return await ctx.send('❌ Price must be between 1 and 2,000,000,000 VantaCoins.')
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                requested_id=pokemon_id; pokemon_id=resolve_box_id(c,ctx.author.id,requested_id)
                mon=c.execute('SELECT instance_id,name,level,shiny,nickname,held_item FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone() if pokemon_id else None
                if not mon: c.rollback(); return await ctx.send('❌ That Pokémon ID is not yours. Use `!box` to find its ID.')
                if mon[5]: c.rollback(); return await ctx.send('❌ Remove its held item before listing this Pokémon.')
                for table in ('team','boss_party','raid_party'): c.execute(f'DELETE FROM {table} WHERE instance_id=?',(pokemon_id,))
                transfer_pokemon_owner(c,pokemon_id,ctx.author.id,0)
                cur=c.execute("INSERT INTO market_listings(seller_id,pokemon_id,pokemon_name,price,status,created_at,shiny,level) VALUES(?,?,?,?,'active',?,?,?)",(ctx.author.id,pokemon_id,mon[1],price,int(time.time()),int(mon[3]),int(mon[2])))
                lid=cur.lastrowid; c.commit()
            shiny='✨ Shiny ' if mon[3] else ''
            e=discord.Embed(title='📦 Pokémon listed successfully!',description=f'{shiny}**{mon[1].title()}** (Lv. {mon[2]}) is now on the global market.',color=discord.Color.green())
            e.add_field(name='Listing ID',value=f'`{lid}`',inline=True); e.add_field(name='Asking price',value=f'**{price:,}** {get_vantacoin_emoji()} VantaCoins',inline=True)
            e.set_footer(text='The Pokémon is held safely by the market until purchased or removed.')
            return await ctx.send(embed=e)
        if action in ('view','browse','search'):
            if not details or details.lower()=='recent':
                with db() as c: rows=c.execute("SELECT listing_id,seller_id,pokemon_name,price,shiny,level FROM market_listings WHERE status='active' ORDER BY listing_id DESC LIMIT 10").fetchall()
                title='🆕 Recent Pokémon Listings'
            elif details.lower().startswith('user '):
                target=ctx.message.mentions[0].id if ctx.message.mentions else None
                if target is None:
                    val=details[5:].strip().strip('<@!>')
                    if val.isdigit(): target=int(val)
                if target is None: return await ctx.send('Usage: `!market view user @user`')
                with db() as c: rows=c.execute("SELECT listing_id,seller_id,pokemon_name,price,shiny,level FROM market_listings WHERE status='active' AND seller_id=? ORDER BY listing_id DESC LIMIT 10",(target,)).fetchall()
                title=f'🧑‍💼 Active listings by <@{target}>'
            else:
                with db() as c: rows=c.execute("SELECT listing_id,seller_id,pokemon_name,price,shiny,level FROM market_listings WHERE status='active' AND lower(pokemon_name) LIKE ? ORDER BY listing_id DESC LIMIT 10",(f'%{details.lower()}%',)).fetchall()
                title=f'🔎 Market search: {details[:80]}'
            e=discord.Embed(title=title,color=discord.Color.blurple())
            e.description='\n\n'.join(f'{"✨ " if shiny else ""}**#{lid} · {name.replace("-", " " ).title()}** · Lv. **{level}** — **{price:,}** {get_vantacoin_emoji()}\nSeller: <@{seller}> · `!market buy {lid}`' for lid,seller,name,price,shiny,level in rows) if rows else 'No active listings found. Try `!market view recent`.'
            e.set_footer(text='Showing up to 10 active listings.')
            return await ctx.send(embed=e,allowed_mentions=discord.AllowedMentions(users=True))
        if action in ('listings','offers'):
            with db() as c: rows=c.execute("SELECT listing_id,pokemon_name,price,status FROM market_listings WHERE seller_id=? AND status IN ('active','sold') ORDER BY listing_id DESC LIMIT 15",(ctx.author.id,)).fetchall()
            e=discord.Embed(title=f'📋 {ctx.author.display_name}’s Market Listings',color=discord.Color.blurple())
            with db() as c:
                shiny_map={int(r[0]):bool(r[1]) for r in c.execute("SELECT listing_id,shiny FROM market_listings WHERE seller_id=? AND status IN ('active','sold')",(ctx.author.id,)).fetchall()}
            e.description='\n\n'.join(((f'✨ ' if shiny_map.get(int(lid),False) else '') + (f'**#{lid} · {name.replace(chr(45), chr(32)).title()}** — {price:,} coins · Active\nRemove: `!market remove {lid}`' if status=='active' else f'**#{lid} · {name.replace(chr(45), chr(32)).title()}** — Sold · Claim: `!market claim {lid}`')) for lid,name,price,status in rows) if rows else 'You have no active or unclaimed sold listings.'
            return await ctx.send(embed=e)
        if action=='buy':
            if not details.isdigit() or int(details)<1: return await ctx.send('Usage: `!market buy <listing ID>`')
            lid=int(details)
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                listing=c.execute("SELECT seller_id,pokemon_id,pokemon_name,price,shiny FROM market_listings WHERE listing_id=? AND status='active'",(lid,)).fetchone()
                if not listing: c.rollback(); return await ctx.send('❌ That listing is no longer available.')
                seller,pokemon_id,pname,price,listing_shiny=listing
                if seller==ctx.author.id: c.rollback(); return await ctx.send('❌ You cannot buy your own listing. Use `!market remove {lid}`.')
                row=c.execute('SELECT coins FROM players WHERE user_id=?',(ctx.author.id,)).fetchone(); balance=int(row[0]) if row else 0
                if balance<price: c.rollback(); return await ctx.send(f'❌ Not enough balance. Price: **{price:,}** coins; your balance: **{balance:,}**.')
                if not c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=0',(pokemon_id,)).fetchone(): c.rollback(); return await ctx.send('❌ Listing could not be verified. Please contact an administrator.')
                pokemon_variant=c.execute('SELECT shiny,radiant FROM pokemon WHERE instance_id=? AND user_id=0',(pokemon_id,)).fetchone()
                is_rare_transfer=bool(pokemon_variant and (pokemon_variant[0] or pokemon_variant[1]))
                owned_count, storage_capacity = pokemon_storage_status(c, ctx.author.id)
                if not is_rare_transfer and owned_count >= storage_capacity: c.rollback(); return await ctx.send(pokemon_storage_full_message(owned_count, storage_capacity))
                c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(price,ctx.author.id))
                transfer_result=transfer_pokemon_owner(c,pokemon_id,0,ctx.author.id)
                new_box_id=get_box_id(c,ctx.author.id,pokemon_id)
                kept_rare=bool(c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=? AND unclaimed=1',(pokemon_id,ctx.author.id)).fetchone())
                c.execute("UPDATE market_listings SET status='sold',buyer_id=?,proceeds=? WHERE listing_id=? AND status='active'",(ctx.author.id,price,lid)); c.commit()
            market_location=(f'Saved in `!unclaimed` · Unclaimed ID `{pokemon_id}`' if kept_rare else (f'Box ID `{new_box_id}`' if new_box_id is not None else 'The rare Pokémon could not be kept because Unclaimed Storage was full (10/10).'))
            e=discord.Embed(title='🎉 Market purchase successful!',description=f'{ctx.author.mention} bought {"✨ " if listing_shiny else ""}**{pname.replace(chr(45), chr(32)).title()}** from <@{seller}>!\n{market_location}',color=discord.Color.green())
            e.add_field(name='Paid',value=f'**{price:,}** {get_vantacoin_emoji()} VantaCoins',inline=True)
            e.set_footer(text=f'Listing #{lid} · Seller can claim proceeds with !market claim {lid}')
            await ctx.send(embed=e,allowed_mentions=discord.AllowedMentions(users=True))
            if ctx.guild:
                await send_developer_log(ctx.bot, 'coins', '🛒 Market Purchase Completed', f'{ctx.author.mention} purchased {"✨ " if listing_shiny else ""}**{pname.replace(chr(45), chr(32)).title()}** from <@{seller}> for **{price:,} VantaCoins**.\n**Result:** Purchase completed successfully.', guild=ctx.guild, user=ctx.author)
            return
        if action=='remove':
            if not details.isdigit(): return await ctx.send('Usage: `!market remove <listing ID>`')
            lid=int(details)
            with db() as c:
                c.execute('BEGIN IMMEDIATE'); row=c.execute("SELECT pokemon_id,pokemon_name,shiny FROM market_listings WHERE listing_id=? AND seller_id=? AND status='active'",(lid,ctx.author.id)).fetchone()
                if not row: c.rollback(); return await ctx.send('❌ No active listing with that ID belongs to you.')
                pokemon_id,pname,listing_shiny=row
                variant=c.execute('SELECT shiny,radiant FROM pokemon WHERE instance_id=? AND user_id=0',(pokemon_id,)).fetchone()
                is_rare_return=bool(variant and (variant[0] or variant[1]))
                owned_count, storage_capacity = pokemon_storage_status(c, ctx.author.id)
                if not is_rare_return and owned_count >= storage_capacity: c.rollback(); return await ctx.send(pokemon_storage_full_message(owned_count, storage_capacity))
                transfer_pokemon_owner(c,pokemon_id,0,ctx.author.id)
                kept_rare=bool(c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=? AND unclaimed=1',(pokemon_id,ctx.author.id)).fetchone())
                c.execute("UPDATE market_listings SET status='removed' WHERE listing_id=?",(lid,)); c.commit()
            return_note=(f'Saved in `!unclaimed` · Unclaimed ID `{pokemon_id}`.' if kept_rare else ('Unclaimed Storage was full (10/10), so the rare Pokémon vanished.' if is_rare_return else 'Returned to your regular Box.'))
            return await ctx.send(embed=discord.Embed(title='↩️ Listing removed',description=f'{"✨ " if listing_shiny else ""}**{pname.replace(chr(45), chr(32)).title()}** — {return_note}',color=discord.Color.orange()))
        if action=='claim':
            if details.lower()=='all':
                with db() as c:
                    c.execute('BEGIN IMMEDIATE')
                    rows=c.execute("SELECT listing_id,proceeds,pokemon_name,shiny FROM market_listings WHERE seller_id=? AND status='sold' ORDER BY listing_id",(ctx.author.id,)).fetchall()
                    if not rows:
                        c.rollback(); return await ctx.send('❌ You have no sold listings to claim.')
                    gross=sum(max(0,int(r[1])) for r in rows); fee=(gross*5)//100; payout=gross-fee
                    ids=[int(r[0]) for r in rows]
                    c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(payout,ctx.author.id))
                    c.executemany("UPDATE market_listings SET status='claimed',proceeds=0 WHERE listing_id=? AND seller_id=? AND status='sold'",[(lid,ctx.author.id) for lid in ids])
                    c.commit()
                names=', '.join((('✨ ' if shiny else '')+name.replace('-', ' ').title()) for _,_,name,shiny in rows[:5])
                if len(rows)>5: names+=f' and {len(rows)-5} more'
                e=discord.Embed(title='💰 All Market Proceeds Claimed!',description=f'Claimed **{len(rows)}** sold listing(s): {names}.',color=discord.Color.green())
                e.add_field(name='Total sale value',value=f'{gross:,} coins',inline=True); e.add_field(name='Market fee (5%)',value=f'{fee:,} coins',inline=True); e.add_field(name='You received',value=f'**{payout:,}** {get_vantacoin_emoji()} VantaCoins',inline=True)
                return await ctx.send(embed=e)
            if not details.isdigit(): return await ctx.send('Usage: `!m claim <listing ID>` or `!m claim all`')
            lid=int(details)
            with db() as c:
                c.execute('BEGIN IMMEDIATE'); row=c.execute("SELECT proceeds,pokemon_name,shiny FROM market_listings WHERE listing_id=? AND seller_id=? AND status='sold'",(lid,ctx.author.id)).fetchone()
                if not row: c.rollback(); return await ctx.send('❌ No unclaimed sold listing with that ID belongs to you.')
                gross,pname,shiny=row; fee=(gross*5)//100; payout=gross-fee
                c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(payout,ctx.author.id)); c.execute("UPDATE market_listings SET status='claimed',proceeds=0 WHERE listing_id=?",(lid,)); c.commit()
            e=discord.Embed(title='💰 Market proceeds claimed!',description=f'Your {"✨ " if shiny else ""}**{pname.replace("-", " ").title()}** listing sold successfully.',color=discord.Color.green())
            e.add_field(name='Sale price',value=f'{gross:,} coins',inline=True); e.add_field(name='Market fee (5%)',value=f'{fee:,} coins',inline=True); e.add_field(name='You received',value=f'**{payout:,}** {get_vantacoin_emoji()} VantaCoins',inline=True)
            await ctx.send(embed=e)
            if ctx.guild:
                await send_developer_log(ctx.bot, 'coins', '💰 Market Proceeds Claimed', f'{ctx.author.mention} claimed **{payout:,} VantaCoins** after sale of {"✨ " if shiny else ""}**{pname.replace(chr(45), chr(32)).title()}**. Sale value: {gross:,}; fee: {fee:,}.\n**Result:** Proceeds credited successfully.', guild=ctx.guild, user=ctx.author)
            return
        return await ctx.send('Unknown market action. Use `!market` to see all market commands.')

    @commands.command(name='giveitem',aliases=['equip','holditem'])
    async def giveitem(self,ctx,*,args:str):
        parts=args.rsplit(maxsplit=1)
        if len(parts)!=2 or (not parts[1].isdigit() and parts[1].lower() != 'all'):
            return await ctx.send('Usage: `!giveitem <item name|shortform|id> <pokemon_id>` — example: `!giveitem Choice Band 12`')
        product,pokemon_text=parts; public_box_id=int(pokemon_text) if pokemon_text.isdigit() else None; pokemon_id=public_box_id
        if pokemon_id is not None:
            with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
            if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Check `!box`.')
        product_id=resolve_shop_product(product)
        if product_id is None:
            return await ctx.send('❌ Unknown item. Use `!shop` to see item names and shortforms.')
        key,label,cost,desc,shortform=SHOP_ITEMS[product_id]
        if product_id in (52, 53, 54):
            with db() as c:
                row=c.execute('SELECT * FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
                stock=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key)).fetchone()
            if not row:return await ctx.send('❌ That Pokémon ID is not yours. Use `!box` to check your Pokémon IDs.')
            if not stock or stock[0]<1:return await ctx.send(f'❌ You do not own {item_emoji(key)} **{label}**. Buy it with `!shop buy {shortform}`.')
            if product_id == 54:
                pool=await move_pool(row[2],fast=False)
                view=EliteChargedMoveView(ctx.author.id,pokemon_id,key,row[3],pool)
                view.message=await ctx.send(f'✨ Choose the new Charged Move for **{row[3].title()}** (ID `{public_box_id}`). Your current move stays until you select one.',view=view)
                return
            fast=(product_id==52); pool=await move_pool(row[2],fast=fast); selected=random.choice(pool)
            column='fast_move' if fast else 'charged_move'
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                current=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key)).fetchone()
                if not current or current[0]<1:
                    c.rollback(); return await ctx.send(f'❌ You no longer have {item_emoji(key)} **{label}** in your inventory.')
                c.execute('UPDATE pokemon SET '+column+'=? WHERE instance_id=? AND user_id=?',(selected['name'],pokemon_id,ctx.author.id))
                c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=?',(ctx.author.id,key))
                c.execute('DELETE FROM inventory WHERE user_id=? AND item=? AND amount<=0',(ctx.author.id,key))
            kind='Fast' if fast else 'Charged'
            return await ctx.send(f'✅ **{row[3].title()}** (ID `{public_box_id}`) changed its {kind} Move to **{selected["name"].replace("-", " ").title()}** using {item_emoji(key)} {label}.')
        if key in {'potion','super-potion','hyper-potion','max-potion','full-restore'}:
            return await ctx.send('🧪 This is a consumable; use `!useitem <item> <pokemon_id>`.')
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                row=c.execute('SELECT instance_id,name,held_item FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
                if not row:
                    c.rollback()
                    return await ctx.send('❌ That Pokémon ID is not yours. Use `!box` to check your Pokémon IDs.')
                old_item=row[2] or ''
                if old_item==key:
                    c.rollback()
                    return await ctx.send(f'{item_emoji(key)} **{row[1].title()}** (ID `{public_box_id}`) is already holding **{label}**.')
                stock=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key)).fetchone()
                if not stock or stock[0] <= 0:
                    c.rollback()
                    return await ctx.send(f'❌ You do not own {item_emoji(key)} **{label}** in your inventory. Buy it with `!shop buy {shortform} 1`.')
                # Held items are stackable: each inventory copy can be equipped to a different Pokémon.
                # Do not reject an item just because another Pokémon holds the same item type;
                # the inventory quantity check above is the source of truth.
                c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=?',(ctx.author.id,key))
                if old_item:
                    c.execute('INSERT INTO inventory(user_id,item,amount) VALUES(?,?,1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1',(ctx.author.id,old_item))
                c.execute('UPDATE pokemon SET held_item=? WHERE instance_id=? AND user_id=?',(key,pokemon_id,ctx.author.id))
                c.commit()
        except Exception as exc:
            print(f'giveitem failed for user {ctx.author.id}, Pokémon {pokemon_id}: {exc!r}')
            return await ctx.send('❌ Could not equip that item because of a database error. No changes were saved; please try again.')
        previous=f'\n↩️ {item_emoji(old_item)} Returned **{ITEM_BY_KEY[old_item][2] if old_item in ITEM_BY_KEY else old_item.replace("-", " ").title()}** to your inventory.' if old_item else ''
        await ctx.send(f'{item_emoji(key)} **{label}** is now held by **{row[1].title()}** (Pokémon ID `{public_box_id}`).\n🎒 Inventory: **−1 {item_emoji(key)} {label}**.'+previous)

    @commands.command(name='takeitem',aliases=['unequip','removehelditem'])
    async def takeitem(self,ctx,pokemon_id:int):
        """Remove a Pokémon's held item and return it to the owner's inventory."""
        public_box_id=pokemon_id
        with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
        if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Check `!box`.')
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                row=c.execute('SELECT instance_id,name,held_item FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
                if not row:
                    c.rollback()
                    return await ctx.send('❌ That Pokémon ID is not yours. Use `!box` to check your Pokémon IDs.')
                held=row[2] or ''
                if not held:
                    c.rollback()
                    return await ctx.send(f'ℹ️ **{row[1].title()}** (Pokémon ID `{public_box_id}`) is not holding an item.')
                c.execute('INSERT INTO inventory(user_id,item,amount) VALUES(?,?,1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1',(ctx.author.id,held))
                c.execute("UPDATE pokemon SET held_item='' WHERE instance_id=? AND user_id=?",(pokemon_id,ctx.author.id))
                c.commit()
        except Exception as exc:
            print(f'takeitem failed for user {ctx.author.id}, Pokémon {pokemon_id}: {exc!r}')
            return await ctx.send('❌ Could not remove that held item because of a database error. No changes were saved; please try again.')
        label=ITEM_BY_KEY[held][2] if held in ITEM_BY_KEY else held.replace('-', ' ').title()
        await ctx.send(f'🎒 Took {item_emoji(held)} **{label}** from **{row[1].title()}** (Pokémon ID `{public_box_id}`). The item was returned to your inventory (+1).')

    @commands.command(name='useitem',aliases=['use','itemuse'])
    async def useitem(self,ctx,*,args:str):
        parts=args.rsplit(maxsplit=1)
        if len(parts)!=2 or (not parts[1].isdigit() and parts[1].lower() != 'all'):
            return await ctx.send('Usage: `!useitem <potion name|shortform|id> <pokemon_id|all>` — example: `!useitem Potion 12` or `!use 51 all` for bulk Full Restore')
        product,pokemon_text=parts
        public_box_id=None if pokemon_text.lower()=='all' else int(pokemon_text)
        pokemon_id=public_box_id
        if pokemon_id is not None:
            with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
            if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Check `!box`.')
        product_id=resolve_shop_product(product)
        if product_id is None:return await ctx.send('❌ Unknown item. Use `!shop` or `!inventory` to see item names, shortforms, and IDs.')
        key,label,cost,desc,shortform=SHOP_ITEMS[product_id]
        consumable_keys={'potion','super-potion','hyper-potion','max-potion','full-restore'}
        if key not in consumable_keys:return await ctx.send('❌ This is a held item. Equip it with `!giveitem <item_id> <pokemon_id>`.')
        with db() as c:
            row=c.execute('SELECT instance_id,name,hp,max_hp,status_condition FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
            stock=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key)).fetchone()
        if pokemon_text.lower() == 'all':
            if key not in {'potion','super-potion','hyper-potion','max-potion','full-restore'}:
                return await ctx.send('❌ Bulk use with `all` is available for potions and restores only.')
            if not stock or stock[0] <= 0:
                return await ctx.send(f'❌ You do not own {item_emoji(key)} **{label}**. Buy it with `!shop buy {shortform} 1`.')
            heal_amount = {'potion': 20, 'super-potion': 50, 'hyper-potion': 120}.get(key)
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                current = c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?', (ctx.author.id, key)).fetchone()
                if not current or current[0] <= 0:
                    c.rollback()
                    return await ctx.send(f'❌ You do not own {item_emoji(key)} **{label}**. Buy it with `!shop buy {shortform} 1`.')
                if key == 'full-restore':
                    targets = c.execute("SELECT instance_id,name,hp,max_hp,status_condition FROM pokemon WHERE user_id=? AND (hp<max_hp OR COALESCE(status_condition,'')!='') ORDER BY instance_id", (ctx.author.id,)).fetchall()
                else:
                    targets = c.execute('SELECT instance_id,name,hp,max_hp,status_condition FROM pokemon WHERE user_id=? AND hp<max_hp ORDER BY instance_id', (ctx.author.id,)).fetchall()
                if not targets:
                    c.rollback()
                    return await ctx.send(f'ℹ️ None of your Pokémon need **{item_emoji(key)} {label}**. No items were consumed.')
                available = current[0]
                healed = min(len(targets), available)
                for target in targets[:healed]:
                    pid, pname, old_hp, max_hp, status = target
                    new_hp = max_hp if key in {'max-potion','full-restore'} else min(max_hp, old_hp + heal_amount)
                    new_status = '' if key == 'full-restore' else (status or '')
                    c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=? AND user_id=?', (new_hp, new_status, pid, ctx.author.id))
                c.execute('UPDATE inventory SET amount=amount-? WHERE user_id=? AND item=?', (healed, ctx.author.id, key))
                c.commit()
            missed = len(targets) - healed
            summary = f'🧪 Used {item_emoji(key)} **{label}** on **{healed} Pokémon**.'
            if missed:
                summary += f'\n⚠️ **{missed} Pokémon could not be healed** because you did not have enough {label.lower()}s. Buy more from `!shop`.'
            await ctx.send(summary)
            return
        if not row:return await ctx.send('❌ That Pokémon ID is not yours. Use `!box` to check its ID.')
        if not stock or stock[0]<=0:return await ctx.send(f'❌ You do not own {item_emoji(key)} **{label}**. Buy it with `!shop buy {shortform} 1`.')
        hp,maxhp,status=row[2],row[3],row[4] or ''
        old_hp,old_status=hp,status
        if key=='potion':
            if hp>=maxhp:return await ctx.send(f'ℹ️ **{row[1].title()}** already has full HP. **{item_emoji(key)} {label}** was not consumed.')
            hp=min(maxhp,hp+20);msg=f'restored {hp-old_hp} HP'
        elif key=='super-potion':
            if hp>=maxhp:return await ctx.send(f'ℹ️ **{row[1].title()}** already has full HP. **{item_emoji(key)} {label}** was not consumed.')
            hp=min(maxhp,hp+50);msg=f'restored {hp-old_hp} HP'
        elif key=='hyper-potion':
            if hp>=maxhp:return await ctx.send(f'ℹ️ **{row[1].title()}** already has full HP. **{item_emoji(key)} {label}** was not consumed.')
            hp=min(maxhp,hp+120);msg=f'restored {hp-old_hp} HP'
        elif key=='max-potion':
            if hp>=maxhp:return await ctx.send(f'ℹ️ **{row[1].title()}** already has full HP. **{item_emoji(key)} {label}** was not consumed.')
            hp=maxhp;msg='restored all HP'
        elif key=='full-restore':
            if hp>=maxhp and not status:return await ctx.send(f'ℹ️ **{row[1].title()}** already has full HP and no status condition. **{item_emoji(key)} {label}** was not consumed.')
            hp=maxhp;status='';msg='restored all HP and cured all status conditions'
        else:
            return await ctx.send('❌ This item does not have a use effect yet.')
        # Save the effect and consume the item together so failed uses do not lose inventory.
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            current=c.execute('SELECT amount FROM inventory WHERE user_id=? AND item=?',(ctx.author.id,key)).fetchone()
            if not current or current[0]<=0:
                c.rollback();return await ctx.send(f'❌ You do not own **{label}** anymore. No changes were made.')
            c.execute('UPDATE pokemon SET hp=?,status_condition=? WHERE instance_id=? AND user_id=?',(hp,status,pokemon_id,ctx.author.id))
            c.execute('UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item=?',(ctx.author.id,key))
            c.commit()
        await ctx.send(f'🧪 Used {item_emoji(key)} **{label}** on **{row[1].title()}** (ID `{public_box_id}`): {msg}. HP: {hp_bar(hp,maxhp)} • Status: **{status_label(status)}**.')

    @commands.command(name='inventory',aliases=['inv','bag'],description='View your inventory in pages of ten entries.')
    async def inventory(self,ctx):
        ensure_player(ctx.author.id)
        entries=[]
        with db() as c:
            stock=c.execute('SELECT item,amount FROM inventory WHERE user_id=? AND amount>0 ORDER BY item COLLATE NOCASE',(ctx.author.id,)).fetchall()
            equipped=c.execute("SELECT held_item,name,instance_id FROM pokemon WHERE user_id=? AND held_item<>'' ORDER BY held_item COLLATE NOCASE,name COLLATE NOCASE",(ctx.author.id,)).fetchall()
        for item,amount in stock:
            info=ITEM_BY_KEY.get(item)
            if info:
                pid, key, label, cost, desc, shortform=info
                detail=f'Quantity: **{amount}** • Shop ID: `{pid}` • Shortform: `{shortform}`\n{desc}'
            else:
                label=item.replace('-',' ').title();detail=f'Quantity: **{amount}**'
            entries.append((f'{item_emoji(item)} {label}',detail))
        for item,name,iid in equipped:
            info=ITEM_BY_KEY.get(item)
            label=info[2] if info else item.replace('-',' ').title()
            entries.append((f'{item_emoji(item)} {label} — Equipped',f'Equipped to **{name.title()}** (Pokémon ID `{iid}`). This copy is equipped; any additional copies in inventory can be equipped to other Pokémon.'))
        entries.sort(key=lambda x:x[0].casefold())
        view=InventoryView(ctx.author.id,entries)
        view.message=await ctx.send(embed=view.make_embed(),view=view)
    @commands.command(name='pass', description='Dev-only: add Raid Passes to a player.')
    async def pass_command(self, ctx, action: str = None, member: discord.Member = None, quantity: int = None):
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('❌ This command is restricted to the bot developer.')
        if (action or '').lower() != 'add' or member is None or quantity is None:
            return await ctx.send('Usage: `!pass add @user <quantity>`')
        if quantity <= 0 or quantity > 100000:
            return await ctx.send('❌ Quantity must be between 1 and 100,000.')
        ensure_player(member.id)
        def action_fn():
            with db() as c:
                c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'raid-pass', ?) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+excluded.amount", (member.id, quantity))
                row=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='raid-pass'",(member.id,)).fetchone()
            return f'Added **{quantity:,} Raid Pass(es)** to {member.mention}. New balance: **{row[0] if row else quantity:,}**.'
        await self.dev_confirmation(ctx,'Confirm Raid Pass addition',f'Add **{quantity:,} Raid Pass(es)** to {member.mention}?',action_fn)

    @commands.command(name='raid',description='View raid passes, spawn a special raid, or battle it; raid battles have their own 60-second cooldown.')
    async def raid(self,ctx,action:Optional[str]=None):
        uid=ctx.author.id; action=(action or 'status').lower()
        if action in ('cancel','stop','quit'):
            with db() as c:
                existed=c.execute('DELETE FROM raid_encounters WHERE user_id=?',(uid,)).rowcount
                c.execute('DELETE FROM raid_party WHERE user_id=?',(uid,))
                if existed:
                    c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'raid-pass', 1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1",(uid,))
            if not existed:return await ctx.send('ℹ️ You do not have an active raid to cancel.')
            # Also clear the in-flight marker when !raid battle is still loading
            # and has not registered its message/view yet.
            if self.active_boss_battles is not None:self.active_boss_battles.discard(uid)
            view=ACTIVE_VIEWS.pop(uid,None)
            if view and getattr(view,'raid',False):
                try:
                    if view.message: await view.message.edit(content='🛑 Raid cancelled. Your Raid Pass has been refunded.',embed=None,view=None)
                except Exception: pass
            return await ctx.send('🛑 Raid cancelled. Your Raid Pass has been returned to your inventory.')
        if action in ('battle','fight'):
            with db() as c:
                boss=c.execute('SELECT dex_id,name,level,shiny FROM raid_encounters WHERE user_id=?',(uid,)).fetchone()
                party=c.execute('SELECT p.* FROM raid_party rp JOIN pokemon p ON p.instance_id=rp.instance_id WHERE rp.user_id=? ORDER BY rp.slot',(uid,)).fetchall()
            if not boss:return await ctx.send('❌ No active raid. Use `!raid spawn` first.')
            if len(party)!=6:return await ctx.send(f'🧩 Select exactly **6 Pokémon** using `!add <ID1> <ID2> ... <ID6>` ({len(party)}/6 selected).')
            if all(r[8]<=0 for r in party):return await ctx.send('💤 All six Pokémon have fainted. Heal them before raiding.')
            remaining = pv_battle_cooldown_remaining(uid, 'raid')
            if remaining: return await ctx.send(f'⏳ Raid cooldown: wait **{remaining}s** before starting another raid battle.')
            existing_view=ACTIVE_VIEWS.get(uid)
            if uid in self.active_boss_battles:
                if isinstance(existing_view,NPCBattleView) and getattr(existing_view,'raid',False):
                    return await ctx.send('⚠️ Your raid battle is already running. Use its move buttons to continue.')
                return await ctx.send('⚠️ You already have a Legendary or raid battle starting/in progress. Finish it before starting another battle.')
            level=max(r[4] for r in party)+100
            try:
                d=await pokemon_data(boss[0])
                d['_level']=level
            except Exception as exc:
                print(f'[RAID START] Pokémon data lookup failed for user={uid}: {exc!r}')
                return await ctx.send('⚠️ I could not load the raid boss right now. Your Raid Pass and team are safe—try `!raid battle` again shortly.')
            with db() as c:
                encounter_still_exists=bool(c.execute('SELECT 1 FROM raid_encounters WHERE user_id=?',(uid,)).fetchone())
                if encounter_still_exists:c.execute('UPDATE raid_encounters SET level=? WHERE user_id=?',(level,uid))
            if not encounter_still_exists:
                return await ctx.send('🛑 Your raid was cancelled while the boss was loading.')
            lead=next((r for r in party if r[8]>0),party[0])
            view=NPCBattleView(uid,lead,d,boss=False,boss_shiny=True,active_boss_battles=self.active_boss_battles,raid=True)
            if self.active_boss_battles is not None:self.active_boss_battles.add(uid)
            try:
                await view.build()
            except Exception as exc:
                if self.active_boss_battles is not None:self.active_boss_battles.discard(uid)
                print(f'[RAID START] Battle controls failed for user={uid}: {exc!r}')
                return await ctx.send('⚠️ I could not prepare your raid battle. Your Raid Pass and selected team are still saved—try again shortly.')
            em=discord.Embed(title='🌟 SHINY RAID BOSS — 6 vs 1',description=f'**Boss:** ✨ {display_name(d)} Lv. **{level}**\nHP {hp_bar(max_hp(d,level)*4,max_hp(d,level)*4)}\n\n**Your raid squad:**\n'+'\n'.join(f'• `{r[0]}` **{r[3].title()}** Lv.{r[4]} — {hp_bar(r[8],r[9])}' for r in party)+'\n\nUse the move buttons below; if your active Pokémon faints, use Switch Pokémon to choose a healthy teammate. Raid battles have their own 60-second start cooldown. Win to receive 50 Rare Candies and the shiny boss at 75 levels below its raid level.')
            em.color=discord.Color.gold()
            try: raid_art=await battle_sprite_file(d, shiny=True)
            except Exception as exc:
                print(f'RADIANTDEX raid boss artwork failed: {exc!r}')
                raid_art=None
            if raid_art: em.set_image(url=f'attachment://{raid_art.filename}')
            else:
                art=sprite(d,shiny=True)
                if art:em.set_image(url=art)
            try:
                view.message=await ctx.send(embed=em,view=view,file=raid_art) if raid_art else await ctx.send(embed=em,view=view)
                if self.active_boss_battles is not None and uid not in self.active_boss_battles:
                    try: await view.message.edit(content='🛑 Raid cancelled.',embed=None,view=None)
                    except Exception: pass
                    view.stop()
                    return
            except Exception as exc:
                if self.active_boss_battles is not None:self.active_boss_battles.discard(uid)
                print(f'[RAID START] Could not send battle message for user={uid}: {exc!r}')
                return await ctx.send('⚠️ Discord could not post the raid battle controls. Your raid is still active; run `!raid battle` again.')
            ACTIVE_VIEWS[uid]=view
            pv_start_battle_cooldown(uid, 'raid')
            return
        if action=='spawn':
            active_view=ACTIVE_VIEWS.get(uid)
            if active_view is not None or uid in self.active_boss_battles:
                return await ctx.send('⚠️ Finish your current battle or encounter before spawning a raid.')
            with db() as c:
                # Serialize simultaneous spawn attempts so a single Raid Pass
                # cannot create multiple overlapping raids.
                c.execute('BEGIN IMMEDIATE')
                wild=c.execute('SELECT 1 FROM encounters WHERE user_id=?',(uid,)).fetchone()
                legendary=c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?',(uid,)).fetchone()
                if wild:return await ctx.send('⚠️ Resolve your active hunt with `!catch` or `!cancel` before spawning a raid.')
                if legendary:return await ctx.send('⚠️ Finish or cancel your legendary encounter before spawning a raid.')
                active=c.execute('SELECT name,level FROM raid_encounters WHERE user_id=?',(uid,)).fetchone()
                passes=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='raid-pass'",(uid,)).fetchone()
                if active:return await ctx.send(f'⚠️ You already have an active raid: ✨ **{active[0].title()}** Lv.{active[1]}. Use `!add` to select six Pokémon, then `!raid battle`.')
                if not passes or passes[0]<1:return await ctx.send(f'❌ You need a {item_display("raid-pass", "Raid Pass")}. Claim `!daily` for up to 2 daily Raid Passes.')
                c.execute("UPDATE inventory SET amount=amount-1 WHERE user_id=? AND item='raid-pass'",(uid,))
                c.execute("DELETE FROM inventory WHERE user_id=? AND item='raid-pass' AND amount<=0",(uid,))
            special_names={'nihilego','buzzwole','pheromosa','xurkitree','celesteela','kartana','guzzlord','poipole','naganadel','stakataka','blacephalon','meltan','melmetal'}
            mythical_names={'mew','celebi','jirachi','deoxys','phione','manaphy','darkrai','shaymin','arceus','victini','keldeo','meloetta','genesect','diancie','hoopa','volcanion','magearna','marshadow','zeraora','meltan','melmetal','zarude','pecharunt'}
            pool=[x for x in POKEMON_LIST if x['name'] in LEGENDARY_NAMES or x['name'] in special_names or x['name'] in mythical_names]
            if not pool:
                with db() as c:c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'raid-pass', 1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1",(uid,))
                return await ctx.send('❌ Special Pokémon data is not loaded yet; your Raid Pass was refunded.')
            chosen=random.choice(pool)
            try:
                data=await pokemon_data(chosen['name'])
                with db() as c:
                    c.execute('INSERT OR REPLACE INTO raid_encounters(user_id,dex_id,name,level,shiny) VALUES(?,?,?,?,1)',(uid,data['id'],data['name'],0))
                    c.execute('DELETE FROM raid_party WHERE user_id=?',(uid,))
            except Exception as exc:
                print(f'[RAID SPAWN] Failed for user={uid}: {exc!r}')
                with db() as c:
                    c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'raid-pass', 1) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+1",(uid,))
                return await ctx.send('⚠️ The raid could not spawn because Pokémon data failed to load. Your Raid Pass has been refunded; try again.')
            return await ctx.send(f'🌟 **Raid spawned!** A shiny special Pokémon — **{display_name(data)}** — is waiting!\n{item_display("raid-pass", "1 Raid Pass")} used. Use `!add <ID1> <ID2> <ID3> <ID4> <ID5> <ID6>`, then `!raid battle`.')
        with db() as c:
            passes=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='raid-pass'",(uid,)).fetchone()
            active=c.execute('SELECT name,level FROM raid_encounters WHERE user_id=?',(uid,)).fetchone()
            party=c.execute('SELECT p.instance_id,p.name,p.level FROM raid_party rp JOIN pokemon p ON p.instance_id=rp.instance_id WHERE rp.user_id=? ORDER BY rp.slot',(uid,)).fetchall()
        e=discord.Embed(
            title='🌟 Raid Center — How Raids Work',
            description=(
                f'{item_display("raid-pass", f"Your Raid Passes: {passes[0] if passes else 0}")}\n\n'
                'Challenge an exceptionally powerful **shiny special Pokémon** with a squad of six Pokémon. While a raid is active, `!hunt`, `!legendarybattle`, and `!battle` are blocked until you win or cancel. '
                'Raids use the existing move-and-switch battle controls.'
            ),
            color=discord.Color.gold()
        )
        e.add_field(name='🗺️ 1. Spawn a Raid', value=f'`!raid spawn`\nSpends {item_display("raid-pass", "1 Raid Pass")} to spawn a shiny Legendary, Mythical, or Ultra Beast. You can only have one active raid at a time.', inline=False)
        e.add_field(name='👥 2. Choose Your Six Pokémon', value='`!add <ID1> <ID2> <ID3> <ID4> <ID5> <ID6>`\nSelect **exactly six Pokémon IDs** you own. Your boss level is **100 levels above your highest-level selected Pokémon**.', inline=False)
        e.add_field(name='⚔️ 3. Start the Battle', value='`!raid battle`\nUse **Choose Move** and switch between your squad during the battle. Finish any other active battle first, and make sure your team can fight.', inline=False)
        e.add_field(name='🏆 Victory Rewards', value=f'Win to receive {item_display("rare-candy", "50 Rare Candies")} and add the shiny raid boss to your box at **75 levels below its raid level** (maximum Pokémon level: **300**). A failed raid gives no victory rewards, and the pass is not refunded.', inline=False)
        e.add_field(name='🍬 Level Up', value=f'`!candy <pokemon_id> <amount>` — spend {item_display("rare-candy", "Rare Candies")} to level up one of your Pokémon, up to **Lv. 300**.\n`!daily` — claim your daily reward, including {item_display("raid-pass", "2 Raid Passes")} (daily limit).', inline=False)
        if active:
            raid_level=str(active[1]) if active[1] else 'set when battle starts'
            e.add_field(name='🚨 Your Active Raid',value=f'✨ **{active[0].title()}** • Boss level: **{raid_level}**\nSelected squad: **{len(party)}/6 Pokémon**\n' + ('Run `!add` to complete your squad, then `!raid battle`.' if len(party)<6 else 'Your squad is ready. Run `!raid battle` to begin.'),inline=False)
        e.set_footer(text='Tip: Run !raid any time to check your passes and review these instructions.')
        await ctx.send(embed=e)

    @commands.command(name='candyquests', aliases=['candyquest','candytrail'], description='Complete daily Candy Trail challenges to earn Rare Candies.')
    async def candyquests(self, ctx, action: str = None):
        uid = ctx.author.id
        # Daily Candy Trail resets at 00:00 IST (Asia/Kolkata).
        day = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%Y-%m-%d')
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_candy_quests(user_id,day_key) VALUES(?,?)', (uid, day))
            row = c.execute('SELECT catches,wins,fish,claimed FROM pv_candy_quests WHERE user_id=? AND day_key=?', (uid, day)).fetchone()
            candy_row = c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='rare-candy'", (uid,)).fetchone()
        catches, wins, fish, claimed = row
        if (action or '').lower() == 'claim':
            if claimed: return await ctx.send('🎁 You already claimed today’s Candy Trail reward. Come back after 00:00 IST!')
            if catches < 5 or wins < 3 or fish < 3: return await ctx.send(f'🧭 The Candy Trail is not complete yet: catches **{catches}/5**, battle wins **{wins}/3**, fish **{fish}/3**. Use `!candyquests` to view your tasks.')
            with db() as c:
                c.execute('UPDATE pv_candy_quests SET claimed=1 WHERE user_id=? AND day_key=? AND claimed=0', (uid, day))
                c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'rare-candy', 20) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+20", (uid,))
            return await ctx.send(f'🎉 **Candy Trail completed!** You earned {item_display("rare-candy", "20 Rare Candies")}. Use `!candy <pokemon_id> <amount>` to level up your Pokémon!')
        tasks = [("🌿 Wild Collector", catches, 5, 5, "Catch 5 Pokémon with `!catch`"), ("⚔️ Battle Trainer", wins, 3, 7, "Win 3 battles"), ("🎣 Patient Angler", fish, 3, 8, "Catch 3 fish with `!fish`")]
        total = sum(reward for _, progress, goal, reward, _ in tasks if progress >= goal)
        ready = all(progress >= goal for _, progress, goal, _reward, _desc in tasks)
        e = discord.Embed(title='🍬 The Daily Candy Trail', description=f'Three daily challenges. Complete the full trail to earn {item_display("rare-candy", "20 Rare Candies maximum per day")} for leveling up your Pokémon! Progress resets daily at **00:00 IST (India Standard Time)**.', color=discord.Color.purple())
        for name, progress, goal, reward, desc in tasks:
            status = '✅ Complete' if progress >= goal else f'**{progress}/{goal}**'
            e.add_field(name=f'{name} · {item_emoji("rare-candy")} {reward} Rare Candies', value=f'{desc}\nProgress: {status}', inline=False)
        if claimed:
            e.add_field(name='🎁 Reward status', value=f'You have already claimed today’s {item_display("rare-candy", "20 Rare Candies")}. Come back after 00:00 IST!', inline=False)
        elif ready:
            e.add_field(name='🎁 Reward ready!', value=f'Use `!candyquests claim` to collect {item_display("rare-candy", "20 Rare Candies")}.', inline=False)
        else:
            e.add_field(name='🎁 Reward', value=f'Complete all three challenges to claim {item_display("rare-candy", "20 Rare Candies")}. You have **{total}** reward candies unlocked so far, but the full trail must be completed to claim.', inline=False)
        e.set_footer(text=f'Rare Candies in inventory: {candy_row[0] if candy_row else 0} • Use !candyquests claim when complete')
        # Support claim as an argument without creating a second command.
        await ctx.send(embed=e)

    @commands.command(name='candy',description='Use Rare Candies to level up a Pokémon, up to level 300.')
    async def candy(self,ctx,pokemon_id:int,amount:int=1):
        public_box_id=pokemon_id
        if amount<1:return await ctx.send('❌ Amount must be at least 1.')
        with db() as c: pokemon_id=resolve_box_id(c,ctx.author.id,pokemon_id)
        if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not yours. Check `!box`.')
        with db() as c:
            row=c.execute('SELECT name,level FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
            inv=c.execute("SELECT amount FROM inventory WHERE user_id=? AND item='rare-candy'",(ctx.author.id,)).fetchone()
            if not row:return await ctx.send('❌ That Pokémon ID is not yours.')
            if row[1]>=300:return await ctx.send('⭐ This Pokémon is already at the maximum level (300).')
            need=min(amount,300-row[1])
            if not inv or inv[0]<need:return await ctx.send(f'You need {item_display("rare-candy", f"{need} Rare Candies")} but have **{inv[0] if inv else 0}**. Win raids to earn more.')
            newlevel=row[1]+need
            species=c.execute('SELECT dex_id,name,shiny,hp,max_hp FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
            # Inventory and level updates are committed together below; max HP is recalculated afterward.
            c.execute('UPDATE pokemon SET level=? WHERE instance_id=? AND user_id=?',(newlevel,pokemon_id,ctx.author.id))
            c.execute("UPDATE inventory SET amount=amount-? WHERE user_id=? AND item='rare-candy'",(need,ctx.author.id))
            c.execute("DELETE FROM inventory WHERE user_id=? AND item='rare-candy' AND amount<=0",(ctx.author.id,))
        with db() as c: current=c.execute('SELECT dex_id,name,hp,max_hp,shiny,iv_hp FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,ctx.author.id)).fetchone()
        try:
            species_data=await pokemon_data(current[1]); new_max=max_hp(species_data,newlevel,current[5])
            old_max=max(1,current[3]); new_hp=min(new_max,max(1,int(current[2]/old_max*new_max))) if current[2]>0 else 0
            with db() as c:c.execute('UPDATE pokemon SET max_hp=?,hp=? WHERE instance_id=? AND user_id=?',(new_max,new_hp,pokemon_id,ctx.author.id))
        except Exception:pass
        await ctx.send(f'Used {item_display("rare-candy", f"{need} Rare Candies")} on **{row[0].title()}**: Lv.{row[1]} → **Lv.{newlevel}**. Maximum level is 300.')

    @commands.command(name='daily',aliases=['d','claim'],description='Claim your daily Pokémon, Raid Passes and Rare Candies.')
    async def daily(self,ctx):
        uid=ctx.author.id
        booster_active = is_server_booster(ctx.author) if ctx.guild else False
        daily_raid_passes = 2
        daily_rare_candies = 3
        daily_booster_coins = 10000 if booster_active else 0
        now=int(time.time())
        if not POKEMON_LIST:
            return await ctx.send('⚠️ The Pokémon list is still loading. Your daily reward has not been claimed; please try again shortly.')

        # Load both reward pools before opening the write transaction. This avoids
        # holding SQLite's write lock while waiting for the external Pokémon API.
        legendary_pool=[x for x in POKEMON_LIST if x.get('name') in LEGENDARY_NAMES]
        regular_pool=[x for x in POKEMON_LIST if x.get('name') not in LEGENDARY_NAMES]
        if not regular_pool: regular_pool=list(POKEMON_LIST)
        if not legendary_pool: legendary_pool=list(POKEMON_LIST)
        try:
            regular_pick=await pokemon_data(random.choice(regular_pool)['name'])
            legendary_pick=await pokemon_data(random.choice(legendary_pool)['name'])
        except Exception:
            return await ctx.send('⚠️ Could not load your daily Pokémon right now. No reward or streak was consumed; please try again shortly.')

        try:
            with db() as c:
                # Serializes simultaneous !daily requests, including requests arriving
                # at the same time or immediately after a process restart.
                c.execute('BEGIN IMMEDIATE')
                row=c.execute('SELECT daily,daily_streak FROM players WHERE user_id=?',(uid,)).fetchone()
                if row is None:
                    c.execute('INSERT OR IGNORE INTO players(user_id) VALUES(?)',(uid,))
                    last,streak=0,0
                else:
                    last,streak=int(row[0] or 0),int(row[1] or 0)
                if last and now-last<86400:
                    remaining=max(0,86400-(now-last))
                    hours,seconds=divmod(remaining,3600)
                    minutes=seconds//60
                    c.rollback()
                    return await ctx.send(f'⏳ Your daily reward is already claimed. Come back in **{hours}h {minutes}m**.')

                streak = streak+1 if last and now-last<=172800 else 1
                legendary = (streak % 50 == 0)
                pick = legendary_pick if legendary else regular_pick
                lvl=random.randint(10,30)
                mh=max_hp(pick,lvl)
                owned, capacity = pokemon_storage_status(c, uid)
                storage_full = owned >= capacity

                # The timestamp, streak, items, coins and Pokémon are one transaction.
                c.execute('UPDATE players SET daily=?,daily_streak=?,coins=coins+? WHERE user_id=?',(now,streak,daily_booster_coins,uid))
                c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'raid-pass', ?) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+excluded.amount",(uid,daily_raid_passes))
                c.execute("INSERT INTO inventory(user_id,item,amount) VALUES(?, 'rare-candy', ?) ON CONFLICT(user_id,item) DO UPDATE SET amount=amount+excluded.amount",(uid,daily_rare_candies))
                box_id = None
                if not storage_full:
                    cur=c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp) VALUES(?,?,?,?,?,?,?)',(uid,pick['id'],pick['name'],lvl,0,mh,mh))
                    iid=cur.lastrowid
                    assign_box_id(c,uid,iid)
                    box_id=get_box_id(c,uid,iid)
                    if not c.execute('SELECT 1 FROM team WHERE user_id=?',(uid,)).fetchone():
                        c.execute('INSERT INTO team VALUES(?,?,?)',(uid,1,iid))
        except sqlite3.Error as exc:
            print(f'[DAILY CLAIM ERROR] user={uid}: {type(exc).__name__}: {exc}')
            return await ctx.send('⚠️ Your daily reward could not be saved. Nothing was claimed; please try again shortly.')

        booster_text = f'\n💜 Server Booster bonus: +{daily_booster_coins:,} VantaCoins!' if booster_active else ''
        if storage_full:
            await ctx.send(f'🎁 **Daily reward claimed!**\n{item_display("raid-pass", "Raid Passes")} +{daily_raid_passes} • {item_display("rare-candy", "Rare Candies")} +{daily_rare_candies}{booster_text}\n⚠️ No daily Pokémon was added because your storage is full ({owned}/{capacity}).\n' + pokemon_storage_full_message(owned, capacity))
        elif legendary:
            await ctx.send(f'🔥 **{streak}-day streak!** Guaranteed legendary reward: **{display_name(pick)}** Lv.{lvl} — ID `{box_id}`\n{item_display("raid-pass", "Raid Passes")} +{daily_raid_passes} • {item_display("rare-candy", "Rare Candies")} +{daily_rare_candies}{booster_text}')
        else:
            await ctx.send(f'🎁 Daily reward: **{display_name(pick)}** Lv.{lvl} — ID `{box_id}`\n{item_display("raid-pass", "Raid Passes")} +{daily_raid_passes} • {item_display("rare-candy", "Rare Candies")} +{daily_rare_candies}\n🔥 Current streak: **{streak}** days{booster_text}')
        if ctx.guild:
            pokemon_log = f'**{display_name(pick)} Lv. {lvl}**' if not storage_full else '**No Pokémon added (storage full)**'
            await send_developer_log(ctx.bot, 'coins', '🎁 Daily Reward Claimed', f'<@{uid}> received **{daily_booster_coins:,} VantaCoins**, {item_display("rare-candy", f"{daily_rare_candies} Rare Candies")}, and {item_display("raid-pass", f"{daily_raid_passes} Raid Passes")}.\n**Pokémon:** {pokemon_log}\n**Result:** Reward granted successfully.', guild=ctx.guild, user=ctx.author)

    @commands.command(name='balance',aliases=['bal','money'],description='View your VantaCoins, level and XP.')
    async def balance(self,ctx):
        coins,xp,level,_,_=get_player(ctx.author.id)
        e=discord.Embed(title=f"💰 {ctx.author.display_name}'s Trainer Balance",color=discord.Color.gold())
        e.add_field(name=f'{get_vantacoin_emoji()} VantaCoins',value=f'**{coins:,}**',inline=True)
        e.add_field(name='Trainer Level',value=f'**{level}**',inline=True)
        e.add_field(name='XP Progress',value=f'**{xp:,} / {level*100:,}**',inline=True)
        e.set_footer(text='Earn VantaCoins through item sales, fish sales and trainer-to-trainer trading.')
        await ctx.send(embed=e)

    @commands.command(name='give', description='Give VantaCoins to another player.')
    async def give_coins(self, ctx, member: discord.Member = None, amount: int = None):
        if member is None or amount is None:
            return await ctx.send('Usage: `!give @user <coins>`')
        if member.bot or member.id == ctx.author.id:
            return await ctx.send('❌ You can give coins to another human player, not yourself or a bot.')
        if amount < 1 or amount > 1_000_000_000:
            return await ctx.send('❌ Enter an amount between 1 and 1,000,000,000 VantaCoins.')
        ensure_player(ctx.author.id); ensure_player(member.id)
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                sender=c.execute('SELECT coins FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
                balance=int(sender[0]) if sender else 0
                if balance < amount:
                    c.rollback()
                    return await ctx.send(f'❌ **Not enough balance!** Your `!bal` balance is **{balance:,} {get_vantacoin_emoji()} VantaCoins**, but you tried to give **{amount:,}**.')
                c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(amount,ctx.author.id))
                c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',(amount,member.id))
                c.commit()
        except sqlite3.Error:
            return await ctx.send('❌ The transfer failed. Please try again.')
        e=discord.Embed(title='💸 VantaCoin Transfer Successful', description=f'{ctx.author.mention} gave **{amount:,} {get_vantacoin_emoji()} VantaCoins** to {member.mention}.', color=discord.Color.green())
        e.add_field(name='Sender balance',value=f'Use `!bal` to check your remaining coins.',inline=True)
        e.add_field(name='Recipient',value=f'{member.mention} received **{amount:,}** coins.',inline=True)
        await ctx.send(embed=e, allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False))
        if ctx.guild:
            await send_developer_log(ctx.bot, 'coins', '💸 VantaCoin Transfer Completed', f'{ctx.author.mention} sent **{amount:,} VantaCoins** to {member.mention}.\n**Result:** Transfer completed successfully.', guild=ctx.guild, user=ctx.author)

    @commands.command(name='bet', description='Challenge another player to a VantaCoin wager, including high-stakes mini-games.')
    async def bet(self, ctx, opponent: discord.Member, *, details: str = ''):
        """Use !bet @user <amount> or !bet @user high-stakes <amount>."""
        if ctx.guild is None:
            return await ctx.send('❌ Use `!bet` in a server.')
        if opponent.bot or opponent.id == ctx.author.id:
            return await ctx.send('❌ You must challenge another human player.')
        parts=details.split()
        high_stakes=bool(parts and parts[0].lower() in ('high-stakes','highstakes','high'))
        if high_stakes:
            if len(parts)!=2 or not parts[1].isdigit():
                return await ctx.send('Usage: `!bet @user high-stakes <amount>`')
            amount=int(parts[1])
        else:
            if len(parts)!=1 or not parts[0].isdigit():
                return await ctx.send('Usage: `!bet @user <amount>` or `!bet @user high-stakes <amount>`')
            amount=int(parts[0])
        if amount < 1:
            return await ctx.send('❌ Bet amount must be at least **1 VantaCoin**.')
        if not high_stakes and amount > 500_000:
            return await ctx.send('❌ Normal bets are limited to **500,000 VantaCoins** per player. Use `!bet @user high-stakes <amount>` for high-stakes bets.')
        if high_stakes and amount > 4_000_000_000_000_000_000:
            return await ctx.send('❌ That amount exceeds the database-safe maximum for a single stake.')
        if ctx.author.id in self.coin_bets or opponent.id in self.coin_bets:
            return await ctx.send('❌ One of you already has a pending or active coin bet.')
        ensure_player(ctx.author.id); ensure_player(opponent.id)
        with db() as c:
            rows=c.execute('SELECT user_id,coins FROM players WHERE user_id IN (?,?)',(ctx.author.id,opponent.id)).fetchall()
        balances={int(uid):int(coins) for uid,coins in rows}
        if balances.get(ctx.author.id,0)<amount:
            return await ctx.send(f'❌ You only have **{balances.get(ctx.author.id,0):,} {get_vantacoin_emoji()} VantaCoins**.')
        if balances.get(opponent.id,0)<amount:
            return await ctx.send(f'❌ {opponent.mention} only has **{balances.get(opponent.id,0):,} {get_vantacoin_emoji()} VantaCoins**, not enough to match that bet.')

        self.coin_bets[ctx.author.id]=opponent.id
        self.coin_bets[opponent.id]=ctx.author.id
        settled=False
        chosen_mode=None
        mode_view=TimedView(timeout=60,timeout_text='⏰ Bet challenge expired. No coins were taken.')
        async def cleanup():
            self.coin_bets.pop(ctx.author.id,None); self.coin_bets.pop(opponent.id,None)
        async def mode_timeout():
            await cleanup(); await TimedView.on_timeout(mode_view)
        mode_view.on_timeout=mode_timeout

        async def begin_challenge(mode):
            nonlocal chosen_mode
            chosen_mode=mode
            challenge=TimedView(timeout=60,timeout_text='⏰ Bet challenge expired. No coins were taken.')
            accept=discord.ui.Button(label='Accept Bet',style=discord.ButtonStyle.success,emoji='🤝')
            decline=discord.ui.Button(label='Decline',style=discord.ButtonStyle.danger,emoji='✖️')
            challenge.add_item(accept); challenge.add_item(decline)
            async def challenge_timeout():
                await cleanup(); await TimedView.on_timeout(challenge)
            challenge.on_timeout=challenge_timeout
            async def challenge_on_error(interaction, error, item):
                print(f'[BET VIEW ERROR] user={getattr(interaction.user, "id", "unknown")} item={getattr(item, "label", type(item).__name__)} error={error!r}')
                try:
                    if not interaction.response.is_done():
                        await interaction.response.send_message(
                            '❌ The bet button hit an error. Please tell a bot developer and check the bot console.',
                            ephemeral=True
                        )
                except Exception:
                    pass
            challenge.on_error = challenge_on_error
            async def accept_cb(interaction):
                nonlocal settled
                if interaction.user.id != opponent.id:
                    return await interaction.response.send_message('Only the challenged player can accept this bet.', ephemeral=True)
                if settled:
                    return await interaction.response.send_message('This bet has already been settled.', ephemeral=True)
                # Acknowledge the click immediately; Discord otherwise reports “application did not respond”.
                try:
                    await interaction.response.defer(thinking=False)
                except Exception as exc:
                    print(f'[BET ACCEPT] Could not acknowledge interaction: {exc!r}')
                    return
                settled = True
                # Debit both stakes atomically once the challenge is accepted.
                try:
                    with db() as c:
                        c.execute('BEGIN IMMEDIATE')
                        rows = c.execute('SELECT user_id,coins FROM players WHERE user_id IN (?,?)',
                                         (ctx.author.id, opponent.id)).fetchall()
                        now_bal = {int(uid): int(coins) for uid, coins in rows}
                        if now_bal.get(ctx.author.id, 0) < amount or now_bal.get(opponent.id, 0) < amount:
                            c.rollback()
                            await cleanup()
                            challenge.stop()
                            return await challenge.message.edit(content='❌ Bet cancelled: one player no longer has enough coins. No coins were taken.', embed=None, view=None)
                        c.execute('UPDATE players SET coins=coins-? WHERE user_id IN (?,?)',
                                  (amount, ctx.author.id, opponent.id))
                        c.commit()
                except Exception as exc:
                    print(f'[HIGH-STAKES BET] Stake debit failed: {exc!r}')
                    await cleanup()
                    challenge.stop()
                    try:
                        await challenge.message.edit(content='❌ The bet could not start because of a database error. No game was started; contact a bot developer.', embed=None, view=None)
                    except Exception:
                        pass
                    return
                await cleanup()
                challenge.stop()

                async def settle_game(score_a, score_b, outcome):
                    pot = amount * 2
                    with db() as c:
                        c.execute('BEGIN IMMEDIATE')
                        if score_a == score_b:
                            c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',
                                      (amount, ctx.author.id))
                            c.execute('UPDATE players SET coins=coins+? WHERE user_id=?',
                                      (amount, opponent.id))
                            winner_id = None
                            fee = payout = 0
                        else:
                            winner_id = ctx.author.id if score_a > score_b else opponent.id
                            fee = (pot * 5) // 100 if high_stakes else 0
                            payout = pot - fee
                            c.execute('UPDATE players SET coins=coins+? WHERE user_id=?', (payout, winner_id))
                        winner_row = c.execute('SELECT coins FROM players WHERE user_id=?',
                                               (winner_id,)).fetchone() if winner_id else None
                        winner_balance = int(winner_row[0]) if winner_row else 0
                        c.commit()
                    # The global Showdown event counts completed games, never stake size.
                    try:
                        pv_record_activity(ctx.author.id, 'bet_play', 1, ctx.guild.id if ctx.guild else None)
                        pv_record_activity(opponent.id, 'bet_play', 1, ctx.guild.id if ctx.guild else None)
                        if winner_id is not None:
                            pv_record_activity(winner_id, 'bet_win', 1, ctx.guild.id if ctx.guild else None)
                    except Exception as exc:
                        print(f'[BET EVENT PROGRESS] Could not record completed bet: {exc!r}')
                    e = discord.Embed(
                        title=f'🎰 High-Stakes {mode.title()} Bet Complete' if high_stakes else '🪙 VantaCoin Head-to-Head Bet',
                        color=discord.Color.gold())
                    if winner_id is None:
                        e.description = f'{outcome}\n\n🤝 **Tie!** Both players get their **{amount:,}** stake back. No fee was charged.'
                    else:
                        fee_text = ' after the 5% pot fee' if high_stakes else ''
                        e.description = (f'{outcome}\n\n🏆 <@{winner_id}> wins **{payout:,} {get_vantacoin_emoji()} VantaCoins**{fee_text}.\n'
                                        f'💰 Total pot: **{pot:,}** · Bot fee: **{fee:,}** · Winner payout: **{payout:,}**.')
                        e.add_field(name='Winner Balance', value=f'**{winner_balance:,} {get_vantacoin_emoji()} VantaCoins**')
                    if high_stakes:
                        e.set_footer(text='Stakes are debited after acceptance. High-stakes games charge 5% of the pot after a winner is determined.')
                    else:
                        e.set_footer(text='Stakes are debited after acceptance. Ties refund both stakes.')
                    try:
                        await challenge.message.edit(content=None, embed=e, view=None)
                    except Exception:
                        await ctx.send(embed=e)

                if mode == 'roulette':
                    # Each player gets their own private picker; neither can see the other's selection.
                    choices = {}
                    roulette_view = TimedView(timeout=120, timeout_text='⏰ Roulette selection expired. Stakes were refunded.')
                    async def refund_roulette():
                        with db() as c:
                            c.execute('UPDATE players SET coins=coins+? WHERE user_id IN (?,?)',
                                      (amount, ctx.author.id, opponent.id))
                        await ctx.send('⏰ Roulette selection expired; both stakes have been refunded.')
                    async def roulette_timeout():
                        if len(choices) < 2:
                            await refund_roulette()
                        await TimedView.on_timeout(roulette_view)
                    roulette_view.on_timeout = roulette_timeout

                    async def maybe_spin():
                        if len(choices) != 2:
                            return
                        roulette_view.stop()
                        number = random.randint(0, 36)
                        reds = {1,3,5,7,9,12,14,16,18,19,21,23,25,27,30,32,34,36}
                        color = 'green' if number == 0 else ('red' if number in reds else 'black')
                        parity = 'zero' if number == 0 else ('even' if number % 2 == 0 else 'odd')
                        def wins(choice):
                            kind, value = choice
                            return ((kind == 'number' and number == value) or
                                    (kind == 'color' and color == value) or
                                    (kind == 'parity' and parity == value))
                        a_win, b_win = wins(choices[ctx.author.id]), wins(choices[opponent.id])
                        outcome = (f'**Ball landed on {number} — {color.upper()}**\n\n'
                                   f'{ctx.author.mention}: **{"WIN" if a_win else "LOSE"}**\n'
                                   f'{opponent.mention}: **{"WIN" if b_win else "LOSE"}**')
                        await settle_game(2 if a_win and not b_win else 1 if not a_win and b_win else 0,
                                          2 if b_win and not a_win else 1 if not b_win and a_win else 0,
                                          outcome)

                    class RoulettePicker(discord.ui.View):
                        def __init__(self, player_id):
                            super().__init__(timeout=120)
                            self.player_id = player_id
                            for label, kind, value, emoji in [
                                ('Odd', 'parity', 'odd', '🔢'), ('Even', 'parity', 'even', '🔢'),
                                ('Red', 'color', 'red', '🔴'), ('Black', 'color', 'black', '⚫')]:
                                b = discord.ui.Button(label=label, style=discord.ButtonStyle.primary, emoji=emoji)
                                async def cb(interaction, k=kind, v=value, lab=label):
                                    await self.record(interaction, (k, v), lab)
                                b.callback = cb
                                self.add_item(b)
                            for low, high in ((0, 18), (19, 36)):
                                sel = discord.ui.Select(
                                    placeholder=f'Exact number {low}–{high}',
                                    options=[discord.SelectOption(label=str(n), value=str(n)) for n in range(low, high + 1)])
                                async def number_cb(interaction, menu=sel):
                                    n = int(menu.values[0])
                                    await self.record(interaction, ('number', n), f'Number {n}')
                                sel.callback = number_cb
                                self.add_item(sel)
                        async def record(self, interaction, choice, label):
                            if interaction.user.id != self.player_id:
                                return await interaction.response.send_message('This is not your roulette picker.', ephemeral=True)
                            if self.player_id in choices:
                                return await interaction.response.send_message('You already chose your roulette bet.', ephemeral=True)
                            choices[self.player_id] = choice
                            await interaction.response.edit_message(content=f'✅ Your private roulette choice is **{label}**. Your opponent cannot see it.', view=None)
                            try:
                                await roulette_view.message.edit(embed=roulette_embed(), view=roulette_view)
                            except (discord.HTTPException, AttributeError):
                                pass
                            await maybe_spin()

                    def roulette_embed():
                        e = discord.Embed(title='🎡 Roulette', description='Each player picks privately. Your opponent cannot see your selection.', color=discord.Color.dark_teal())
                        e.add_field(name='Players ready', value=f'🎯 {len(choices)}/2 selections received', inline=False)
                        e.set_footer(text='0 is green • red/black and odd/even bets pay when matched')
                        return e
                    for player in (ctx.author, opponent):
                        b = discord.ui.Button(label=f'{player.display_name} — Choose privately', style=discord.ButtonStyle.success, emoji='🎯')
                        async def open_picker(interaction, p=player):
                            if interaction.user.id != p.id:
                                return await interaction.response.send_message('That private picker belongs to the other player.', ephemeral=True)
                            if p.id in choices:
                                return await interaction.response.send_message('You have already made your choice.', ephemeral=True)
                            await interaction.response.send_message('🎡 **Choose your roulette bet privately:**', view=RoulettePicker(p.id), ephemeral=True)
                        b.callback = open_picker
                        roulette_view.add_item(b)
                    roulette_view.message = await challenge.message.edit(content=None, embed=roulette_embed(), view=roulette_view)
                    return

                if mode == 'blackjack':
                    suits = ['♠️', '♥️', '♦️', '♣️']
                    ranks = ['A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K']
                    deck = [(rank, suit) for suit in suits for rank in ranks]
                    random.shuffle(deck)
                    hands = {ctx.author.id: [deck.pop(), deck.pop()],
                             opponent.id: [deck.pop(), deck.pop()]}
                    stands = set()
                    active_id = ctx.author.id
                    player_names = {ctx.author.id: ctx.author.display_name, opponent.id: opponent.display_name}

                    def card_value(card):
                        rank = card[0]
                        return 11 if rank == 'A' else 10 if rank in ('J', 'Q', 'K') else int(rank)
                    def hand_total(hand):
                        total = sum(card_value(card) for card in hand)
                        aces = sum(1 for card in hand if card[0] == 'A')
                        while total > 21 and aces:
                            total -= 10
                            aces -= 1
                        return total
                    def cards_text(hand):
                        return '　'.join(f'〔{rank}{suit}〕' for rank, suit in hand)
                    def public_blackjack_embed(final=False):
                        e = discord.Embed(title='🃏 Blackjack · Head to Head',
                                          description='Take turns drawing cards. Your hand is private; your opponent only sees card backs.',
                                          color=discord.Color.dark_purple())
                        for player in (ctx.author, opponent):
                            hand = hands[player.id]
                            if final:
                                shown = cards_text(hand)
                                value = f'{shown}\n**Total: {hand_total(hand)}**'
                            else:
                                shown = '　'.join('🂠' for _ in hand)
                                status = ' · STAND' if player.id in stands else ''
                                value = f'{shown}\n**{len(hand)} cards**{status}'
                            e.add_field(name=f'{player.display_name}’s hand', value=value, inline=False)
                        if not final:
                            e.add_field(name='Turn', value=f'🎯 **{player_names[active_id]}** — use Hit or Stand', inline=False)
                        e.set_footer(text='Aces count as 1 or 11 • Closest to 21 wins')
                        return e
                    def private_hand_embed(player_id, note='Your cards are only visible to you.'):
                        e = discord.Embed(title='🃏 Your Blackjack Hand',
                                          description=f'{cards_text(hands[player_id])}\n\n**Total: {hand_total(hands[player_id])}**\n{note}',
                                          color=discord.Color.purple())
                        e.set_footer(text='Keep this hand private from your opponent.')
                        return e

                    blackjack_view = TimedView(timeout=180, timeout_text='⏰ Blackjack timed out. Stakes were refunded.')
                    async def refund_blackjack():
                        with db() as c:
                            c.execute('UPDATE players SET coins=coins+? WHERE user_id IN (?,?)',
                                      (amount, ctx.author.id, opponent.id))
                        await ctx.send('⏰ Blackjack timed out; both stakes have been refunded.')
                    async def blackjack_timeout():
                        if len(stands) < 2:
                            await refund_blackjack()
                        await TimedView.on_timeout(blackjack_view)
                    blackjack_view.on_timeout = blackjack_timeout

                    async def update_blackjack(interaction=None, note=None):
                        nonlocal active_id
                        if hand_total(hands[active_id]) >= 21:
                            stands.add(active_id)
                        if active_id in stands:
                            other = opponent.id if active_id == ctx.author.id else ctx.author.id
                            if other not in stands:
                                active_id = other
                        if len(stands) == 2:
                            blackjack_view.stop()
                            ta, tb = hand_total(hands[ctx.author.id]), hand_total(hands[opponent.id])
                            outcome = (f'{ctx.author.mention}: {cards_text(hands[ctx.author.id])} — **{ta}**\n'
                                       f'{opponent.mention}: {cards_text(hands[opponent.id])} — **{tb}**')
                            sa, sb = (-1 if ta > 21 else ta), (-1 if tb > 21 else tb)
                            # Show both hands only after the game is finished.
                            await blackjack_view.message.edit(embed=public_blackjack_embed(final=True), view=None, content=None)
                            await settle_game(sa, sb, outcome)
                            return
                        for item in blackjack_view.children:
                            item.disabled = False
                        await blackjack_view.message.edit(embed=public_blackjack_embed(), view=blackjack_view, content=None)
                        if interaction and not interaction.response.is_done():
                            await interaction.response.send_message(embed=private_hand_embed(interaction.user.id, note or 'Your move has been recorded.'), ephemeral=True)

                    hit = discord.ui.Button(label='Hit', style=discord.ButtonStyle.success, emoji='🃏')
                    stand = discord.ui.Button(label='Stand', style=discord.ButtonStyle.secondary, emoji='✋')
                    async def hit_cb(interaction):
                        nonlocal active_id
                        if interaction.user.id != active_id:
                            return await interaction.response.send_message('It is not your turn.', ephemeral=True)
                        if active_id in stands:
                            return await interaction.response.send_message('You have already stood.', ephemeral=True)
                        drawing_player_id = active_id
                        hands[drawing_player_id].append(deck.pop() if deck else (random.choice(ranks), random.choice(suits)))
                        await interaction.response.defer()
                        await update_blackjack(interaction, 'You drew a card.')
                        # Send a fresh DM after every Hit so the player sees the newly drawn card.
                        player = ctx.guild.get_member(drawing_player_id) if ctx.guild else None
                        if player is None:
                            player = ctx.author if drawing_player_id == ctx.author.id else opponent
                        try:
                            await player.send(embed=private_hand_embed(drawing_player_id, '🃏 New card drawn. This is your updated hand.'))
                        except (discord.Forbidden, discord.HTTPException):
                            pass
                    async def stand_cb(interaction):
                        nonlocal active_id
                        if interaction.user.id != active_id:
                            return await interaction.response.send_message('It is not your turn.', ephemeral=True)
                        stands.add(active_id)
                        await interaction.response.defer()
                        await update_blackjack(interaction, 'You stood.')
                    hit.callback = hit_cb
                    stand.callback = stand_cb
                    blackjack_view.add_item(hit)
                    blackjack_view.add_item(stand)
                    blackjack_view.message = await challenge.message.edit(content=None, embed=public_blackjack_embed(), view=blackjack_view)
                    # Initial hands are delivered privately via DM; button responses also show each player's hand ephemerally.
                    for player in (ctx.author, opponent):
                        try:
                            await player.send(embed=private_hand_embed(player.id, 'The game has started. Use the buttons in the server when it is your turn.'))
                        except (discord.Forbidden, discord.HTTPException):
                            pass
                    return

                # Roll mode remains a quick simultaneous roll.
                score_a = random.randint(1, 100)
                score_b = random.randint(1, 100)
                outcome = f'🎲 Roll results: {ctx.author.mention} rolled **{score_a}**; {opponent.mention} rolled **{score_b}**.'
                await settle_game(score_a, score_b, outcome)
            async def decline_cb(interaction):
                nonlocal settled
                if interaction.user.id != opponent.id:
                    return await interaction.response.send_message(
                        'Only the challenged player can decline this bet.', ephemeral=True
                    )
                if settled:
                    return await interaction.response.send_message(
                        'This bet has already been settled.', ephemeral=True
                    )
                # Acknowledge first so Discord never shows “Application did not respond”
                # while the challenge is being cleaned up.
                settled = True
                try:
                    await interaction.response.defer(thinking=False)
                    await cleanup()
                    challenge.stop()
                    if challenge.message is not None:
                        await challenge.message.edit(
                            content='❌ Bet declined. No coins were taken.',
                            embed=None, view=None
                        )
                except Exception as exc:
                    print(f'[BET DECLINE] Could not complete decline interaction: {exc!r}')
                    try:
                        if challenge.message is not None:
                            await challenge.message.edit(
                                content='❌ Bet declined. No coins were taken.',
                                embed=None, view=None
                            )
                    except Exception as edit_exc:
                        print(f'[BET DECLINE] Could not update challenge message: {edit_exc!r}')
            accept.callback=accept_cb; decline.callback=decline_cb
            fee_rule = '\nThe winner receives 95% of the pot and the bot takes 5%. Ties refund both stakes.' if high_stakes else ''
            challenge.message = await ctx.send(
                f'🎰 **{"High-Stakes " if high_stakes else ""}VantaCoin Bet!**\n'
                f'{ctx.author.mention} challenges {opponent.mention} to **{mode.title()}** for **{amount:,} {get_vantacoin_emoji()} VantaCoins each**.\n'
                f'The pot is **{amount*2:,}**.{fee_rule}\n'
                f'{opponent.mention}, accept or decline within 60 seconds.',
                view=challenge, allowed_mentions=discord.AllowedMentions(users=True))

        if high_stakes:
            for label,mode,emoji in [('Roll','roll','🎲'),('Roulette','roulette','🎡'),('Blackjack','blackjack','🃏')]:
                button=discord.ui.Button(label=label,style=discord.ButtonStyle.primary,emoji=emoji)
                async def mode_cb(interaction, selected=mode):
                    if interaction.user.id!=ctx.author.id:
                        return await interaction.response.send_message('Only the player who started the bet can choose the game mode.',ephemeral=True)
                    if settled: return await interaction.response.send_message('This bet has already been settled.',ephemeral=True)
                    await interaction.response.defer()
                    mode_view.stop()
                    try:
                        await mode_view.message.edit(content=f'✅ Selected **{selected.title()}**. Sending the challenge to {opponent.mention}…', view=None)
                    except Exception:
                        pass
                    try:
                        await begin_challenge(selected)
                    except Exception as exc:
                        print(f'[HIGH-STAKES BET] Could not create {selected} challenge: {exc!r}')
                        await cleanup()
                        try:
                            await ctx.send('❌ The high-stakes challenge could not be created. No coins were taken. Please try again; check the bot console for the error.')
                        except Exception:
                            pass
                button.callback=mode_cb; mode_view.add_item(button)
            mode_view.message = await ctx.send(f'🎰 {ctx.author.mention}, which high-stakes game do you want to play against {opponent.mention}?',view=mode_view)
        else:
            await begin_challenge('roll')

    async def dev_confirmation(self, ctx, title, description, action):
        # Developer confirmations do not expire; avoid stale timeout messages after a completed action.
        view=TimedView(timeout=None, timeout_text='')
        yes=discord.ui.Button(label='Confirm',style=discord.ButtonStyle.success,emoji='✅')
        no=discord.ui.Button(label='Cancel',style=discord.ButtonStyle.danger,emoji='❌')
        async def yes_cb(interaction):
            if interaction.user.id != ctx.author.id:
                return await interaction.response.send_message('Only the dev who started this action can confirm it.',ephemeral=True)
            await interaction.response.defer()
            for button in view.children:
                button.disabled = True
            try:
                result=action()
                if asyncio.iscoroutine(result):
                    result = await result
                message=f'✅ {result}'
            except Exception as exc:
                message=f'❌ Action failed: `{type(exc).__name__}: {exc}`'
            await interaction.message.edit(content=message,embed=None,view=view)
        async def no_cb(interaction):
            if interaction.user.id != ctx.author.id:
                return await interaction.response.send_message('Only the dev who started this action can cancel it.',ephemeral=True)
            await interaction.response.defer()
            for button in view.children:
                button.disabled = True
            await interaction.message.edit(content='❎ Action cancelled.',embed=None,view=view)
        yes.callback=yes_cb; no.callback=no_cb; view.add_item(yes); view.add_item(no)
        view.message=await ctx.send(embed=discord.Embed(title=title,description=description,color=discord.Color.orange()),view=view)

    @commands.command(name='banbot')
    async def ban_user(self, ctx, member: discord.Member, *, reason: str = 'Violation of game rules'):
        """Ban a user from using PokéVanta commands (not a Discord server ban)."""
        if not self.is_dev(ctx):
            return await ctx.send('❌ This command is restricted to the bot developers.')
        if member.bot:
            return await ctx.send('❌ You cannot bot-ban another bot account with this command.')
        if member.id in OWNER_IDS:
            return await ctx.send('❌ You cannot bot-ban a configured developer.')
        reason = reason.strip()[:500] or 'Violation of game rules'
        # Ask the developer to explicitly confirm before applying the persistent bot ban.
        def apply_ban():
            with db() as c:
                c.execute(
                    'INSERT INTO bot_bans(user_id, reason, banned_by, banned_at) VALUES(?,?,?,?) '
                    'ON CONFLICT(user_id) DO UPDATE SET reason=excluded.reason, banned_by=excluded.banned_by, banned_at=excluded.banned_at',
                    (member.id, reason, ctx.author.id, int(time.time()))
                )
            return f'{member.mention} is now banned from using PokéVanta commands. Reason: **{discord.utils.escape_markdown(reason)}**'
        e = discord.Embed(
            title='⚠️ Confirm PokéVanta Ban',
            description=(f'Are you sure you want to ban {member.mention} from using PokéVanta commands?\n\n'
                         f'**Reason:** {discord.utils.escape_markdown(reason)}\n\n'
                         'This does **not** ban them from the Discord server.'),
            color=discord.Color.orange()
        )
        e.set_thumbnail(url=member.display_avatar.url)
        await self.dev_confirmation(ctx, e.title, e.description, apply_ban)

    @commands.command(name='unbanbot')
    async def unban_user(self, ctx, user_id: int):
        """Remove a PokéVanta bot ban."""
        if not self.is_dev(ctx):
            return await ctx.send('❌ This command is restricted to the bot developers.')
        with db() as c:
            cur = c.execute('DELETE FROM bot_bans WHERE user_id=?', (user_id,))
        if cur.rowcount:
            await ctx.send(f'✅ Removed the PokéVanta bot ban for user ID `{user_id}`.')
        else:
            await ctx.send(f'ℹ️ User ID `{user_id}` is not bot-banned.')

    @commands.command(name='ban')
    async def developer_server_ban(self, ctx, member: discord.Member, *, reason: str = 'Violation of server rules'):
        """Ban a member from this Discord server, with explicit confirmation."""
        if not await self.require_permission(ctx, 'ban_members', 'Ban Members'): return
        if member.bot or member.id in OWNER_IDS:
            return await ctx.send('❌ You cannot server-ban a bot or configured developer.')
        if not await self._moderation_precheck(ctx, member, 'ban_members', 'Ban Members', 'ban'):
            return
        reason = reason.strip()[:500] or 'Violation of server rules'
        safe_reason = discord.utils.escape_markdown(reason)
        async def apply_server_ban():
            await ctx.guild.ban(member, reason=f'{reason} | Requested by developer {ctx.author} ({ctx.author.id})', delete_message_seconds=0)
            return f'{member} was **banned from this Discord server**. Reason: **{safe_reason}**'
        embed = discord.Embed(title='⚠️ Confirm Discord Server Ban', description=f'Ban {member.mention} from this server?\n\n**Reason:** {safe_reason}\n\nThis is a Discord server ban, separate from `!banbot`.', color=discord.Color.red())
        embed.set_thumbnail(url=member.display_avatar.url)
        await self.dev_confirmation(ctx, embed.title, embed.description, apply_server_ban)

    @commands.command(name='unban')
    async def developer_server_unban(self, ctx, user_id: int):
        """Unban a member from this Discord server, with explicit confirmation."""
        if not await self.require_permission(ctx, 'ban_members', 'Ban Members'): return
        if ctx.guild is None:
            return await ctx.send('❌ Use this command in the server where the ban should be removed.')
        try:
            ban_entry = await ctx.guild.fetch_ban(discord.Object(id=user_id))
            user_label = f'{ban_entry.user} (`{user_id}`)'
        except discord.NotFound:
            return await ctx.send(f'ℹ️ User ID `{user_id}` is not banned from this server.')
        except discord.Forbidden:
            return await ctx.send('❌ I need the Ban Members permission to check server bans.')
        async def apply_server_unban():
            await ctx.guild.unban(discord.Object(id=user_id), reason=f'Removed by PokéVanta developer {ctx.author} ({ctx.author.id})')
            return f'**{user_label}** was unbanned from this Discord server.'
        await self.dev_confirmation(ctx, 'Confirm Discord Server Unban', f'Are you sure you want to unban **{user_label}** from this server? This does not remove a `!banbot` restriction.', apply_server_unban)

    # Carl-bot-inspired utilities: public commands do not require moderation permissions.
    @commands.command(name='roll')
    async def utility_roll(self, ctx, sides: int = 100):
        """Roll a random integer from 1 to the requested number of sides."""
        if sides < 2 or sides > 1_000_000:
            return await ctx.send('❌ Choose a number of sides between 2 and 1,000,000.')
        await ctx.send(f'🎲 {ctx.author.mention} rolled **{random.randint(1, sides)}** (1–{sides}).')

    @commands.command(name='choose', aliases=['pick'])
    async def utility_choose(self, ctx, *, options: str = ''):
        """Choose randomly from comma-separated options."""
        choices = [x.strip() for x in re.split(r',|\s+\bor\b\s+', options, flags=re.I) if x.strip()]
        if len(choices) < 2:
            return await ctx.send('Usage: `!choose option 1, option 2, option 3` (or `!pick ...`).')
        if len(choices) > 50:
            return await ctx.send('❌ Please provide no more than 50 choices.')
        await ctx.send(f'🎯 **I choose:** {discord.utils.escape_mentions(random.choice(choices))}')

    @commands.command(name='speak', description='Send an announcement message or attached media to a chosen channel.')
    async def speak(self, ctx, channel: discord.TextChannel, *, message: str = ''):
        """Post text and/or attached images, GIFs, or videos in another channel."""
        if not await self.require_permission(ctx, 'manage_messages', 'Manage Messages'):
            return
        if channel.guild.id != ctx.guild.id:
            return await ctx.send('❌ Please choose a text channel in this server.')

        attachments = list(ctx.message.attachments)
        if not message.strip() and not attachments:
            return await ctx.send(
                'Usage: `!speak #channel <message>` — you can also attach a photo, GIF, or video to the command.'
            )
        if len(attachments) > 10:
            return await ctx.send('❌ Discord allows at most 10 attachments in one message.')

        # Check the bot can actually post in the destination before attempting the send.
        me = ctx.guild.me
        perms = channel.permissions_for(me) if me else None
        if not perms or not perms.send_messages:
            return await ctx.send(f'❌ I do not have **Send Messages** permission in {channel.mention}.')
        if attachments and not perms.attach_files:
            return await ctx.send(f'❌ I need **Attach Files** permission in {channel.mention} to send that media.')

        files = []
        try:
            for attachment in attachments:
                files.append(await attachment.to_file())
            clean_message = message.strip()
            image_url = None
            urls = re.findall(r'https?://\S+', clean_message)
            for raw_url in urls:
                candidate = raw_url.rstrip('.,)>')
                if candidate.lower().split('?', 1)[0].endswith(('.gif','.png','.jpg','.jpeg','.webp')):
                    image_url = image_url or candidate
                    clean_message = clean_message.replace(raw_url, '').strip()
                elif not image_url:
                    try:
                        timeout = aiohttp.ClientTimeout(total=6)
                        async with aiohttp.ClientSession(timeout=timeout, headers={'User-Agent':'Mozilla/5.0'}) as session:
                            async with session.get(candidate, allow_redirects=True) as response:
                                if response.status == 200:
                                    html = await response.text(errors='ignore')
                                    for pattern in (r'<meta[^>]+property=["\']og:video(?:\:url)?["\'][^>]+content=["\']([^"\']+)', r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:video(?:\:url)?["\']', r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)'):
                                        match = re.search(pattern, html, re.I)
                                        if match and match.group(1).startswith('http'):
                                            image_url = match.group(1).replace('&amp;','&'); break
                    except Exception:
                        pass
                    clean_message = clean_message.replace(raw_url, '').strip()
            announcement = discord.Embed(
                title='📢 Announcement',
                description=clean_message[:4000] if clean_message else None,
                color=discord.Color.blurple(),
                timestamp=discord.utils.utcnow(),
            )
            announcement.set_footer(text=f'Announced by {ctx.author.display_name}', icon_url=ctx.author.display_avatar.url)
            image_attachment = next((a for a in attachments if (a.content_type or '').startswith('image/') or a.filename.lower().endswith(('.gif','.png','.jpg','.jpeg','.webp'))), None)
            if image_attachment:
                announcement.set_image(url=f'attachment://{image_attachment.filename}')
            elif image_url:
                announcement.set_image(url=image_url)
            await channel.send(embed=announcement, files=files or None)
        except discord.Forbidden:
            return await ctx.send(f'❌ Discord denied my access to {channel.mention}. Check my channel permissions.')
        except discord.HTTPException as exc:
            return await ctx.send(f'❌ I could not post that announcement. The media may be too large or invalid. ({exc})')
        finally:
            for file in files:
                try:
                    file.close()
                except Exception:
                    pass

        try:
            await ctx.message.add_reaction('✅')
        except discord.HTTPException:
            pass

    @commands.command(name='poll')
    async def utility_poll(self, ctx, *, question: str):
        """Create a simple yes/no reaction poll."""
        if len(question) > 1800:
            return await ctx.send('❌ Keep the poll question under 1,800 characters.')
        embed = discord.Embed(title='📊 Poll', description=question, color=discord.Color.blurple())
        embed.set_footer(text=f'Poll created by {ctx.author.display_name}')
        msg = await ctx.send(embed=embed)
        for emoji in ('👍', '👎'):
            try:
                await msg.add_reaction(emoji)
            except discord.HTTPException:
                break

    # Moderation commands: pre-check bot permissions and role hierarchy, then report
    # Discord's actual error instead of masking every Forbidden response.
    async def _moderation_precheck(self, ctx, member, permission, label, action):
        if ctx.guild is None:
            await ctx.send(f"❌ Use {action} in a Discord server.")
            return False
        me = ctx.guild.me
        if me is None:
            await ctx.send("❌ I couldn't resolve my bot member in this server. Re-invite the bot or check its server membership.")
            return False
        if not getattr(me.guild_permissions, permission, False):
            await ctx.send(f"❌ I need the **{label}** server permission. Enable it for my bot role in Server Settings → Roles.")
            return False
        if member.id == ctx.guild.owner_id:
            await ctx.send("❌ Discord does not allow this action against the server owner.")
            return False
        if member.id == me.id:
            await ctx.send("❌ I can't apply this moderation action to myself.")
            return False
        if member.top_role >= me.top_role:
            await ctx.send(
                f"❌ I can't {action} {member.mention} because their highest role "
                f"(**{discord.utils.escape_markdown(member.top_role.name)}**) is equal to or above my highest role "
                f"(**{discord.utils.escape_markdown(me.top_role.name)}**). Move my bot role above their highest role."
            )
            return False
        return True

    @commands.command(name='mute', aliases=['to', 'timeout'])
    async def developer_timeout(self, ctx, member: discord.Member, duration: str = '10m', *, reason: str = 'No reason provided'):
        if not await self.require_permission(ctx, 'moderate_members', 'Moderate Members'):
            return
        if member.bot or member.id in OWNER_IDS:
            return await ctx.send('❌ You cannot timeout a bot or configured developer.')

        # Accept compact and written units: 30s, 10m, 2h, 1d, "30 seconds", etc.
        match = re.fullmatch(r'\s*(\d+)\s*(seconds?|secs?|s|minutes?|mins?|m|hours?|hrs?|h|days?|d)\s*', duration.lower())
        if not match:
            return await ctx.send('❌ Invalid duration. Use seconds, minutes, hours, or days (examples: `30s`, `10m`, `2h`, `1d`).')
        amount = int(match.group(1))
        unit = match.group(2)
        unit_seconds = 1 if unit.startswith(('s', 'sec')) else 60 if unit.startswith(('m', 'min')) else 3600 if unit.startswith(('h', 'hr')) else 86400
        duration_seconds = amount * unit_seconds
        if duration_seconds < 1 or duration_seconds > 28 * 86400:
            return await ctx.send('❌ Timeout duration must be greater than 0 and no longer than 28 days.')

        if not await self._moderation_precheck(ctx, member, 'moderate_members', 'Moderate Members', 'timeout'):
            return
        try:
            from datetime import timedelta
            await member.timeout(discord.utils.utcnow() + timedelta(seconds=duration_seconds),
                                 reason=f'{reason[:400]} | Requested by {ctx.author} ({ctx.author.id})')
            if duration_seconds % 86400 == 0:
                shown_duration = f'{duration_seconds // 86400} day(s)'
            elif duration_seconds % 3600 == 0:
                shown_duration = f'{duration_seconds // 3600} hour(s)'
            elif duration_seconds % 60 == 0:
                shown_duration = f'{duration_seconds // 60} minute(s)'
            else:
                shown_duration = f'{duration_seconds} second(s)'
            await ctx.send(f'🔇 Timed out {member.mention} for **{shown_duration}**. Reason: {discord.utils.escape_markdown(reason)[:500]}')
        except discord.Forbidden as exc:
            await ctx.send(f'❌ Discord denied the timeout (403 Forbidden). Check **Moderate Members**, bot role position, and whether the target has Administrator. Details: `{str(exc)[:250] or "Discord returned Forbidden"}`')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Timeout failed (HTTP {getattr(exc, "status", "?")}, code {getattr(exc, "code", "?")}): `{str(exc)[:300]}`')

    @commands.command(name='unmute', aliases=['untimeout', 'unto'])
    async def developer_untimeout(self, ctx, member: discord.Member, *, reason: str = 'Timeout removed by developer'):
        if not await self.require_permission(ctx, 'moderate_members', 'Moderate Members'):
            return
        if not await self._moderation_precheck(ctx, member, 'moderate_members', 'Moderate Members', 'remove the timeout from'):
            return
        try:
            await member.timeout(None, reason=f'{reason[:400]} | Requested by {ctx.author} ({ctx.author.id})')
            await ctx.send(f'🔊 Removed timeout for {member.mention}.')
        except discord.Forbidden as exc:
            await ctx.send(f'❌ Discord denied removing the timeout (403 Forbidden). Check **Moderate Members** and bot role position. Details: `{str(exc)[:250] or "Discord returned Forbidden"}`')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Could not remove timeout (HTTP {getattr(exc, "status", "?")}, code {getattr(exc, "code", "?")}): `{str(exc)[:300]}`')

    @commands.command(name='kick')
    async def developer_kick(self, ctx, member: discord.Member, *, reason: str = 'No reason provided'):
        if not await self.require_permission(ctx, 'kick_members', 'Kick Members'):
            return
        if member.bot or member.id in OWNER_IDS:
            return await ctx.send('❌ You cannot kick a bot or configured developer.')
        if not await self._moderation_precheck(ctx, member, 'kick_members', 'Kick Members', 'kick'):
            return
        try:
            await member.kick(reason=f'{reason[:400]} | Requested by {ctx.author} ({ctx.author.id})')
            await ctx.send(f'👢 Kicked **{discord.utils.escape_markdown(str(member))}**. Reason: {discord.utils.escape_markdown(reason)[:500]}')
        except discord.Forbidden as exc:
            await ctx.send(f'❌ Discord denied the kick (403 Forbidden). Check **Kick Members**, bot role position, and target permissions. Details: `{str(exc)[:250] or "Discord returned Forbidden"}`')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Kick failed (HTTP {getattr(exc, "status", "?")}, code {getattr(exc, "code", "?")}): `{str(exc)[:300]}`')

    @commands.command(name='clear', aliases=['purge', 'prune'])
    async def developer_clear(self, ctx, amount: int = 10):
        if not await self.require_permission(ctx, 'manage_messages', 'Manage Messages'): return
        if not 1 <= amount <= 100:
            return await ctx.send('❌ Choose an amount from 1 to 100.')
        try:
            deleted = await ctx.channel.purge(limit=amount + 1)
            notice = await ctx.send(f'🧹 Deleted **{max(0, len(deleted)-1)}** message(s).')
            await notice.delete(delay=4)
        except discord.Forbidden:
            await ctx.send('❌ I need Manage Messages permission to clear messages.')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Clear failed: `{exc}`')

    @commands.command(name='slowmode')
    async def developer_slowmode(self, ctx, seconds: int = 0):
        if not await self.require_permission(ctx, 'manage_channels', 'Manage Channels'): return
        if not 0 <= seconds <= 21600:
            return await ctx.send('❌ Slowmode must be from 0 to 21,600 seconds.')
        try:
            await ctx.channel.edit(slowmode_delay=seconds, reason=f'Set by PokéVanta developer {ctx.author} ({ctx.author.id})')
            await ctx.send(f'🐢 Slowmode set to **{seconds} second(s)**.')
        except discord.Forbidden:
            await ctx.send('❌ I need Manage Channels permission to set slowmode.')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Slowmode failed: `{exc}`')

    @commands.command(name='lock')
    async def developer_lock(self, ctx):
        if not await self.require_permission(ctx, 'manage_channels', 'Manage Channels'): return
        if not isinstance(ctx.channel, discord.TextChannel):
            return await ctx.send('❌ This command works in a server text channel.')
        try:
            overwrite = ctx.channel.overwrites_for(ctx.guild.default_role)
            overwrite.send_messages = False
            await ctx.channel.set_permissions(ctx.guild.default_role, overwrite=overwrite, reason=f'Locked by developer {ctx.author} ({ctx.author.id})')
            await ctx.send('🔒 Locked the channel.', allowed_mentions=discord.AllowedMentions.none())
        except discord.Forbidden:
            await ctx.send('❌ I need Manage Channels permission to lock this channel.')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Lock failed: `{exc}`')

    @commands.command(name='unlock')
    async def developer_unlock(self, ctx):
        if not await self.require_permission(ctx, 'manage_channels', 'Manage Channels'): return
        if not isinstance(ctx.channel, discord.TextChannel):
            return await ctx.send('❌ This command works in a server text channel.')
        try:
            overwrite = ctx.channel.overwrites_for(ctx.guild.default_role)
            overwrite.send_messages = None
            await ctx.channel.set_permissions(ctx.guild.default_role, overwrite=overwrite, reason=f'Unlocked by developer {ctx.author} ({ctx.author.id})')
            await ctx.send('🔓 Unlocked the channel.')
        except discord.Forbidden:
            await ctx.send('❌ I need Manage Channels permission to unlock this channel.')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Unlock failed: `{exc}`')

    @commands.command(name='serverinfo', aliases=['server'])
    async def utility_serverinfo(self, ctx):
        if not ctx.guild:
            return await ctx.send('This command is available in a server.')
        g = ctx.guild
        e = discord.Embed(title=f'ℹ️ {g.name}', color=discord.Color.blurple(), description=f'**Server ID:** `{g.id}`\n**Owner:** {g.owner.mention if g.owner else "Unknown"}\n**Members:** {g.member_count}\n**Text/voice channels:** {len(g.channels)}\n**Roles:** {len(g.roles)}\n**Created:** <t:{int(g.created_at.timestamp())}:D>')
        if g.icon:
            e.set_thumbnail(url=g.icon.url)
        await ctx.send(embed=e)

    @commands.command(name='userinfo', aliases=['user'])
    async def utility_userinfo(self, ctx, member: Optional[discord.Member] = None):
        member = member or ctx.author
        e = discord.Embed(title=f'👤 {member}', color=discord.Color.blurple())
        e.set_thumbnail(url=member.display_avatar.url)
        e.add_field(name='User ID', value=f'`{member.id}`', inline=True)
        e.add_field(name='Account created', value=f'<t:{int(member.created_at.timestamp())}:D>', inline=True)
        if member.joined_at:
            e.add_field(name='Joined server', value=f'<t:{int(member.joined_at.timestamp())}:D>', inline=True)
        await ctx.send(embed=e)

    def is_dev(self, ctx):
        return ctx.author.id in OWNER_IDS

    async def require_permission(self, ctx, permission, label):
        """Require the caller's own server permission; bot developers get no bypass."""
        if ctx.guild and (ctx.author.guild_permissions.administrator or getattr(ctx.author.guild_permissions, permission, False)):
            return True
        await ctx.send(f'❌ You need **{label}** permission in this server to use this command. Bot-developer status does not bypass server permissions.')
        return False

    @commands.command(name='coinsadd',aliases=['addcoins'])
    async def coinsadd(self,ctx,member:discord.Member,amount:int):
        if not self.is_dev(ctx): return await ctx.send('🔒 Developer access denied. Configure your Discord user ID in OWNER_IDS / DISCORD_OWNER_IDS, then restart the bot.')
        if amount <= 0 or amount > 1_000_000_000: return await ctx.send('❌ Amount must be between 1 and 1,000,000,000 VantaCoins.')
        def action():
            add_progress(member.id,coins=amount)
            return f'Added **{amount:,} {get_vantacoin_emoji()} VantaCoins** to {member.mention}. New balance: **{get_player(member.id)[0]:,} {get_vantacoin_emoji()} VantaCoins**.'
        await self.dev_confirmation(ctx,'Confirm coin addition',f'Add **{amount:,} {get_vantacoin_emoji()} VantaCoins** to {member.mention}?',action)

    @commands.command(name='removecoins',aliases=['takecoins'])
    async def removecoins(self,ctx,member:discord.Member,amount:int):
        if not self.is_dev(ctx): return await ctx.send('🔒 Developer access denied. Configure your Discord user ID in OWNER_IDS / DISCORD_OWNER_IDS, then restart the bot.')
        if amount <= 0 or amount > 1_000_000_000: return await ctx.send('❌ Amount must be between 1 and 1,000,000,000 VantaCoins.')
        def action():
            old=get_player(member.id)[0]; new=max(0,old-amount)
            with db() as c: c.execute('UPDATE players SET coins=? WHERE user_id=?',(new,member.id))
            return f'Removed **{old-new:,} {get_vantacoin_emoji()} VantaCoins** from {member.mention}. New balance: **{new:,} {get_vantacoin_emoji()} VantaCoins**.'
        await self.dev_confirmation(ctx,'Confirm coin removal',f'Remove up to **{amount:,} {get_vantacoin_emoji()} VantaCoins** from {member.mention}?',action)

    @commands.command(name='removepokemon',aliases=['removepoke'])
    async def removepokemon(self,ctx,member:discord.Member,pokemon_id:int):
        if not self.is_dev(ctx): return await ctx.send('🔒 Developer access denied. Configure your Discord user ID in OWNER_IDS / DISCORD_OWNER_IDS, then restart the bot.')
        public_box_id=pokemon_id
        with db() as c: pokemon_id=resolve_box_id(c,member.id,pokemon_id)
        if pokemon_id is None:return await ctx.send('❌ That Pokémon ID is not in that trainer’s box.')
        with db() as c: row=c.execute('SELECT instance_id,name,shiny,level,radiant FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,member.id)).fetchone()
        if not row: return await ctx.send('❌ That Pokémon ID does not belong to that user.')
        def action():
            with db() as c:
                c.execute('DELETE FROM team WHERE instance_id=?',(pokemon_id,))
                c.execute('DELETE FROM pokemon WHERE instance_id=? AND user_id=?',(pokemon_id,member.id))
                compact_box_ids(c, member.id)
            return f'Removed **{row[1].title()}** Lv. {row[3]} (ID `{public_box_id}`) from {member.mention}. Their remaining box IDs have been reordered.'
        variant = RADIANT_EMOJI + ' Radiant ' if len(row) > 4 and row[4] else ('✨ Shiny ' if row[2] else '')
        await self.dev_confirmation(ctx,'Confirm Pokémon removal',f'Remove **{variant}{row[1].title()}** (ID `{public_box_id}`) from {member.mention}?',action)

    @commands.command(name='setupitememojis')
    @commands.guild_only()
    @commands.has_guild_permissions(manage_emojis_and_stickers=True)
    async def setupitememojis(self, ctx):
        """Install the current shop-item sprite emojis, resuming safely after partial runs."""
        if not self.is_dev(ctx):
            return await ctx.send('❌ This setup command is restricted to configured bot developers.')
        items = list(SHOP_ITEMS.values())
        # Inventory-only items also get uploaded sprites so !inv matches !shop.
        sprite_only_items = [
            ('rare-candy', 'Rare Candy', 0, 'Inventory item sprite', 'rcandy'),
            ('raid-pass', 'Raid Pass', 0, 'Inventory item sprite', 'raidpass'),
        ]
        items.extend(sprite_only_items)
        status = await ctx.send(f'🖼️ Preparing item sprites: {len(items)} shop and inventory items found. Checking existing emojis and available slots…')

        saved = {}
        try:
            with open(ITEM_EMOJI_FILE, 'r', encoding='utf-8') as f:
                old = json.load(f)
                if isinstance(old, dict):
                    saved.update({str(k):v for k,v in old.items() if not str(k).endswith('-berry')})
        except (OSError, ValueError, TypeError):
            pass

        # Discard stale custom-emoji mappings whose emoji was deleted from every
        # server the bot can access. This lets !setupitememojis recreate deleted sprites.
        available_emoji_ids = {
            str(emoji.id)
            for source_guild in self.bot.guilds
            for emoji in source_guild.emojis
        }
        for item_key, markup in list(saved.items()):
            match = re.search(r':(\d{15,})>', str(markup))
            if match and match.group(1) not in available_emoji_ids:
                saved.pop(item_key, None)

        # Reuse item emojis from ANY server this bot belongs to, instead of
        # trying to upload a duplicate into the server where the command ran.
        # Discord custom emoji markup (str(emoji)) stores both the name and ID.
        globally_found = {}
        for source_guild in self.bot.guilds:
            for source_emoji in source_guild.emojis:
                for item_key, *_rest in items:
                    expected_name = 'item_' + re.sub(r'[^a-z0-9_]', '_', item_key.lower())
                    accepted_names = {expected_name}
                    if item_key == 'pokemon-storage':
                        accepted_names.update({'pokemon_storage','pokemonstorage','pokemon_storage_upgrade','pokemonstorageupgrade','storage_upgrade','pokemon_storage_item'})
                    elif item_key == 'raid-pass':
                        accepted_names.update({'raid_pass','raidpass','item_raidpass','item_raid_pass'})
                    elif item_key == 'rare-candy':
                        accepted_names.update({'rare_candy','rarecandy','item_rarecandy'})
                    if source_emoji.name in accepted_names and item_key not in globally_found:
                        globally_found[item_key] = str(source_emoji)
        for item_key, emoji_markup in globally_found.items():
            saved[item_key] = emoji_markup
            ITEM_EMOJI[item_key] = emoji_markup
            SHOP_ITEM_EMOJI[item_key] = emoji_markup

        # Some game-specific item names do not have their own PokeAPI sprite.
        # Use a related official item sprite as a fallback rather than leaving
        # the item without an emoji. Every shop key still gets its own emoji name.
        fallback_by_item = {
            'fast-tm': 'tm-normal',
            'charged-tm': 'tm-normal',
            'elite-charged-tm': 'tm-normal',
            'pixie-plate': 'flame-plate',
            'heavy-duty-boots': 'boots',
            'safety-goggles': 'wide-lens',
            'wise-glasses': 'wise-glasses',
            'choice-specs': 'choice-specs',
            'assault-vest': 'assault-vest',
        }
        fallback_by_group = {
            'potion': 'potion',
            'tm': 'tm-normal',
            'held': 'leftovers',
        }

        async def download_special_pogo_sprite(key):
            """Fetch the real Pokémon GO storage-upgrade or raid-pass sprite.

            Use MediaWiki's Special:FilePath redirect first (the old code used
            guessed file titles and often received an HTML file page instead of
            an image), then query the source wiki API as a fallback.
            """
            if key == 'pokemon-storage':
                # Serebii's direct PNG is an established image URL linked from its
                # Pokémon GO item list; use it before wiki file APIs that may 403.
                direct_urls = [
                    'https://www.serebii.net/pokemongo/items/storageupgrade.png',
                    'https://pokemongo.fandom.com/wiki/Special:FilePath/Pok%C3%A9mon_Storage_Upgrade.png',
                    'https://pokemongo.fandom.com/wiki/Special:FilePath/Pokemon_Storage_Upgrade.png',
                    'https://archives.bulbagarden.net/wiki/Special:FilePath/GO_Storage_Upgrade.png',
                ]
                titles = [
                    'File:Pokémon Storage Upgrade.png',
                    'File:Pokemon Storage Upgrade.png',
                    'File:GO Storage Upgrade.png',
                    'File:Storage Upgrade.png',
                ]
                search_terms = ['Pokémon Storage Upgrade', 'Pokemon Storage Upgrade', 'GO Storage Upgrade']
                api_sources = ['https://pokemongo.fandom.com/api.php', 'https://archives.bulbagarden.net/w/api.php']
            else:
                # Serebii's direct PNG is linked from its Pokémon GO item list.
                direct_urls = [
                    'https://www.serebii.net/pokemongo/items/raidpass.png',
                    'https://archives.bulbagarden.net/wiki/Special:FilePath/GO_Raid_Pass.png',
                    'https://pokemongo.fandom.com/wiki/Special:FilePath/Raid_Pass.png',
                    'https://pokemongo.fandom.com/wiki/Special:FilePath/GO_Raid_Pass.png',
                ]
                titles = ['File:GO Raid Pass.png', 'File:Raid Pass.png', 'File:Purple Raid Pass.png']
                search_terms = ['GO Raid Pass', 'Raid Pass']
                api_sources = ['https://archives.bulbagarden.net/w/api.php', 'https://pokemongo.fandom.com/api.php']

            timeout = aiohttp.ClientTimeout(total=25)
            headers = {
                'User-Agent': 'Mozilla/5.0 (compatible; PokeVantaBot/1.0; Discord item sprite setup)',
                'Accept': 'image/png,image/*;q=0.9,*/*;q=0.8',
                'Referer': 'https://www.serebii.net/pokemongo/items.shtml',
            }
            last_error = 'original Pokémon GO sprite not found in the image archives'
            async with aiohttp.ClientSession(timeout=timeout, headers=headers) as session:
                # Direct file redirects return the raw image, unlike file-page HTML.
                for url in direct_urls:
                    try:
                        async with session.get(url, allow_redirects=True) as response:
                            if response.status != 200:
                                last_error = f'file URL HTTP {response.status}'
                                continue
                            data = await response.read()
                            if data.startswith(b'\x89PNG\r\n\x1a\n') and len(data) <= 256 * 1024:
                                return data, str(response.url).rsplit('/', 1)[-1]
                            last_error = 'downloaded file was not a PNG under Discord’s 256 KB emoji limit'
                    except (aiohttp.ClientError, asyncio.TimeoutError) as exc:
                        last_error = f'{type(exc).__name__} while fetching direct file URL'

                # Ask MediaWiki for the actual file URL instead of assuming a page title exists.
                for api_url in api_sources:
                    for title in titles:
                        try:
                            params = {'action':'query', 'titles':title, 'prop':'imageinfo', 'iiprop':'url', 'format':'json'}
                            async with session.get(api_url, params=params) as response:
                                if response.status != 200:
                                    last_error = f'file API HTTP {response.status}'
                                    continue
                                payload = await response.json(content_type=None)
                            pages = payload.get('query', {}).get('pages', {})
                            image_url = next((info.get('url') for page in pages.values() for info in page.get('imageinfo', []) if info.get('url')), None)
                            if not image_url:
                                continue
                            async with session.get(image_url, allow_redirects=True) as response:
                                if response.status != 200:
                                    last_error = f'image download HTTP {response.status}'
                                    continue
                                data = await response.read()
                            if data.startswith(b'\x89PNG\r\n\x1a\n') and len(data) <= 256 * 1024:
                                return data, title
                            last_error = 'source image is not a PNG under Discord’s 256 KB emoji limit'
                        except (aiohttp.ClientError, asyncio.TimeoutError, ValueError) as exc:
                            last_error = f'{type(exc).__name__} while querying file API'
                    # Use search only as a final fallback; constrain matches to relevant names.
                    for search_term in search_terms:
                        try:
                            params = {'action':'query','generator':'search','gsrsearch':search_term,'gsrnamespace':6,'gsrlimit':20,'prop':'imageinfo','iiprop':'url','format':'json'}
                            async with session.get(api_url, params=params) as response:
                                if response.status != 200:
                                    continue
                                payload = await response.json(content_type=None)
                            pages = payload.get('query', {}).get('pages', {})
                            for page in pages.values():
                                title_found = str(page.get('title',''))
                                lowered = title_found.lower()
                                if key == 'pokemon-storage' and not ('storage' in lowered and ('upgrade' in lowered or 'pokemon' in lowered)):
                                    continue
                                if key == 'raid-pass' and not ('raid' in lowered and 'pass' in lowered):
                                    continue
                                image_url = next((info.get('url') for info in page.get('imageinfo', []) if info.get('url')), None)
                                if not image_url:
                                    continue
                                async with session.get(image_url, allow_redirects=True) as response:
                                    if response.status != 200:
                                        continue
                                    data = await response.read()
                                if data.startswith(b'\x89PNG\r\n\x1a\n') and len(data) <= 256 * 1024:
                                    return data, title_found
                        except (aiohttp.ClientError, asyncio.TimeoutError, ValueError) as exc:
                            last_error = f'{type(exc).__name__} while searching archive'
            raise RuntimeError(last_error)

        async def download_png(key):
            candidates = [key]
            if key in {'pokemon-storage', 'raid-pass'}:
                return await download_special_pogo_sprite(key)
            if key in fallback_by_item:
                candidates.append(fallback_by_item[key])
            if key in {'max-potion', 'full-restore'}:
                # These have their own official sprites; never substitute Potion art.
                pass
            elif key in {'potion', 'super-potion', 'hyper-potion'}:
                candidates.append(fallback_by_group['potion'])
            elif 'tm' in key:
                candidates.append(fallback_by_group['tm'])
            else:
                candidates.append(fallback_by_group['held'])
            # Final known-good generic item art keeps a missing upstream sprite
            # from leaving a shop item without an image.
            candidates.append('leftovers')
            # Keep order but remove duplicates.
            candidates = list(dict.fromkeys(candidates))
            last_error = 'sprite not found'
            for candidate in candidates:
                url = f'https://raw.githubusercontent.com/PokeAPI/sprites/master/sprites/items/{candidate}.png'
                for attempt in range(3):
                    try:
                        timeout = aiohttp.ClientTimeout(total=20)
                        async with aiohttp.ClientSession(timeout=timeout) as session:
                            async with session.get(url) as response:
                                if response.status == 404:
                                    last_error = f'{candidate}: HTTP 404'
                                    break
                                if response.status != 200:
                                    last_error = f'{candidate}: HTTP {response.status}'
                                    await asyncio.sleep(0.7 * (attempt + 1))
                                    continue
                                data = await response.read()
                                if not data.startswith(b'\x89PNG\r\n\x1a\n'):
                                    last_error = f'{candidate}: response was not PNG'
                                    break
                                if len(data) > 256 * 1024:
                                    last_error = f'{candidate}: sprite exceeds Discord 256 KB limit'
                                    break
                                return data, candidate
                    except (aiohttp.ClientError, asyncio.TimeoutError) as exc:
                        last_error = f'{candidate}: {type(exc).__name__}'
                        await asyncio.sleep(0.7 * (attempt + 1))
            raise RuntimeError(last_error)

        created = reused = failed = 0
        failures = []
        total = len(items)
        for index, (key, label, cost, desc, shortform) in enumerate(items, start=1):
            emoji_name = 'item_' + re.sub(r'[^a-z0-9_]', '_', key.lower())
            # Prefer an emoji already present in any server shared with the bot.
            # This allows the same item sprite to be used across the bot's servers.
            existing_markup = saved.get(key)
            existing_here = discord.utils.get(ctx.guild.emojis, name=emoji_name)
            if existing_here:
                saved[key] = str(existing_here)
                ITEM_EMOJI[key] = str(existing_here)
                SHOP_ITEM_EMOJI[key] = str(existing_here)
                reused += 1
            elif existing_markup:
                ITEM_EMOJI[key] = existing_markup
                SHOP_ITEM_EMOJI[key] = existing_markup
                reused += 1
            else:
                try:
                    image_bytes, source_key = await download_png(key)
                    # Retry transient Discord API failures (rate limits / server errors).
                    # Permanent errors such as a full emoji slot limit are reported clearly.
                    emoji = None
                    for upload_attempt in range(5):
                        try:
                            emoji = await ctx.guild.create_custom_emoji(
                                name=emoji_name,
                                image=image_bytes,
                                reason=f'PokéVanta item sprite: {label}'
                            )
                            break
                        except discord.HTTPException as upload_exc:
                            status_code = getattr(upload_exc, "status", None)
                            error_code = getattr(upload_exc, "code", None)
                            retry_after = getattr(upload_exc, "retry_after", None)
                            transient = (
                                status_code == 429
                                or (status_code is not None and status_code >= 500)
                                or error_code in (0, 50035)
                            )
                            if upload_attempt >= 4 or not transient:
                                if error_code == 30008:
                                    raise RuntimeError(
                                        "Discord emoji slots are full; remove unused emojis or boost the server for more slots"
                                    ) from upload_exc
                                raise
                            wait_seconds = float(retry_after or (2 ** upload_attempt))
                            await asyncio.sleep(min(max(wait_seconds, 1.0), 30.0))
                    if emoji is None:
                        raise RuntimeError("Discord upload did not return an emoji after retries")
                    saved[key] = str(emoji)
                    created += 1
                    # Persist after each successful upload so a disconnect/restart
                    # does not lose mappings and the command can safely be rerun.
                    with open(ITEM_EMOJI_FILE, 'w', encoding='utf-8') as f:
                        json.dump(saved, f, ensure_ascii=False, indent=2)
                    ITEM_EMOJI[key] = str(emoji)
                    SHOP_ITEM_EMOJI[key] = str(emoji)
                except Exception as exc:
                    failed += 1
                    failures.append(f'{key}: {type(exc).__name__}: {str(exc)[:110]}')
            if index % 5 == 0 or index == total:
                try:
                    await status.edit(content=f'🖼️ Item sprite setup: **{index}/{total}** checked • created {created} • already present {reused} • failed {failed}')
                except discord.HTTPException:
                    pass
            # Respect Discord's per-route rate limits and avoid hammering the sprite host.
            await asyncio.sleep(0.8)

        try:
            with open(ITEM_EMOJI_FILE, 'w', encoding='utf-8') as f:
                json.dump(saved, f, ensure_ascii=False, indent=2)
            ITEM_EMOJI.update(saved)
            SHOP_ITEM_EMOJI.update(saved)
        except OSError as exc:
            failures.append(f'Could not save item_emojis.json: {exc}')

        summary = (
            '**PokéVanta Item Sprite Setup**\n'
            f'**Item sprites checked:** {total}/{total}\n'
            f'**Created now:** {created}\n'
            f'**Already present/reused:** {reused}\n'
            f'**Mapped items:** {sum(1 for key, *_ in items if key in saved)}/{total}\n'
            f'**Failed this run:** {failed}\n'
            f'**Emoji slots:** {len(ctx.guild.emojis)}/{getattr(ctx.guild, "emoji_limit", "unknown")} used'
        )
        if failures:
            summary += (
                '\n\n**Items to retry**\n'
                + '\n'.join('• ' + x for x in failures[:15])
                + '\n\nTemporary Discord upload errors are retried. Emoji-slot limits and missing permissions cannot be bypassed; fix those and rerun `!setupitememojis` to resume.'
            )
            if len(failures) > 15:
                summary += f'\n…and {len(failures) - 15} more. Run `!setupitememojis` again after fixing the listed issue.'
        elif sum(1 for key, *_ in items if key in saved) == total:
            summary += f'\n\n✅ All {total} item keys now have saved emoji mappings. Run `!setupitememojis` again to reuse them without duplicate uploads.'
        await status.edit(content=summary[:2000])

    @commands.command(name='setupvantacoin')
    @commands.guild_only()
    @commands.has_guild_permissions(manage_emojis_and_stickers=True)
    async def setupvantacoin(self, ctx):
        """Install or reuse the VantaCoin currency emoji without touching item sprites."""
        if not self.is_dev(ctx):
            return await ctx.send('❌ This setup command is restricted to configured bot developers.')
        status = await ctx.send('🪙 Installing the VantaCoin sprite…')
        emoji_name = 'vantacoin'
        existing = discord.utils.get(ctx.guild.emojis, name=emoji_name)
        if existing:
            emoji = str(existing)
            result = 'VantaCoin sprite was already installed; saved mapping refreshed.'
        else:
            try:
                image_bytes = base64.b64decode(VANTACOIN_SPRITE_B64, validate=True)
                if not image_bytes.startswith(b'\x89PNG\r\n\x1a\n'):
                    raise ValueError('embedded VantaCoin data is not a PNG')
                if len(image_bytes) > 256 * 1024:
                    raise ValueError(f'VantaCoin PNG is {len(image_bytes)} bytes; reduce it below 256 KB')
                created = await asyncio.wait_for(
                    ctx.guild.create_custom_emoji(
                        name=emoji_name,
                        image=image_bytes,
                        reason='PokéVanta VantaCoin currency sprite'
                    ),
                    timeout=60.0
                )
                emoji = str(created)
                result = 'VantaCoin sprite installed successfully.'
            except asyncio.TimeoutError:
                return await status.edit(content='⏱️ VantaCoin upload timed out before Discord confirmed creation. The sprite may not be installed. Check the bot console/network connection to Discord, then run `!setupvantacoin` again; the command checks for an existing `vantacoin` emoji first to avoid creating duplicates.')
            except discord.Forbidden:
                return await status.edit(content='❌ I need **Manage Expressions** permission and an available custom emoji slot to install VantaCoin.')
            except Exception as exc:
                return await status.edit(content=f'❌ VantaCoin sprite setup failed: {type(exc).__name__}: {str(exc)[:180]}')
        try:
            with open(VANTACOIN_EMOJI_FILE, 'w', encoding='utf-8') as f:
                json.dump({'emoji': emoji}, f, ensure_ascii=False, indent=2)
        except OSError as exc:
            return await status.edit(content=f'⚠️ Sprite uploaded, but I could not save its mapping: {exc}')
        await status.edit(content=f'✅ {result}\\nPreview: {emoji} **VantaCoins**\\nExisting Pokémon item sprites were not changed.')

    @commands.command(name='leaderboard',aliases=['lb','top'],description='Show richest trainers.')
    async def leaderboard(self,ctx,category:str='coins'):
        category=(category or 'coins').lower().strip()
        if category in ('coin','money','richest'): category='coins'
        if category in ('lvl','levels','xp'): category='level'
        if category not in ('coins','level'):
            return await ctx.send('❌ Choose a leaderboard: `!lb vantacoin` or `!lb level`.')
        order='coins DESC, level DESC, user_id ASC' if category=='coins' else 'level DESC, coins DESC, user_id ASC'
        with db() as c:r=c.execute(f'SELECT user_id,coins,level FROM players ORDER BY {order} LIMIT 10').fetchall()
        metric='coins' if category=='coins' else 'level'
        embed=discord.Embed(title=(f'{get_vantacoin_emoji()} VantaCoin Leaderboard' if category=='coins' else '⭐ Level Leaderboard'),description=(f'Top trainers ranked by VantaCoins.' if category=='coins' else 'Top trainers ranked by level.'),color=discord.Color.gold() if category=='coins' else discord.Color.blue())
        if not r:
            embed.description='No trainers are ranked yet. Use `!hunt` and `!daily` to get started.'
        else:
            medals={1:'🥇',2:'🥈',3:'🥉'}
            lines=[]
            for i,(uid,coins,level) in enumerate(r,1):
                member=ctx.guild.get_member(uid) if ctx.guild else None
                shown=f'{member.mention} ({discord.utils.escape_markdown(member.display_name)})' if member else f'<@{uid}>'
                score=f'{get_vantacoin_emoji()} **{coins:,} VantaCoins**' if category=='coins' else f'⭐ **Level {level}**'
                secondary=f'⭐ Lv. {level}' if category=='coins' else f'{get_vantacoin_emoji()} {coins:,} VantaCoins'
                lines.append(f'{medals.get(i, f"**{i}.**")} {shown}  ·  {score}  ·  {secondary}')
            embed.description='\n'.join(lines)
        embed.set_footer(text=f'Top {len(r)} trainers • Ranked by {category}')
        await ctx.send(embed=embed)

    @commands.command(name='trade')
    async def trade(self, ctx, target: discord.Member = None):
        if target is None or target.bot or target.id == ctx.author.id:
            return await ctx.send('Usage: `!trade @user` — choose another human player.')
        if ctx.author.id in TRADE_BY_USER or target.id in TRADE_BY_USER:
            return await ctx.send('❌ One of you is already in an active trade.')
        ensure_player(ctx.author.id); ensure_player(target.id)
        tid = f'{ctx.channel.id}:{ctx.author.id}:{target.id}:{time.time_ns()}'
        trade = {'id':tid,'starter':ctx.author.id,'target':target.id,'channel':ctx.channel,'guild':ctx.guild,
                 'offer':{'pokemon':[],'coins':0},'target_offer':{'pokemon':[],'coins':0},
                 'accepted':False,'confirmed':set(),'message':None,'bot':ctx.bot}
        # Keep one canonical offer key per participant.
        trade['offers'] = {ctx.author.id:trade['offer'], target.id:trade['target_offer']}
        ACTIVE_TRADES[tid]=trade; TRADE_BY_USER[ctx.author.id]=tid; TRADE_BY_USER[target.id]=tid
        trade['message'] = await ctx.send(f'{target.mention}, {ctx.author.mention} wants to trade with you.', embed=await trade_embed(trade), view=TradeView(tid))

    @commands.command(name='tradeadd', aliases=['ta'])
    async def tradeadd(self, ctx, *args):
        trade = ACTIVE_TRADES.get(TRADE_BY_USER.get(ctx.author.id))
        if not trade or not trade['accepted']:
            return await ctx.send('❌ You need an accepted active trade first. Use `!trade @user`.')
        if not args: return await ctx.send('Usage: `!ta <pokemon_id> [id ...]`, `!ta vantacoin <amount>`, or `!ta c <amount>`.')
        offer=trade['offers'][ctx.author.id]
        if args[0].lower() in ('coin','coins','c'):
            if len(args)!=2 or not args[1].isdigit() or int(args[1])<1: return await ctx.send('Usage: `!ta vantacoin <positive amount>`')
            amount=int(args[1]); balance=get_player(ctx.author.id)[0]
            if offer['coins']+amount>balance: return await ctx.send(f'❌ You only have {balance:,} {get_vantacoin_emoji()} VantaCoins and already offered {offer["coins"]:,}.')
            offer['coins']+=amount
        else:
            try: ids=[int(x) for x in args]
            except ValueError: return await ctx.send('Use Pokémon instance IDs, or `!ta vantacoin <amount>`.')
            if len(ids)!=len(set(ids)): return await ctx.send('❌ Do not repeat Pokémon IDs.')
            translated=[]
            with db() as c:
                for box_id in ids:
                    pid=resolve_box_id(c,ctx.author.id,box_id)
                    if pid is None: return await ctx.send(f'❌ Pokémon ID `{box_id}` is not in your box.')
                    if pid in offer['pokemon']: return await ctx.send(f'❌ Pokémon ID `{box_id}` is already offered.')
                    translated.append(pid)
            offer['pokemon'].extend(translated)
        trade['confirmed'].clear(); await refresh_trade(trade)
        await ctx.send('✅ Offer updated. Both players must confirm again after any change.')

    @commands.command(name='traderemove', aliases=['tr'])
    async def traderemove(self, ctx, *args):
        # Check for !tr @user BEFORE looking up an active trade; otherwise
        # users who are not trading yet are incorrectly told no trade is active.
        if args and ctx.message.mentions and args[0].startswith('<@'):
            target = ctx.message.mentions[0]
            if ctx.author.id in TRADE_BY_USER:
                return await ctx.send('❌ You are already in an active trade.')
            return await ctx.invoke(self.trade, target=target)
        trade=ACTIVE_TRADES.get(TRADE_BY_USER.get(ctx.author.id))
        if not trade: return await ctx.send('❌ You do not have an active trade.')
        if not args: return await ctx.send('Usage: `!tr @user` to start a trade, `!tr <pokemon_id> [id ...]`, `!tr c <amount>`, `!tr confirm`, `!tr accept`, `!tr cancel`, or `!tr decline`.')
        action=args[0].lower()
        if action == 'confirm':
            return await ctx.invoke(self.tradeconfirm)
        if action == 'accept':
            if trade.get('accepted'):
                return await ctx.send('✅ This trade is already accepted. Use `!tr confirm` to confirm the offer.')
            if ctx.author.id != trade['target']:
                return await ctx.send('Only the invited player can accept this trade.')
            trade['accepted'] = True
            try:
                await trade['message'].edit(
                    content=f'**Trade accepted** — {ctx.author.mention} accepted the trade.',
                    embed=await trade_embed(trade),
                    view=None,
                )
            except (discord.HTTPException, AttributeError):
                await refresh_trade(trade)
            return await ctx.send('🤝 Trade accepted! Add Pokémon/VantaCoins with `!ta` and confirm with `!tr confirm`.')
        if action == 'cancel':
            await end_trade(trade, f'🚫 Trade cancelled by <@{ctx.author.id}>. No Pokémon or VantaCoins were transferred.')
            return
        if action == 'decline':
            if trade.get('accepted'):
                return await ctx.send('This trade has already been accepted. Either participant can use `!tr cancel` or `!cancel` to cancel it.')
            if ctx.author.id != trade['target']:
                return await ctx.send('Only the invited player can decline this trade. The initiator can use `!tr cancel`.')
            await end_trade(trade, '👋 Trade invitation declined.')
            return
        if not trade['accepted']:
            return await ctx.send('❌ Accept the trade first with `!tr accept` or the Accept trade button.')
        offer=trade['offers'][ctx.author.id]
        if args[0].lower() in ('coin','coins','c'):
            if len(args)!=2 or not args[1].isdigit() or int(args[1])<1: return await ctx.send('Usage: `!tr c <positive amount>`')
            amount=int(args[1])
            if amount>offer['coins']: return await ctx.send(f'❌ You only offered {offer["coins"]:,} coins.')
            offer['coins']-=amount
        else:
            try: box_ids=[int(x) for x in args]
            except ValueError: return await ctx.send('Use offered Pokémon IDs or `!tr c <amount>`.')
            translated={}
            with db() as c:
                for box_id in box_ids:
                    pid=resolve_box_id(c,ctx.author.id,box_id)
                    if pid is not None: translated[box_id]=pid
            missing=[box_id for box_id in box_ids if translated.get(box_id) not in offer['pokemon']]
            if missing: return await ctx.send('❌ Not in your offer: '+', '.join(map(str,missing)))
            ids=set(translated[box_id] for box_id in box_ids)
            offer['pokemon']=[pid for pid in offer['pokemon'] if pid not in ids]
        trade['confirmed'].clear(); await refresh_trade(trade)
        await ctx.send('✅ Offer updated. Both players must confirm again after any change.')

    @commands.command(name='tradeconfirm', aliases=['tradeaccept', 'trconfirm'])
    async def tradeconfirm(self, ctx):
        await self._do_tradeconfirm(ctx)

    async def _do_tradeconfirm(self, ctx):
        trade=ACTIVE_TRADES.get(TRADE_BY_USER.get(ctx.author.id))
        if not trade or not trade['accepted']: return await ctx.send('❌ You need an accepted active trade first.')
        trade['confirmed'].add(ctx.author.id)
        if len(trade['confirmed'])<2:
            try:
                await trade['message'].edit(
                    content=f'**Trade confirmed** — {ctx.author.mention} confirmed their offer. Waiting for the other player.',
                    embed=await trade_embed(trade),
                    view=None,
                )
            except (discord.HTTPException, AttributeError):
                await refresh_trade(trade)
            return await ctx.send('✅ Your confirmation is recorded. Waiting for the other player.')
        # Validate and transfer in a single SQLite transaction; no partial trades.
        try:
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                for uid, offer in trade['offers'].items():
                    bal=c.execute('SELECT coins FROM players WHERE user_id=?',(uid,)).fetchone()
                    if not bal or bal[0] < offer['coins']: raise ValueError(f'<@{uid}> no longer has enough coins.')
                    for pid in offer['pokemon']:
                        if not c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=?',(pid,uid)).fetchone():
                            raise ValueError(f'Pokémon ID {pid} is no longer owned by <@{uid}>.')
                a,b=trade['starter'],trade['target']; oa,ob=trade['offers'][a],trade['offers'][b]
                for receiving_uid, outgoing_offer, incoming_offer in ((a,oa,ob),(b,ob,oa)):
                    owned_count, storage_capacity = pokemon_storage_status(c, receiving_uid)
                    incoming_normal = 0
                    for incoming_pid in incoming_offer['pokemon']:
                        variant=c.execute('SELECT shiny,radiant FROM pokemon WHERE instance_id=?',(incoming_pid,)).fetchone()
                        if variant and not (variant[0] or variant[1]):
                            incoming_normal += 1
                    resulting_count = owned_count - len(outgoing_offer['pokemon']) + incoming_normal
                    if resulting_count > storage_capacity:
                        raise ValueError(f'<@{receiving_uid}> would exceed Pokémon Storage ({resulting_count}/{storage_capacity}). Upgrade storage or change the trade offer.')
                c.execute('UPDATE players SET coins=coins-?+? WHERE user_id=?',(oa['coins'],ob['coins'],a))
                c.execute('UPDATE players SET coins=coins-?+? WHERE user_id=?',(ob['coins'],oa['coins'],b))
                for pid in oa['pokemon']: transfer_pokemon_owner(c,pid,a,b)
                for pid in ob['pokemon']: transfer_pokemon_owner(c,pid,b,a)
                # Keep each visible box numbered 1..N after Pokémon leave/arrive.
                # This changes only box_id; internal instance_id references stay intact.
        except (ValueError, sqlite3.Error) as exc:
            trade['confirmed'].clear(); await ctx.send(f'❌ Trade not completed: {exc}')
            return
        # Clear the live trade UI and leave a final success status in the same message.
        success_text = f'**Trade successful!** 🎉 <@{trade["starter"]}> and <@{trade["target"]}> completed the trade.'
        await end_trade(trade, success_text)


# Player-to-player trading. Offers remain in the owners' boxes until both confirm.
ACTIVE_TRADES = {}
TRADE_BY_USER = {}
TRADE_LOCK = asyncio.Lock()

class TradeView(discord.ui.View):
    def __init__(self, trade_id):
        super().__init__(timeout=3600)
        self.trade_id = trade_id
    @discord.ui.button(label='Accept trade', style=discord.ButtonStyle.success, emoji='🤝')
    async def accept(self, interaction: discord.Interaction, button: discord.ui.Button):
        trade = ACTIVE_TRADES.get(self.trade_id)
        if not trade or interaction.user.id != trade['target']:
            return await interaction.response.send_message('This trade is not for you or has expired.', ephemeral=True)
        trade['accepted'] = True
        await interaction.response.send_message('Trade accepted! Add Pokémon/VantaCoins with `!tradeadd` / `!ta` and confirm with `!tradeconfirm` or `!tr confirm`.', ephemeral=True)
        try:
            await trade['message'].edit(
                content=f'**Trade accepted** — {interaction.user.mention} accepted the trade.',
                embed=await trade_embed(trade),
                view=None,
            )
        except (discord.HTTPException, AttributeError):
            await refresh_trade(trade)
    @discord.ui.button(label='Decline trade', style=discord.ButtonStyle.danger, emoji='✖️')
    async def decline(self, interaction: discord.Interaction, button: discord.ui.Button):
        trade = ACTIVE_TRADES.get(self.trade_id)
        if not trade or interaction.user.id != trade['target']:
            return await interaction.response.send_message('This trade is not for you or has expired.', ephemeral=True)
        await end_trade(trade, 'Trade declined.')
        await interaction.response.send_message('Trade declined.', ephemeral=True)

async def trade_embed(trade):
    e = discord.Embed(title='🤝 PokeVanta — Pokémon Trade', color=discord.Color.blurple())
    with db() as c:
        for side, uid in [('offer', trade['starter']), ('target_offer', trade['target'])]:
            lines=[]
            for pid in trade['offers'][uid]['pokemon']:
                row=c.execute('SELECT name,shiny,nickname,box_id FROM pokemon WHERE instance_id=? AND user_id=?',(pid,uid)).fetchone()
                if row:
                    name=row[2] or row[0]; local_id=row[3]
                    lines.append(f"✨ **{name}** (`{local_id}`)" if row[1] else f"**{name}** (`{local_id}`)")
            lines.append(f"🪙 Coins: **{trade['offers'][uid]['coins']:,}**")
            member = trade['guild'].get_member(uid) if trade.get('guild') else None
            user_label = member.mention if member else f'<@{uid}>'
            confirmed_mark = '✅' if uid in trade['confirmed'] else '⬜'
            e.add_field(name=f"{confirmed_mark} {member.display_name if member else 'Trainer'}'s offer", value=f'{user_label}\n' + ('\n'.join(lines) if lines else '*(Nothing offered yet)*'), inline=True)
    if trade['confirmed']:
        confirmation_lines = []
        for uid in (trade['starter'], trade['target']):
            member = trade['guild'].get_member(uid) if trade.get('guild') else None
            label = member.mention if member else f'<@{uid}>'
            confirmation_lines.append(f"{'✅' if uid in trade['confirmed'] else '⬜'} {label}")
        confirmations = '\nConfirmations:\n' + '\n'.join(confirmation_lines)
    else:
        confirmations = '\nConfirmations: both players still need to confirm.'
    e.description = ('Status: **Accepted**' if trade['accepted'] else 'Status: **Waiting for recipient to accept**') + confirmations + '\nBoth users must run `!tr confirm` (or `!tradeconfirm`) after reviewing the offers. Any offer change clears both confirmations. Initiator: `!tr cancel`; invitee: `!tr decline` before accepting.'
    e.set_footer(text='!tradeadd / !ta <IDs...> | !ta coins <amount> | !traderemove / !tr <IDs...> | !tr c <amount> | !cancel')
    return e

async def refresh_trade(trade):
    try:
        if trade.get('message'):
            await trade['message'].edit(embed=await trade_embed(trade), view=TradeView(trade['id']) if not trade.get('accepted') else None)
    except (discord.HTTPException, AttributeError):
        pass

async def end_trade(trade, message):
    for uid in (trade['starter'], trade['target']):
        TRADE_BY_USER.pop(uid, None)
    ACTIVE_TRADES.pop(trade['id'], None)
    # Remove stale trade controls, then announce successful trades in a fresh message.
    if message.startswith('**Trade successful!**'):
        try:
            await trade['message'].edit(content='✅ Trade completed.', embed=None, view=None)
        except (discord.HTTPException, AttributeError):
            pass
        message = f'🎉 **Trade successful!** <@{trade["starter"]}> and <@{trade["target"]}> have completed their trade!'
    try:
        await trade['channel'].send(message, allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False))
    except discord.HTTPException:
        pass
    # Developer trading logs are emitted only for completed successful trades.
    if message.startswith('🎉 **Trade successful!**'):
        try:
            bot = trade.get('bot')
            guild = trade.get('guild')
            with db() as c:
                def offer_summary(uid):
                    offer = trade['offers'][uid]
                    names=[]
                    for pid in offer['pokemon']:
                        row=c.execute('SELECT name,shiny,nickname FROM pokemon WHERE instance_id=?', (pid,)).fetchone()
                        if row:
                            names.append(('✨ ' if row[1] else '') + (row[2] or row[0]).replace('-', ' ').title())
                    parts = names[:12]
                    if len(names)>12: parts.append(f'and {len(names)-12} more Pokémon')
                    if offer['coins']: parts.append(f"{offer['coins']:,} VantaCoins")
                    return ', '.join(parts) if parts else 'Nothing'
                a, b = trade['starter'], trade['target']
                details = f'<@{a}> traded: **{offer_summary(a)}**\n<@{b}> traded: **{offer_summary(b)}**\n**Result:** Completed successfully; both offers were transferred.'
            await send_developer_log(bot, 'trading', '🤝 Trade Completed Successfully', details, guild=guild)
        except Exception as exc:
            print(f'[TRADE LOG ERROR] {type(exc).__name__}: {exc}')



class TicketPanelView(discord.ui.View):
    def __init__(self, bot):
        super().__init__(timeout=None)
        self.bot = bot

    @discord.ui.button(label="Open a Ticket", style=discord.ButtonStyle.primary, emoji="🎫", custom_id="vantaticket:open")
    async def open_ticket(self, interaction: discord.Interaction, button: discord.ui.Button):
        if not interaction.guild or not isinstance(interaction.user, discord.Member):
            return await interaction.response.send_message("Tickets can only be opened inside a server.", ephemeral=True)
        guild = interaction.guild
        existing = discord.utils.get(guild.text_channels, topic=f"vantaticket-owner:{interaction.user.id}")
        if existing:
            return await interaction.response.send_message(f"You already have an open ticket: {existing.mention}", ephemeral=True)
        category_id = None
        try:
            category_id = int(self.bot.get_cog("CarlStyleExtensions").setting(guild.id, "ticket_category") or 0)
        except (ValueError, AttributeError):
            pass
        category = guild.get_channel(category_id) if category_id else None
        overwrites = {
            guild.default_role: discord.PermissionOverwrite(view_channel=False),
            interaction.user: discord.PermissionOverwrite(view_channel=True, send_messages=True, read_message_history=True, attach_files=True, embed_links=True),
            guild.me: discord.PermissionOverwrite(view_channel=True, send_messages=True, read_message_history=True, manage_channels=True)
        }
        for role in guild.roles:
            if role.permissions.manage_channels or role.permissions.administrator:
                overwrites[role] = discord.PermissionOverwrite(view_channel=True, send_messages=True, read_message_history=True, manage_channels=True)
        name = f"ticket-{interaction.user.name.lower().replace(' ', '-')[:35]}"
        try:
            channel = await guild.create_text_channel(
                name=name, category=category if isinstance(category, discord.CategoryChannel) else None,
                overwrites=overwrites, topic=f"vantaticket-owner:{interaction.user.id}",
                reason=f"Ticket opened by {interaction.user} ({interaction.user.id})"
            )
            view = TicketCloseView(self.bot, interaction.user.id)
            # Use the server where this ticket was opened, not the bot's own name.
            embed = discord.Embed(
                title=f"🎫 {guild.name} Support Center",
                description=f"Welcome {interaction.user.mention}! Please describe your issue and include any useful details.\n\nA staff member with **Manage Channels** or **Administrator** permission can help you here. When finished, press **Close Ticket**.",
                color=discord.Color.blurple(), timestamp=datetime.now(timezone.utc)
            )
            embed.set_footer(text=f"{guild.name} • Ticket opened by {interaction.user} • ID {interaction.user.id}")
            await channel.send(content=interaction.user.mention, embed=embed, view=view,
                               allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False))
            await interaction.response.send_message(f"Your private ticket is ready: {channel.mention}", ephemeral=True)
            try:
                settings_cog = self.bot.get_cog('CarlStyleExtensions')
                log_id = settings_cog.setting(guild.id, 'log_channel') if settings_cog else None
                log_channel = guild.get_channel(int(log_id)) if log_id else None
                if log_channel:
                    log_embed = discord.Embed(title='🎫 Support Ticket Opened', description=f'Ticket: {channel.mention}\nOpened by: {interaction.user.mention}', color=discord.Color.green(), timestamp=discord.utils.utcnow())
                    await log_channel.send(embed=log_embed, allowed_mentions=discord.AllowedMentions.none())
            except Exception as exc:
                print(f'[TICKET LOG ERROR] {type(exc).__name__}: {exc}')
        except discord.Forbidden:
            await interaction.response.send_message("I can't create tickets. Please ask a server administrator to give me **Manage Channels** permission.", ephemeral=True)
        except discord.HTTPException:
            await interaction.response.send_message("I couldn't create the ticket just now. Please try again later.", ephemeral=True)


class TicketCloseView(discord.ui.View):
    def __init__(self, bot, owner_id: int):
        super().__init__(timeout=None)
        self.bot = bot
        self.owner_id = owner_id
        # A shared persistent custom ID lets the close button continue working after restarts.

    @discord.ui.button(label="Close Ticket", style=discord.ButtonStyle.danger, emoji="🔒", custom_id="vantaticket:close")
    async def close_ticket(self, interaction: discord.Interaction, button: discord.ui.Button):
        if not interaction.guild or not isinstance(interaction.channel, discord.TextChannel):
            return await interaction.response.send_message("This button only works in a ticket channel.", ephemeral=True)
        topic = interaction.channel.topic or ""
        match = re.search(r"vantaticket-owner:(\d+)", topic)
        if not match:
            return await interaction.response.send_message("This channel doesn't look like an active ticket.", ephemeral=True)
        owner_id = int(match.group(1))
        is_staff = isinstance(interaction.user, discord.Member) and (
            interaction.user.guild_permissions.manage_channels or interaction.user.guild_permissions.administrator
        )
        if interaction.user.id != owner_id and not is_staff:
            return await interaction.response.send_message("Only the ticket opener or staff with **Manage Channels** can close this ticket.", ephemeral=True)
        await interaction.response.send_message("🔒 Ticket closed. This channel will be deleted in 5 seconds.", ephemeral=True)
        try:
            settings_cog = self.bot.get_cog('CarlStyleExtensions')
            log_id = settings_cog.setting(interaction.guild.id, 'log_channel') if settings_cog else None
            log_channel = interaction.guild.get_channel(int(log_id)) if log_id else None
            if log_channel:
                log_embed = discord.Embed(title='🔒 Support Ticket Closed', description=f'Channel: **#{interaction.channel.name}** (`{interaction.channel.id}`)\nClosed by: {interaction.user.mention}\nTicket owner: <@{owner_id}>', color=discord.Color.orange(), timestamp=discord.utils.utcnow())
                await log_channel.send(embed=log_embed, allowed_mentions=discord.AllowedMentions.none())
        except Exception as exc:
            print(f'[TICKET LOG ERROR] {type(exc).__name__}: {exc}')
        try:
            await interaction.channel.send(f"🔒 Ticket closed by {interaction.user.mention}.")
            await asyncio.sleep(5)
            await interaction.channel.delete(reason=f"Ticket closed by {interaction.user} ({interaction.user.id})")
        except discord.HTTPException:
            pass


class CarlStyleExtensions(commands.Cog):
    """Additional Carl-bot-inspired server tools kept separate from the Pokémon game Cog."""
    def __init__(self, bot):
        self.bot = bot
        with db() as c:
            c.executescript("""
            CREATE TABLE IF NOT EXISTS cv_tags(guild_id INTEGER NOT NULL, name TEXT NOT NULL, response TEXT NOT NULL, author_id INTEGER NOT NULL, PRIMARY KEY(guild_id,name));
            CREATE TABLE IF NOT EXISTS cv_custom_commands(guild_id INTEGER NOT NULL, name TEXT NOT NULL, response TEXT NOT NULL, author_id INTEGER NOT NULL, PRIMARY KEY(guild_id,name));
            CREATE TABLE IF NOT EXISTS cv_warnings(id INTEGER PRIMARY KEY AUTOINCREMENT, guild_id INTEGER NOT NULL, user_id INTEGER NOT NULL, moderator_id INTEGER NOT NULL, reason TEXT NOT NULL, created_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS cv_command_blacklist(guild_id INTEGER NOT NULL, user_id INTEGER NOT NULL, command_name TEXT NOT NULL, added_by INTEGER NOT NULL, added_at INTEGER NOT NULL, PRIMARY KEY(guild_id,user_id,command_name));
            CREATE TABLE IF NOT EXISTS cv_nickname_history(guild_id INTEGER NOT NULL, user_id INTEGER NOT NULL, original_nick TEXT, changed_by INTEGER NOT NULL, changed_at INTEGER NOT NULL, PRIMARY KEY(guild_id,user_id,changed_by));
            CREATE TABLE IF NOT EXISTS cv_settings(guild_id INTEGER NOT NULL, key TEXT NOT NULL, value TEXT NOT NULL, PRIMARY KEY(guild_id,key));
            CREATE TABLE IF NOT EXISTS cv_reaction_roles(guild_id INTEGER NOT NULL, channel_id INTEGER NOT NULL, message_id INTEGER NOT NULL, emoji TEXT NOT NULL, role_id INTEGER NOT NULL, PRIMARY KEY(guild_id,message_id,emoji));
            CREATE TABLE IF NOT EXISTS cv_reminders(id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL, channel_id INTEGER NOT NULL, remind_at INTEGER NOT NULL, text TEXT NOT NULL, guild_id INTEGER NOT NULL DEFAULT 0, message_id INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS cv_starboard(message_id INTEGER PRIMARY KEY, guild_id INTEGER NOT NULL, channel_id INTEGER NOT NULL, star_count INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS cv_giveaways(id INTEGER PRIMARY KEY AUTOINCREMENT, guild_id INTEGER NOT NULL, channel_id INTEGER NOT NULL, message_id INTEGER NOT NULL UNIQUE, prize TEXT NOT NULL, host_id INTEGER NOT NULL, ends_at INTEGER NOT NULL, winners_count INTEGER NOT NULL DEFAULT 1, ended INTEGER NOT NULL DEFAULT 0);
            """)
            # Migrate existing reminder tables without deleting saved reminders.
            reminder_cols = {row[1] for row in c.execute('PRAGMA table_info(cv_reminders)').fetchall()}
            if 'guild_id' not in reminder_cols:
                c.execute('ALTER TABLE cv_reminders ADD COLUMN guild_id INTEGER NOT NULL DEFAULT 0')
            if 'message_id' not in reminder_cols:
                c.execute('ALTER TABLE cv_reminders ADD COLUMN message_id INTEGER NOT NULL DEFAULT 0')

    async def cog_load(self):
        self.reminder_task = asyncio.create_task(self._reminder_loop())

    def cog_unload(self):
        task = getattr(self, 'reminder_task', None)
        if task:
            task.cancel()

    async def _reminder_loop(self):
        await self.bot.wait_until_ready()
        while not self.bot.is_closed():
            now = int(time.time())
            with db() as c:
                due = c.execute('SELECT id,user_id,channel_id,text,guild_id,message_id FROM cv_reminders WHERE remind_at<=? ORDER BY remind_at LIMIT 50', (now,)).fetchall()
                if due:
                    c.executemany('DELETE FROM cv_reminders WHERE id=?', [(row[0],) for row in due])
            for reminder_id, user_id, channel_id, reminder_text, guild_id, message_id in due:
                # DM the reminder and a clickable link to the original !remind command.
                if message_id:
                    guild_part = str(guild_id) if guild_id else '@me'
                    message_link = f'https://discord.com/channels/{guild_part}/{channel_id}/{message_id}'
                    link_line = f'🔗 [Open your original reminder message]({message_link})'
                else:
                    link_line = '🔗 Original message link is unavailable for this reminder.'
                try:
                    user = self.bot.get_user(user_id) or await self.bot.fetch_user(user_id)
                    await user.send(f"⏰ **Time's up! Here's your reminder:**\n{reminder_text[:1200]}\n\n{link_line}")
                except (discord.HTTPException, discord.NotFound, discord.Forbidden):
                    pass
            await asyncio.sleep(5)

    def is_dev(self, ctx):
        """Return whether the command author is a configured PokéVanta developer."""
        return bool(ctx.author and ctx.author.id in OWNER_IDS)

    async def require_dev(self, ctx):
        """Require the caller to have server permissions; developer status never bypasses them."""
        if ctx.guild and (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild):
            return True
        await ctx.send('❌ You need **Manage Server** or **Administrator** permission in this server to use this command. Bot-developer status does not bypass server permissions.')
        return False

    async def require_permission(self, ctx, permission, label):
        """Require the caller's own Discord server permission; no developer bypass."""
        if ctx.guild and (ctx.author.guild_permissions.administrator or getattr(ctx.author.guild_permissions, permission, False)):
            return True
        await ctx.send(f'❌ You need **{label}** permission in this server to use this command. Bot-developer status does not bypass server permissions.')
        return False

    def setting(self, guild_id, key, value=None):
        with db() as c:
            if value is None:
                row=c.execute('SELECT value FROM cv_settings WHERE guild_id=? AND key=?',(guild_id,key)).fetchone()
                return row[0] if row else None
            c.execute('INSERT INTO cv_settings(guild_id,key,value) VALUES(?,?,?) ON CONFLICT(guild_id,key) DO UPDATE SET value=excluded.value',(guild_id,key,str(value)))
            return str(value)

    @staticmethod
    def _parse_blacklist_user_id(raw_user):
        value = str(raw_user).strip()
        match = re.fullmatch(r'<@!?(\d+)>', value)
        if match:
            value = match.group(1)
        if not value.isdigit() or int(value) <= 0:
            return None
        return int(value)

    def _resolve_blacklist_command(self, raw_name):
        name = str(raw_name).strip().lower()
        if name.startswith(PREFIX):
            name = name[len(PREFIX):].strip()
        command = self.bot.get_command(name)
        if command is None or command.cog is not self:
            return None
        canonical = command.qualified_name.lower()
        if canonical in {'blacklist', 'whitelist'}:
            return None
        return canonical

    async def _cleanup_blacklisted_command(self, ctx, user_id, command_name):
        """Reverse supported server-local effects previously performed by this user."""
        guild = ctx.guild
        guild_id = guild.id
        notes = []
        if command_name == 'warn':
            with db() as c:
                cur = c.execute('DELETE FROM cv_warnings WHERE guild_id=? AND moderator_id=?', (guild_id, user_id))
            notes.append(f'removed {cur.rowcount} warning(s) previously issued by this user')

        if command_name in {'nickfreeze', 'setnick'}:
            with db() as c:
                freezes = c.execute('SELECT user_id, original_nick FROM nick_freezes WHERE guild_id=? AND freezer_id=?',
                                    (guild_id, user_id)).fetchall()
                histories = c.execute('SELECT user_id, original_nick FROM cv_nickname_history WHERE guild_id=? AND changed_by=?',
                                      (guild_id, user_id)).fetchall()
            originals = {int(uid): original for uid, original in histories}
            # A freeze's original nickname is authoritative, including setnick changes made while frozen.
            for uid, original in freezes:
                originals[int(uid)] = original
            restored = 0
            failed = 0
            for affected_user_id, original_nick in originals.items():
                member = guild.get_member(affected_user_id)
                if member is None:
                    try:
                        member = await guild.fetch_member(affected_user_id)
                    except (discord.NotFound, discord.Forbidden, discord.HTTPException):
                        failed += 1
                        continue
                try:
                    await member.edit(nick=original_nick,
                                      reason=f'PokéVanta command blacklist cleanup by {ctx.author} ({ctx.author.id})')
                except (discord.Forbidden, discord.HTTPException):
                    failed += 1
                    continue
                with db() as c:
                    c.execute('DELETE FROM nick_freezes WHERE guild_id=? AND user_id=? AND freezer_id=?',
                              (guild_id, affected_user_id, user_id))
                    c.execute('DELETE FROM cv_nickname_history WHERE guild_id=? AND user_id=? AND changed_by=?',
                              (guild_id, affected_user_id, user_id))
                restored += 1
            notes.append(f'restored {restored} nickname(s) changed/frozen by this user')
            if failed:
                notes.append(f'{failed} nickname(s) could not be restored (check member access and Manage Nicknames hierarchy)')
            if not originals:
                notes.append('no saved nickname changes/freezes by this user were found')
        return notes

    @commands.command(name='blacklist', description='Developer-only: block a user from one utility/moderation command in this server.')
    async def command_blacklist(self, ctx, user: str, *, command_name: str):
        if not self.is_dev(ctx):
            return await ctx.send('❌ This command is restricted to configured PokéVanta developers.')
        if not ctx.guild:
            return await ctx.send('❌ Use this command inside the server where the restriction should apply.')
        user_id = self._parse_blacklist_user_id(user)
        if user_id is None:
            return await ctx.send('⚠️ Provide a valid user mention or Discord user ID.')
        if user_id in OWNER_IDS:
            return await ctx.send('❌ Configured bot developers cannot be blacklisted.')
        canonical = self._resolve_blacklist_command(command_name)
        if canonical is None:
            return await ctx.send('⚠️ Choose a command loaded by the Utility/Moderation tools in this bot. Pokémon game commands and `!banbot` cannot be blacklisted here.')
        with db() as c:
            already = c.execute('SELECT 1 FROM cv_command_blacklist WHERE guild_id=? AND user_id=? AND command_name=?',
                                (ctx.guild.id, user_id, canonical)).fetchone()
        if already:
            return await ctx.send(f'ℹ️ <@{user_id}> is already blacklisted from `!{canonical}` in this server.', allowed_mentions=discord.AllowedMentions.none())
        cleanup = await self._cleanup_blacklisted_command(ctx, user_id, canonical)
        with db() as c:
            c.execute('INSERT OR IGNORE INTO cv_command_blacklist(guild_id,user_id,command_name,added_by,added_at) VALUES(?,?,?,?,?)',
                      (ctx.guild.id, user_id, canonical, ctx.author.id, int(time.time())))
            added = c.execute('SELECT changes()').fetchone()[0]
        if not added:
            return await ctx.send(f'ℹ️ <@{user_id}> is already blacklisted from `!{canonical}` in this server.')
        detail = (' Cleanup: ' + '; '.join(cleanup) + '.') if cleanup else ' No reversible stored effects were found to clean up.'
        await ctx.send(f'🚫 <@{user_id}> is now blocked from using `!{canonical}` in **{ctx.guild.name}** only.{detail}', allowed_mentions=discord.AllowedMentions.none())

    @commands.command(name='whitelist', description='Developer-only: restore a user’s access to a command in this server.')
    async def command_whitelist(self, ctx, user: str, *, command_name: str):
        if not self.is_dev(ctx):
            return await ctx.send('❌ This command is restricted to configured PokéVanta developers.')
        if not ctx.guild:
            return await ctx.send('❌ Use this command inside the server where the restriction applies.')
        user_id = self._parse_blacklist_user_id(user)
        if user_id is None:
            return await ctx.send('⚠️ Provide a valid user mention or Discord user ID.')
        canonical = self._resolve_blacklist_command(command_name)
        if canonical is None:
            return await ctx.send('⚠️ Choose a command loaded by the Utility/Moderation tools in this bot.')
        with db() as c:
            cur = c.execute('DELETE FROM cv_command_blacklist WHERE guild_id=? AND user_id=? AND command_name=?',
                            (ctx.guild.id, user_id, canonical))
        if cur.rowcount:
            await ctx.send(f'✅ <@{user_id}> can use `!{canonical}` again in **{ctx.guild.name}**.', allowed_mentions=discord.AllowedMentions.none())
        else:
            await ctx.send(f'ℹ️ <@{user_id}> was not blacklisted from `!{canonical}` in this server.', allowed_mentions=discord.AllowedMentions.none())

    @commands.hybrid_command(name='tag')
    async def tag(self, ctx, name: str = None, *, text: str = None):
        """Use a saved tag: !tag name. Developers can create/update with !tagset."""
        if not ctx.guild: return await ctx.send('Tags are available in servers.')
        if not name: return await ctx.send('Usage: `!tag <name>` or `!tags`')
        with db() as c: row=c.execute('SELECT response FROM cv_tags WHERE guild_id=? AND name=?',(ctx.guild.id,name.lower())).fetchone()
        if row: return await ctx.send(row[0][:2000], allowed_mentions=discord.AllowedMentions.none())
        await ctx.send('Tag not found. Use `!tags` to list saved tags.')

    @commands.hybrid_command(name='tagset')
    async def tagset(self, ctx, name: str, *, response: str):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        if not re.fullmatch(r'[a-zA-Z0-9_-]{1,32}',name): return await ctx.send('Use a tag name of 1–32 letters, numbers, underscores, or hyphens.')
        if len(response)>1900: return await ctx.send('Tag text must be 1,900 characters or fewer.')
        with db() as c: c.execute('INSERT INTO cv_tags VALUES(?,?,?,?) ON CONFLICT(guild_id,name) DO UPDATE SET response=excluded.response,author_id=excluded.author_id',(ctx.guild.id,name.lower(),response,ctx.author.id))
        await ctx.send(f'✅ Saved tag `{name.lower()}`. Use `!tag {name.lower()}` to display it.')

    @commands.hybrid_command(name='tagdelete')
    async def tagdelete(self, ctx, name: str):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        with db() as c: cur=c.execute('DELETE FROM cv_tags WHERE guild_id=? AND name=?',(ctx.guild.id,name.lower()))
        await ctx.send('✅ Tag deleted.' if cur.rowcount else 'Tag not found.')

    @commands.hybrid_command(name='tags')
    async def tags(self, ctx):
        if not ctx.guild: return
        with db() as c: rows=c.execute('SELECT name FROM cv_tags WHERE guild_id=? ORDER BY name LIMIT 100',(ctx.guild.id,)).fetchall()
        await ctx.send('**Saved tags:** '+(', '.join(f'`{x[0]}`' for x in rows) if rows else 'No tags yet.'))

    @commands.hybrid_command(name='ccset')
    async def ccset(self, ctx, name: str, *, response: str):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        if not re.fullmatch(r'[a-zA-Z0-9_-]{1,32}',name): return await ctx.send('Use a name of 1–32 letters, numbers, underscores, or hyphens.')
        if len(response)>1900: return await ctx.send('Response must be 1,900 characters or fewer.')
        with db() as c: c.execute('INSERT INTO cv_custom_commands VALUES(?,?,?,?) ON CONFLICT(guild_id,name) DO UPDATE SET response=excluded.response,author_id=excluded.author_id',(ctx.guild.id,name.lower(),response,ctx.author.id))
        await ctx.send(f'✅ Custom command `{name.lower()}` saved. Invoke it with `!{name.lower()}`.')

    @commands.hybrid_command(name='ccdelete')
    async def ccdelete(self, ctx, name: str):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        with db() as c: cur=c.execute('DELETE FROM cv_custom_commands WHERE guild_id=? AND name=?',(ctx.guild.id,name.lower()))
        await ctx.send('✅ Custom command deleted.' if cur.rowcount else 'Custom command not found.')

    @commands.hybrid_command(name='warn')
    async def warn(self, ctx, member: discord.Member, *, reason='No reason provided'):
        if not await self.require_permission(ctx, 'moderate_members', 'Moderate Members'): return
        if not ctx.guild: return
        if member.bot or member.id in OWNER_IDS: return await ctx.send('❌ Cannot warn a bot or configured developer.')
        with db() as c:
            c.execute('INSERT INTO cv_warnings(guild_id,user_id,moderator_id,reason,created_at) VALUES(?,?,?,?,?)',(ctx.guild.id,member.id,ctx.author.id,reason[:1000],int(time.time())))
            count=c.execute('SELECT COUNT(*) FROM cv_warnings WHERE guild_id=? AND user_id=?',(ctx.guild.id,member.id)).fetchone()[0]
        await ctx.send(f'⚠️ Warned {member.mention}. Warning count: **{count}**. Reason: {discord.utils.escape_markdown(reason)[:500]}')

    @commands.hybrid_command(name='warnings', aliases=['infractions'])
    async def warnings(self, ctx, member: discord.Member):
        if not await self.require_permission(ctx, 'moderate_members', 'Moderate Members'): return
        if not ctx.guild: return
        with db() as c: rows=c.execute('SELECT id,reason,created_at,moderator_id FROM cv_warnings WHERE guild_id=? AND user_id=? ORDER BY id DESC LIMIT 10',(ctx.guild.id,member.id)).fetchall()
        if not rows: return await ctx.send(f'No saved warnings for {member.mention}.')
        e=discord.Embed(title=f'Warnings for {member}', color=discord.Color.orange())
        for wid,reason,created,mod in rows: e.add_field(name=f'#{wid} • <t:{created}:R>',value=f'{reason[:700]}\nModerator: <@{mod}>',inline=False)
        await ctx.send(embed=e)

    @commands.hybrid_command(name='clearwarnings')
    async def clearwarnings(self, ctx, member: discord.Member):
        if not await self.require_permission(ctx, 'moderate_members', 'Moderate Members'): return
        if not ctx.guild: return
        with db() as c: cur=c.execute('DELETE FROM cv_warnings WHERE guild_id=? AND user_id=?',(ctx.guild.id,member.id))
        await ctx.send(f'🧹 Removed **{cur.rowcount}** warning(s) for {member.mention}.')

    @commands.hybrid_command(name='removewarn', aliases=['removewarning', 'delwarn', 'rwarn'])
    async def removewarn(self, ctx, warning_number: int):
        """Remove one warning by its displayed warning ID: !removewarn <warning number>."""
        if not await self.require_permission(ctx, 'moderate_members', 'Moderate Members'): return
        if not ctx.guild: return
        with db() as c:
            row = c.execute('SELECT user_id,reason FROM cv_warnings WHERE guild_id=? AND id=?', (ctx.guild.id, warning_number)).fetchone()
            if not row:
                return await ctx.send(f'❌ Warning `#{warning_number}` was not found in this server.')
            c.execute('DELETE FROM cv_warnings WHERE guild_id=? AND id=?', (ctx.guild.id, warning_number))
        await ctx.send(f'🧹 Removed warning `#{warning_number}` for <@{row[0]}>. Reason was: {discord.utils.escape_markdown(row[1])[:400]}')

    @commands.hybrid_command(name='setwelcome')
    async def setwelcome(self, ctx, channel: discord.TextChannel, *, message='Welcome {user} to {server}!'):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        if len(message)>1500: return await ctx.send('Welcome template is too long.')
        # If a URL was pasted into the template, keep it out of the welcome text and
        # use it as artwork only when it is a direct image/GIF URL. Uploaded media is preferred.
        media = next((a for a in getattr(ctx.message, 'attachments', []) if (a.content_type or '').startswith('image/') or a.filename.lower().endswith(('.gif','.png','.jpg','.jpeg','.webp'))), None)
        urls = re.findall(r'https?://\S+', message)
        art_url = media.url if media else None
        if urls:
            candidate = urls[0].rstrip('.,)>')
            if candidate.lower().split('?', 1)[0].endswith(('.gif','.png','.jpg','.jpeg','.webp')):
                art_url = art_url or candidate
            elif not art_url:
                # Resolve common GIF-hosting pages (e.g. Tenor/Giphy) to their actual media URL.
                try:
                    timeout = aiohttp.ClientTimeout(total=8)
                    async with aiohttp.ClientSession(timeout=timeout, headers={'User-Agent':'Mozilla/5.0'}) as session:
                        async with session.get(candidate, allow_redirects=True) as response:
                            if response.status == 200:
                                html = await response.text(errors='ignore')
                                for pattern in (r'<meta[^>]+property=["\']og:video(?:\:url)?["\'][^>]+content=["\']([^"\']+)', r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:video(?:\:url)?["\']', r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)'):
                                    match = re.search(pattern, html, re.I)
                                    if match:
                                        found = match.group(1).replace('&amp;', '&')
                                        if found.startswith('http'):
                                            art_url = found
                                            break
                except Exception:
                    pass
            message = message.replace(urls[0], '').strip()
            if not message:
                message = 'Welcome {user} to {server}! Make yourself at home!'
        self.setting(ctx.guild.id,'welcome_channel',channel.id); self.setting(ctx.guild.id,'welcome_message',message)
        self.setting(ctx.guild.id,'welcome_gif', art_url or '')
        await ctx.send(f'✅ Welcome messages configured for {channel.mention}.' + (' Welcome GIF/image saved!' if art_url else ' Attach the actual GIF/image file, or provide a direct .gif/.png/.jpg/.webp URL, to set the welcome artwork.') + ' Placeholders: `{user}`, `{server}`, `{member_count}`.')

    @commands.hybrid_command(name='setgoodbye')
    async def setgoodbye(self, ctx, channel: discord.TextChannel, *, message='Goodbye {user}!'):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        if len(message)>1500: return await ctx.send('Goodbye template is too long.')
        self.setting(ctx.guild.id,'goodbye_channel',channel.id); self.setting(ctx.guild.id,'goodbye_message',message)
        await ctx.send(f'✅ Goodbye messages configured for {channel.mention}. Placeholders: `{{user}}`, `{{server}}`, `{{member_count}}`.')

    @commands.hybrid_command(name='setlog')
    async def setlog(self, ctx, channel: discord.TextChannel):
        if not await self.require_permission(ctx, 'manage_guild', 'Manage Server'): return
        if not ctx.guild: return
        self.setting(ctx.guild.id, 'log_channel', channel.id)
        await ctx.send(f'✅ This server’s moderation and ticket log channel is set to {channel.mention}. Routine commands and button clicks will not be logged here. Developer game logs are configured separately with `!setpokemonlog`, `!settradinglog`, and `!setcoinlog`.')

    @commands.hybrid_command(name='setpokemonlog')
    async def set_pokemon_log(self, ctx, channel: discord.TextChannel):
        if not self.is_dev(ctx):
            return await ctx.send('❌ Only configured PokéVanta bot developers can use `!setpokemonlog`.')
        if not ctx.guild: return
        self.setting(0, 'log_channel_pokemon', channel.id)
        await ctx.send(f'✅ Global developer Pokémon event logs will be sent to {channel.mention} from every server where PokéVanta is installed. Routine commands are not logged.')

    @commands.hybrid_command(name='rarespawn', description='Configure the public channel for shiny rare Pokémon acquisitions.')
    @commands.guild_only()
    async def rare_spawn_channel(self, ctx, channel: discord.TextChannel):
        if not ctx.guild:
            return
        if not (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild):
            return await ctx.send('❌ You need **Manage Server** or **Administrator** permission in this server to use `!rarespawn`.')
        if channel.guild.id != ctx.guild.id:
            return await ctx.send('❌ Choose a channel from this server.')
        self.setting(ctx.guild.id, 'rare_spawn_channel', channel.id)
        await ctx.send(f'✅ Shiny rare-spawn announcements will be posted in {channel.mention}. Only shiny Pokémon caught or won will appear there.')

    @commands.hybrid_command(name='settradinglog')
    async def set_trading_log(self, ctx, channel: discord.TextChannel):
        if not self.is_dev(ctx):
            return await ctx.send('❌ Only configured PokéVanta bot developers can use `!settradinglog`.')
        if not ctx.guild: return
        self.setting(0, 'log_channel_trading', channel.id)
        await ctx.send(f'✅ Global developer trading logs will be sent to {channel.mention}; only successful completed trades are logged.')

    @commands.hybrid_command(name='setcoinlog', aliases=['setcoinslog'])
    async def set_coins_log(self, ctx, channel: discord.TextChannel):
        if not self.is_dev(ctx):
            return await ctx.send('❌ Only configured PokéVanta bot developers can use `!setcoinlog`.')
        if not ctx.guild: return
        self.setting(0, 'log_channel_coins', channel.id)
        await ctx.send(f'✅ Global developer VantaCoin logs will be sent to {channel.mention}; only meaningful successful transactions are logged.')


    @commands.hybrid_command(name='ticketsetup', description='Post the PokéVanta ticket panel in a channel.')
    @commands.guild_only()
    async def ticketsetup(self, ctx, channel: discord.TextChannel):
        if not await self.require_permission(ctx, 'manage_guild', 'Manage Server'):
            return
        if channel.guild.id != ctx.guild.id:
            return await ctx.send('❌ Choose a channel in this server.')
        server_name = ctx.guild.name
        embed = discord.Embed(
            title=f'🎫 {server_name} Support Center',
            description=(
                'Need help, want to report an issue, or have a question? '
                'Open a support ticket below and the staff team will assist you.\n\n'
                '⚠️ **Please use the ticket system responsibly.** Tickets opened for fun, '
                'spam, or without a genuine reason may result in appropriate moderation '
                'action by the server staff.'
            ),
            color=discord.Color.blurple()
        )
        embed.set_footer(text=f'{server_name} • Support')
        bot_member = ctx.guild.me
        permissions = channel.permissions_for(bot_member) if bot_member else None
        if permissions and not (permissions.view_channel and permissions.send_messages and permissions.embed_links):
            return await ctx.send(
                f'❌ I cannot post the ticket panel in {channel.mention}. Please enable **View Channel**, '
                '**Send Messages**, and **Embed Links** for me in that channel, then run `!ticketsetup` again.'
            )
        try:
            await channel.send(embed=embed, view=TicketPanelView(self.bot))
        except discord.Forbidden:
            return await ctx.send(
                f'❌ Discord denied permission to post in {channel.mention}. Give me **View Channel**, '
                '**Send Messages**, and **Embed Links** there, then run `!ticketsetup` again.'
            )
        except discord.HTTPException:
            return await ctx.send('❌ Discord could not post the ticket panel. Please try again in a moment.')
        await ctx.send(f'✅ Ticket panel posted in {channel.mention}. I also need **Manage Channels** to create private tickets.')

    @commands.hybrid_command(name='setsuggestions', aliases=['setsuggestion'], description='Configure the suggestion channel.')
    @commands.guild_only()
    async def setsuggestions(self, ctx, channel: discord.TextChannel):
        if not self.is_dev(ctx):
            return await ctx.send('❌ Only configured PokéVanta bot developers can configure the suggestion channel.')
        if not ctx.guild:
            return
        self.setting(ctx.guild.id, 'suggestion_channel', channel.id)
        await ctx.send(f'✅ Suggestions will be posted in {channel.mention}. Members can use `!suggest <text>`.')

    @commands.hybrid_command(name='suggest', description='Submit a suggestion to the configured suggestion channel.')
    @commands.guild_only()
    async def suggest(self, ctx, *, text: str):
        # Public command: any server member can submit an idea. Only
        # !setsuggestions (channel configuration) is restricted to developers.
        if not ctx.guild:
            return
        text = text.strip()
        if not text:
            return await ctx.send('Usage: `!suggest <your suggestion>`')
        if len(text) > 1800:
            return await ctx.send('❌ Suggestions must be 1,800 characters or fewer.')
        channel_id = self.setting(ctx.guild.id, 'suggestion_channel')
        channel = ctx.guild.get_channel(int(channel_id)) if channel_id else None
        if not isinstance(channel, discord.TextChannel):
            return await ctx.send('❌ Suggestions are not configured yet. A developer must use `!setsuggestions #channel`.')
        embed = discord.Embed(title='💡 Community Suggestion', description=text, color=discord.Color.gold(),
                              timestamp=datetime.now(timezone.utc))
        embed.set_author(name=str(ctx.author), icon_url=ctx.author.display_avatar.url)
        embed.set_footer(text=f'Suggestion by {ctx.author} • ID {ctx.author.id}')
        try:
            msg = await channel.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())
            await msg.add_reaction('✅')
            await msg.add_reaction('❌')
            await ctx.send(f'✅ Your suggestion has been posted in {channel.mention}: {msg.jump_url}')
        except discord.Forbidden:
            await ctx.send('❌ I need permission to send messages and add reactions in the suggestion channel.')
        except discord.HTTPException:
            await ctx.send('❌ I could not post the suggestion. Please check the channel permissions.')

    def resolve_role(self, guild, value):
        """Resolve a role from a mention, numeric ID, or exact name."""
        match = re.fullmatch(r'<@&(\d+)>', value.strip())
        role_id = int(match.group(1)) if match else (int(value.strip()) if value.strip().isdigit() else None)
        if role_id is not None:
            return guild.get_role(role_id)
        return discord.utils.find(lambda r: r.name.casefold() == value.strip().casefold(), guild.roles)

    @commands.hybrid_command(name='role', description='Toggle a role on a member: add it or remove it.')
    @commands.guild_only()
    async def role_command(self, ctx, member: discord.Member, *, role_name_or_id: str):
        """Usage: !role @user <role name, mention, or ID>. Adds the role if absent; removes it if present."""
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'):
            return
        role = self.resolve_role(ctx.guild, role_name_or_id)
        if role is None:
            return await ctx.send('❌ Role not found. Use its exact name, mention, or ID.')
        if role.is_default() or role.managed:
            return await ctx.send('❌ That role cannot be assigned or removed manually.')
        bot_member = ctx.guild.me
        if bot_member is None or role >= bot_member.top_role:
            return await ctx.send('❌ I cannot assign or remove a role equal to or higher than my highest role.')
        if (not ctx.author.guild_permissions.administrator
                and role >= ctx.author.top_role):
            return await ctx.send('❌ You cannot manage a role equal to or higher than your highest role.')
        if member.id == ctx.author.id and role >= ctx.author.top_role and not ctx.author.guild_permissions.administrator:
            return await ctx.send('❌ You cannot use this command to change a role equal to or higher than your highest role.')

        has_role = role in member.roles
        try:
            if has_role:
                await member.remove_roles(role, reason=f'Role toggled by {ctx.author} ({ctx.author.id})')
                action = 'Removed'
                color = discord.Color.orange()
                title = '➖ Role Removed'
            else:
                await member.add_roles(role, reason=f'Role toggled by {ctx.author} ({ctx.author.id})')
                action = 'Added'
                color = discord.Color.green()
                title = '✅ Role Added'
        except discord.Forbidden:
            return await ctx.send('❌ I do not have permission to assign or remove that role.')
        except discord.HTTPException:
            return await ctx.send('❌ Discord could not update that role. Please try again.')

        direction = 'to' if action == 'Added' else 'from'
        embed = discord.Embed(
            title=title,
            description=f'{action} **{role.name}** {direction} **{discord.utils.escape_markdown(str(member))}**.',
            color=color,
        )
        embed.add_field(name='Member ID', value=f'`{member.id}`', inline=True)
        embed.add_field(name='Role ID', value=f'`{role.id}`', inline=True)
        await ctx.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())

    @commands.hybrid_command(name='dump', description='List usernames and IDs of members with a role.')
    @commands.guild_only()
    async def dump_role(self, ctx, *, role_name_or_id: str):
        """Usage: !dump @role or !dump <role ID>. Does not mention members."""
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'):
            return
        role = self.resolve_role(ctx.guild, role_name_or_id)
        if role is None:
            return await ctx.send('❌ Role not found. Use its exact name, mention, or ID.')
        # Fetch the complete member list when possible, rather than relying only on cache.
        try:
            members = [m async for m in ctx.guild.fetch_members(limit=None) if role in m.roles]
        except (discord.Forbidden, discord.HTTPException):
            members = list(role.members)
            if not members and not ctx.guild.chunked:
                return await ctx.send(
                    '❌ I could not fetch the full member list. Enable **Server Members Intent** '
                    'for this bot in the Discord Developer Portal, then restart it.'
                )
        members.sort(key=lambda m: (m.name.casefold(), m.id))
        lines = [f'{discord.utils.escape_markdown(m.name)} [{m.id}]' for m in members]
        if not lines:
            description = 'No members currently have this role.'
        else:
            description = '\n'.join(lines)
        # Split safely across messages/embeds so large roles are not truncated.
        chunks, current = [], ''
        for line in (lines if lines else ['No members currently have this role.']):
            if len(current) + len(line) + 1 > 3800:
                chunks.append(current)
                current = ''
            current += ('\n' if current else '') + line
        if current:
            chunks.append(current)
        for index, chunk in enumerate(chunks):
            embed = discord.Embed(title=f'Role Dump: {role.name}', description=chunk,
                                  color=discord.Color.blurple())
            embed.set_footer(text=f'{len(members)} member(s) • Part {index + 1}/{len(chunks)}')
            await ctx.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())

    @commands.hybrid_command(name='ping', description='Show bot latency and response time.')
    async def ping(self, ctx):
        import time as _time
        started = _time.perf_counter()
        message = await ctx.send('🏓 Checking ping…')
        response_ms = (_time.perf_counter() - started) * 1000
        latency_ms = self.bot.latency * 1000
        embed = discord.Embed(title='🏓 Pong!', color=discord.Color.blurple())
        embed.add_field(name='WebSocket', value=f'`{latency_ms:.0f} ms`', inline=True)
        embed.add_field(name='Response', value=f'`{response_ms:.0f} ms`', inline=True)
        await message.edit(content=None, embed=embed)

    @commands.hybrid_command(name='setautorole')
    async def setautorole(self, ctx, role: discord.Role):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        if role.is_default() or role.managed: return await ctx.send('Choose a normal, assignable role.')
        me=ctx.guild.me
        if not me or not me.guild_permissions.manage_roles:
            return await ctx.send('❌ I need the **Manage Roles** permission before autorole can work.')
        if role >= me.top_role:
            return await ctx.send(f'❌ Move my bot role above **{role.name}** in Server Settings → Roles, then run `!setautorole` again.')
        self.setting(ctx.guild.id,'autorole_id',role.id)
        embed = discord.Embed(title='✅ Autorole Configured',
                              description=f'New members will receive **{role.name}** when the bot has permission and role hierarchy allows it.',
                              color=discord.Color.green())
        embed.add_field(name='Role', value=f'{role.name}', inline=True)
        embed.add_field(name='Role ID', value=f'`{role.id}`', inline=True)
        await ctx.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())

    @commands.hybrid_command(name='setstarboard')
    async def setstarboard(self, ctx, channel: discord.TextChannel):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        self.setting(ctx.guild.id,'starboard_channel',channel.id)
        await ctx.send(f'⭐ Starboard destination set to {channel.mention}. React with ⭐ to nominate messages.')

    @commands.hybrid_command(name='rradd', aliases=['reactionrole', 'rr'])
    async def rradd(self, ctx, message_id: int, emoji: str, role: discord.Role):
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'): return
        if not ctx.guild: return
        if role.is_default() or role.managed: return await ctx.send('Choose a normal, assignable role.')
        bot_member=ctx.guild.me
        if not bot_member or not bot_member.guild_permissions.manage_roles:
            return await ctx.send('❌ I need **Manage Roles** permission to assign reaction roles.')
        if role >= bot_member.top_role:
            return await ctx.send(f'❌ Move my bot role above **{role.name}** in Server Settings → Roles, then run `!rradd` again.')
        emoji=emoji.strip()
        try:
            msg=await ctx.channel.fetch_message(message_id)
            await msg.add_reaction(emoji)
        except discord.NotFound:
            return await ctx.send('❌ I could not find that message in this channel. Run `!reactionrole` in the same channel as the target message.')
        except discord.Forbidden:
            return await ctx.send('❌ I lack **View Channel**, **Read Message History**, or **Add Reactions** permission in this channel.')
        except discord.HTTPException as exc:
            # Discord error 10014 means the custom emoji is unknown/unavailable
            # to this bot (deleted emoji, typo, or emoji from an inaccessible server).
            if getattr(exc, 'code', None) == 10014:
                return await ctx.send(
                    '❌ **Unknown emoji.** Use a standard emoji such as `🎮`, or a custom emoji '
                    'that is available to this bot. For custom emoji, try pasting its full '
                    'Discord emoji (for example, `<:name:123456789012345678>`).'
                )
            return await ctx.send(
                f'❌ Discord rejected that reaction (HTTP {getattr(exc, "status", "unknown")}, '
                f'code {getattr(exc, "code", "unknown")}). Check the emoji and the bot’s '
                'Add Reactions permission.'
            )
        except (TypeError, ValueError) as exc:
            return await ctx.send(f'❌ Invalid emoji input: {exc}')
        with db() as c:
            c.execute('INSERT OR REPLACE INTO cv_reaction_roles VALUES(?,?,?,?,?)',(ctx.guild.id,msg.channel.id,msg.id,emoji,role.id))
        await ctx.send(f'✅ Reaction role configured: react with {emoji} on [this message]({msg.jump_url}) to receive {role.mention}.')

    @commands.hybrid_command(name='rrremove', aliases=['reactionroleremove'])
    async def rrremove(self, ctx, message_id: int, *, emoji: str):
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'): return
        if not ctx.guild: return
        with db() as c: cur=c.execute('DELETE FROM cv_reaction_roles WHERE guild_id=? AND message_id=? AND emoji=?',(ctx.guild.id,message_id,emoji))
        await ctx.send('✅ Reaction role mapping removed.' if cur.rowcount else 'Mapping not found.')

    @commands.hybrid_command(name='remind')
    async def remind(self, ctx, duration: str, *, reminder: str):
        """Set a reminder like !remind 10m drink water (s/m/h/d)."""
        m=re.fullmatch(r'(\d{1,5})(s|m|h|d)',duration.lower())
        if not m: return await ctx.send('Usage: `!remind 10m <reminder>`; units: s, m, h, d. Maximum: 30 days.')
        amount=int(m.group(1)); mult={'s':1,'m':60,'h':3600,'d':86400}[m.group(2)]; seconds=amount*mult
        if not 5<=seconds<=30*86400: return await ctx.send('Reminder must be 5 seconds to 30 days from now.')
        remind_at = int(time.time() + seconds)
        guild_id = ctx.guild.id if ctx.guild else 0
        source_message_id = getattr(getattr(ctx, 'message', None), 'id', 0) or 0
        with db() as c:
            c.execute('INSERT INTO cv_reminders(user_id,channel_id,remind_at,text,guild_id,message_id) VALUES(?,?,?,?,?,?)', (ctx.author.id, ctx.channel.id, remind_at, reminder[:1000], guild_id, source_message_id))
        await ctx.send(f'⏰ Reminder saved for **{reminder[:1000]}**  <t:{remind_at}:R>.')

    @commands.hybrid_command(name='automodword')
    async def automodword(self, ctx, action: str, *, word: str):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        action=action.lower()
        if action not in ('add','remove'): return await ctx.send('Usage: `!automodword add <word>` or `!automodword remove <word>`.')
        words=set((self.setting(ctx.guild.id,'blocked_words','') or '').split('|'))
        word=word.strip().lower()[:100]
        if not word: return await ctx.send('Provide a word or phrase.')
        if action=='add': words.add(word)
        else: words.discard(word)
        self.setting(ctx.guild.id,'blocked_words','|'.join(sorted(x for x in words if x)))
        await ctx.send(f'✅ Filter phrase {"added" if action=="add" else "removed"}.')

    @commands.hybrid_command(name='automodwords')
    async def automodwords(self, ctx):
        if not await self.require_dev(ctx): return
        if not ctx.guild: return
        words=[w for w in (self.setting(ctx.guild.id,'blocked_words','') or '').split('|') if w]
        await ctx.send('**Filtered phrases:** '+(', '.join(f'`{discord.utils.escape_markdown(w)}`' for w in words) if words else 'None configured.'))

    @commands.Cog.listener()
    async def on_member_update(self, before: discord.Member, after: discord.Member):
        """Revert self-service or other unauthorized nickname changes while frozen."""
        if before.nick == after.nick or after.bot:
            return
        with db() as c:
            freeze = c.execute('SELECT locked_nick FROM nick_freezes WHERE guild_id=? AND user_id=?', (after.guild.id, after.id)).fetchone()
        if not freeze:
            return
        locked_nick = freeze[0]
        if after.nick == locked_nick:
            return
        try:
            await after.edit(nick=locked_nick, reason='Enforcing server-specific nickname freeze')
        except (discord.Forbidden, discord.HTTPException):
            # Missing Manage Nicknames or role hierarchy can prevent enforcement; don't crash the bot.
            return

    @commands.hybrid_command(name='setnick')
    async def setnick(self, ctx, member: discord.Member, *, nickname: str = None):
        if not await self.require_permission(ctx, 'manage_nicknames', 'Manage Nicknames'): return
        if not ctx.guild:
            return await ctx.send('❌ This command only works in a server.')
        with db() as c:
            freeze = c.execute('SELECT freezer_id,locked_nick FROM nick_freezes WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id)).fetchone()
            if freeze and freeze[0] != ctx.author.id:
                return await ctx.send(f'❌ {member.mention} has a nickname freeze. Only the member who used `!nickfreeze` can change their nickname with `!setnick`.')
            # Keep the first pre-change nickname so a later command blacklist can restore it.
            if not freeze:
                c.execute('INSERT OR IGNORE INTO cv_nickname_history(guild_id,user_id,original_nick,changed_by,changed_at) VALUES(?,?,?,?,?)',
                          (ctx.guild.id, member.id, member.nick, ctx.author.id, int(time.time())))
            # Update the enforced nickname before editing so the gateway event recognizes this as authorized.
            if freeze:
                c.execute('UPDATE nick_freezes SET locked_nick=? WHERE guild_id=? AND user_id=?', (nickname, ctx.guild.id, member.id))
        try:
            await member.edit(nick=nickname, reason=f'Nickname change by {ctx.author} ({ctx.author.id})')
            await ctx.send(f'✅ Updated nickname for {member.mention}.')
        except discord.Forbidden:
            if freeze:
                with db() as c: c.execute('UPDATE nick_freezes SET locked_nick=? WHERE guild_id=? AND user_id=?', (freeze[1], ctx.guild.id, member.id))
            else:
                with db() as c: c.execute('DELETE FROM cv_nickname_history WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id))
            await ctx.send('❌ Discord denied the nickname change; check permissions and role hierarchy.')
        except discord.HTTPException as exc:
            if freeze:
                with db() as c: c.execute('UPDATE nick_freezes SET locked_nick=? WHERE guild_id=? AND user_id=?', (freeze[1], ctx.guild.id, member.id))
            else:
                with db() as c: c.execute('DELETE FROM cv_nickname_history WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id))
            await ctx.send(f'❌ Nickname change failed: `{exc}`')

    @commands.hybrid_command(name='nickfreeze', description='Freeze a member nickname so only you can change it.')
    @commands.guild_only()
    async def nickfreeze(self, ctx, member: discord.Member):
        if not await self.require_permission(ctx, 'manage_nicknames', 'Manage Nicknames'): return
        if member.id == ctx.author.id:
            return await ctx.send('❌ You cannot freeze your own nickname.')
        with db() as c:
            existing = c.execute('SELECT freezer_id FROM nick_freezes WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id)).fetchone()
            if existing:
                owner = ctx.guild.get_member(existing[0])
                owner_label = owner.mention if owner else f'`{existing[0]}`'
                return await ctx.send(f'❌ {member.mention} is already nickname-frozen by {owner_label}.')
            c.execute('INSERT INTO nick_freezes(guild_id,user_id,freezer_id,original_nick,locked_nick) VALUES(?,?,?,?,?)',
                      (ctx.guild.id, member.id, ctx.author.id, member.nick, member.nick))
        await ctx.send(f'🔒 Nickname frozen for {member.mention}. Only you can change it with `!setnick`; use `!nickreset {member.mention}` to restore their original nickname and remove the freeze.')

    @commands.hybrid_command(name='nickreset', description='Restore a member original nickname and remove nickname freeze.')
    @commands.guild_only()
    async def nickreset(self, ctx, member: discord.Member):
        if not await self.require_permission(ctx, 'manage_nicknames', 'Manage Nicknames'): return
        with db() as c:
            freeze = c.execute('SELECT freezer_id,original_nick FROM nick_freezes WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id)).fetchone()
        if not freeze:
            return await ctx.send(f'❌ {member.mention} does not have an active nickname freeze.')
        if freeze[0] != ctx.author.id:
            return await ctx.send('❌ Only the person who froze this member can reset their nickname and remove the freeze.')
        # Remove the freeze before restoring the nickname so the event listener won't re-freeze it.
        with db() as c:
            c.execute('DELETE FROM nick_freezes WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id))
        try:
            await member.edit(nick=freeze[1], reason=f'Nickname freeze reset by {ctx.author} ({ctx.author.id})')
        except discord.Forbidden:
            with db() as c:
                c.execute('INSERT OR REPLACE INTO nick_freezes(guild_id,user_id,freezer_id,original_nick,locked_nick) VALUES(?,?,?,?,?)', (ctx.guild.id, member.id, freeze[0], freeze[1], member.nick))
            return await ctx.send('❌ Discord denied the nickname reset; check permissions and role hierarchy. The freeze is still active.')
        except discord.HTTPException as exc:
            with db() as c:
                c.execute('INSERT OR REPLACE INTO nick_freezes(guild_id,user_id,freezer_id,original_nick,locked_nick) VALUES(?,?,?,?,?)', (ctx.guild.id, member.id, freeze[0], freeze[1], member.nick))
            return await ctx.send(f'❌ Nickname reset failed: `{exc}`. The freeze is still active.')
        with db() as c:
            c.execute('DELETE FROM cv_nickname_history WHERE guild_id=? AND user_id=?', (ctx.guild.id, member.id))
        await ctx.send(f'✅ {member.mention}’s original nickname has been restored and the freeze removed.')

    @commands.hybrid_command(name='roleadd')
    async def roleadd(self, ctx, member: discord.Member, role: discord.Role):
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'): return
        try:
            await member.add_roles(role, reason=f'PokéVanta developer action by {ctx.author} ({ctx.author.id})')
            await ctx.send(f'✅ Added {role.mention} to {member.mention}.')
        except discord.Forbidden: await ctx.send('❌ Discord denied the role change; check Manage Roles and role hierarchy.')

    @commands.command(name='roleall')
    @commands.guild_only()
    async def roleall(self, ctx, role: discord.Role, confirmation: str = None):
        """Add a role to every current server member. Usage: !roleall @Role confirm."""
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'):
            return

        guild = ctx.guild
        bot_member = guild.me or guild.get_member(self.bot.user.id)
        if role.is_default() or role.managed:
            return await ctx.send('❌ Choose a normal, assignable server role. @everyone and integration-managed roles cannot be mass-assigned.')
        if not bot_member or not bot_member.guild_permissions.manage_roles:
            return await ctx.send('❌ I need the **Manage Roles** permission to do this.')
        if role >= bot_member.top_role:
            return await ctx.send('❌ I cannot assign that role because it is equal to or higher than my highest role. Move my role above it first.')
        if guild.owner_id != ctx.author.id and role >= ctx.author.top_role:
            return await ctx.send('❌ You cannot mass-assign a role equal to or higher than your highest role.')

        if (confirmation or '').strip().lower() != 'confirm':
            return await ctx.send(
                f'⚠️ This will add {role.mention} to **every current server member**, including bots, who does not already have it.\n'
                f'Current server member count: **{guild.member_count or "unknown"}**.\n\n'
                f'To proceed, run `!roleall {role.id} confirm`.',
                allowed_mentions=discord.AllowedMentions.none()
            )

        status = await ctx.send(f'⏳ Fetching the current member list before assigning {role.mention}…',
                                 allowed_mentions=discord.AllowedMentions.none())
        try:
            # Fetch the full member list instead of relying on a possibly incomplete cache.
            members = [member async for member in guild.fetch_members(limit=None)]
        except (discord.Forbidden, discord.HTTPException) as exc:
            return await status.edit(content=(
                '❌ I could not fetch the complete server member list, so no mass role assignment was started. '
                f'Check the Server Members Intent and my permissions. (`{type(exc).__name__}`)'
            ))

        added = 0
        already_had = 0
        failed = 0
        for index, member in enumerate(members, start=1):
            if role in member.roles:
                already_had += 1
                continue
            try:
                await member.add_roles(role, reason=f'Mass role assignment by {ctx.author} ({ctx.author.id})')
                added += 1
            except discord.Forbidden:
                failed += 1
                # A hierarchy/permission rejection is unlikely to succeed for later members either.
                break
            except discord.HTTPException:
                failed += 1
            if index % 25 == 0:
                try:
                    await status.edit(content=f'⏳ Assigning {role.name}: **{index}/{len(members)}** checked · **{added}** added · **{already_had}** already had it · **{failed}** failed.')
                except discord.HTTPException:
                    pass
            # Keep requests sequential and gentle; discord.py also handles Discord rate limits.
            await asyncio.sleep(0.2)

        result = (f'✅ **Mass role assignment finished** for {role.mention}.\n'
                  f'• Members checked: **{min(len(members), added + already_had + failed)} / {len(members)}**\n'
                  f'• Role added: **{added}**\n'
                  f'• Already had role: **{already_had}**\n'
                  f'• Failed: **{failed}**')
        if added + already_had + failed < len(members):
            result += '\n⚠️ The assignment stopped early, likely because Discord rejected a role update. Check my role hierarchy and permissions.'
        await status.edit(content=result, allowed_mentions=discord.AllowedMentions.none())

    @commands.hybrid_command(name='roleremove')
    async def roleremove(self, ctx, member: discord.Member, role: discord.Role):
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'): return
        try:
            await member.remove_roles(role, reason=f'PokéVanta developer action by {ctx.author} ({ctx.author.id})')
            await ctx.send(f'✅ Removed {role.mention} from {member.mention}.')
        except discord.Forbidden: await ctx.send('❌ Discord denied the role change; check Manage Roles and role hierarchy.')

    @commands.hybrid_command(name='rolecreate', description='Create a server role with an optional colour name in angle brackets, e.g. <yellow>.')
    async def rolecreate(self, ctx, *, role_details: str):
        """Create a role: !rolecreate king of the world <yellow>."""
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'): return
        if not ctx.guild: return await ctx.send('❌ This command only works in a server.')

        role_details = role_details.strip()
        colour_names = {
            'default': discord.Color.default(),
            'white': discord.Color.from_rgb(255, 255, 255),
            'black': discord.Color.from_rgb(0, 0, 0),
            'red': discord.Color.from_rgb(237, 66, 69),
            'dark red': discord.Color.from_rgb(153, 0, 0),
            'orange': discord.Color.from_rgb(230, 126, 34),
            'gold': discord.Color.from_rgb(241, 196, 15),
            'yellow': discord.Color.from_rgb(255, 230, 0),
            'green': discord.Color.from_rgb(46, 204, 113),
            'dark green': discord.Color.from_rgb(0, 100, 0),
            'lime': discord.Color.from_rgb(166, 255, 0),
            'teal': discord.Color.from_rgb(26, 188, 156),
            'cyan': discord.Color.from_rgb(0, 220, 220),
            'blue': discord.Color.from_rgb(52, 152, 219),
            'dark blue': discord.Color.from_rgb(0, 51, 153),
            'navy': discord.Color.from_rgb(0, 0, 128),
            'purple': discord.Color.from_rgb(155, 89, 182),
            'violet': discord.Color.from_rgb(138, 43, 226),
            'magenta': discord.Color.from_rgb(255, 0, 255),
            'pink': discord.Color.from_rgb(255, 105, 180),
            'hot pink': discord.Color.from_rgb(255, 20, 147),
            'brown': discord.Color.from_rgb(139, 69, 19),
            'gray': discord.Color.from_rgb(128, 128, 128),
            'grey': discord.Color.from_rgb(128, 128, 128),
            'light gray': discord.Color.from_rgb(211, 211, 211),
            'light grey': discord.Color.from_rgb(211, 211, 211),
        }
        match = re.search(r'\s+<([^<>]+)>\s*$', role_details)
        colour_label = None
        if match:
            colour_label = match.group(1).strip().casefold()
            role_name = role_details[:match.start()].strip()
            if colour_label not in colour_names:
                choices = ', '.join(sorted(colour_names))
                return await ctx.send(f'❌ Unknown colour **{match.group(1).strip()}**. Try one of: {choices}.')
            role_color = colour_names[colour_label]
        else:
            role_name = role_details
            role_color = discord.Color.default()

        if not role_name or len(role_name) > 100:
            return await ctx.send('❌ Role names must be between 1 and 100 characters. Example: `!rolecreate king of the world <yellow>`.')
        try:
            role = await ctx.guild.create_role(name=role_name, color=role_color, reason=f'Role created by {ctx.author} ({ctx.author.id})')
            colour_text = f' with **{colour_label}** colour' if colour_label else ' with the default colour'
            await ctx.send(f'✅ Created role {role.mention} (`{role.name}`){colour_text}.', allowed_mentions=discord.AllowedMentions.none())
        except discord.Forbidden:
            await ctx.send('❌ I cannot create roles. Give the bot Manage Roles permission and move its highest role above the roles it manages.')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Role creation failed: {type(exc).__name__}: {str(exc)[:180]}')

    @commands.hybrid_command(name='roledelete', description='Delete a server role by mention, ID, or exact name.')
    async def roledelete(self, ctx, *, role: str):
        """Delete a server role: !roledelete <role mention|ID|exact name>."""
        if not await self.require_permission(ctx, 'manage_roles', 'Manage Roles'): return
        if not ctx.guild: return await ctx.send('❌ This command only works in a server.')
        role_text = role.strip()
        target = None
        match = re.fullmatch(r'<@&?(\d+)>', role_text)
        if match:
            target = ctx.guild.get_role(int(match.group(1)))
        elif role_text.isdigit():
            target = ctx.guild.get_role(int(role_text))
        else:
            matches = [r for r in ctx.guild.roles if r.name.casefold() == role_text.casefold()]
            if len(matches) == 1:
                target = matches[0]
            elif len(matches) > 1:
                return await ctx.send('❌ More than one role has that name. Please use its mention or ID.')
        if target is None:
            return await ctx.send('❌ I could not find that role. Use its mention, ID, or exact name.')
        if target.is_default() or target.managed:
            return await ctx.send('❌ The @everyone role and integration-managed roles cannot be deleted.')
        bot_member = ctx.guild.me
        if bot_member and target >= bot_member.top_role:
            return await ctx.send('❌ That role is at or above my highest role. Move my bot role above it first.')
        try:
            role_name = target.name
            await target.delete(reason=f'Role deleted by {ctx.author} ({ctx.author.id})')
            await ctx.send(f'🗑️ Deleted role **{discord.utils.escape_markdown(role_name)}**.')
        except discord.Forbidden:
            await ctx.send('❌ I cannot delete that role. Check Manage Roles permission and the bot role hierarchy.')
        except discord.HTTPException as exc:
            await ctx.send(f'❌ Role deletion failed: {type(exc).__name__}: {str(exc)[:180]}')

    @commands.hybrid_command(name='announce')
    async def announce(self, ctx, channel: Optional[discord.TextChannel] = None):
        """Set up a match announcement by choosing two different roles and a time (IST)."""
        if not await self.require_dev(ctx): return
        if not ctx.guild:
            return await ctx.send('❌ This command only works in a server.')
        active = getattr(self.bot, 'active_match_announces', None)
        if active is None:
            self.bot.active_match_announces = {}
            active = self.bot.active_match_announces
        if ctx.guild.id in active:
            return await ctx.send('❌ A match announcement setup or scheduled match is already running here. Use `!cancel` first.')
        active[ctx.guild.id] = {'task': asyncio.current_task(), 'channel': None, 'locked': False, 'cancelled': False}
        target_channel = channel or ctx.channel
        if not isinstance(target_channel, discord.TextChannel):
            return await ctx.send('❌ Please use a text channel.')

        selection_done = asyncio.Event()

        class MatchRoleSelect(discord.ui.RoleSelect):
            def __init__(self, step):
                super().__init__(placeholder='Choose a role…', min_values=1, max_values=1)
                self.step = step

            async def callback(self, interaction: discord.Interaction):
                if interaction.user.id != ctx.author.id:
                    return await interaction.response.send_message('Only the person who started this setup can choose roles.', ephemeral=True)
                role = self.values[0]
                if role.is_default() or role.managed:
                    return await interaction.response.send_message('Please choose a regular server role.', ephemeral=True)

                current_view = self.view
                if self.step == 1:
                    current_view.first_role = role
                    current_view.clear_items()
                    current_view.add_item(discord.ui.Button(label=f'First role: {role.name}'[:80], style=discord.ButtonStyle.secondary, disabled=True))
                    current_view.add_item(ChooseSecondRoleButton())
                    await interaction.response.edit_message(
                        content=f'First role selected: **{discord.utils.escape_markdown(role.name)}**\\nNow press **Choose second role**. The first role cannot be selected again.',
                        view=current_view
                    )
                    return

                if current_view.first_role and role.id == current_view.first_role.id:
                    return await interaction.response.send_message('That role is already selected. Choose a different role.', ephemeral=True)
                current_view.second_role = role
                selection_done.set()
                current_view.stop()
                await interaction.response.edit_message(
                    content=f'✅ Roles selected: **{discord.utils.escape_markdown(current_view.first_role.name)}** vs **{discord.utils.escape_markdown(role.name)}**\\nI will now ask for the match time in chat.',
                    view=None
                )

        class ChooseSecondRoleButton(discord.ui.Button):
            def __init__(self):
                super().__init__(label='Choose second role', style=discord.ButtonStyle.primary)

            async def callback(self, interaction: discord.Interaction):
                if interaction.user.id != ctx.author.id:
                    return await interaction.response.send_message('Only the person who started this setup can choose roles.', ephemeral=True)
                current_view = self.view
                current_view.clear_items()
                current_view.add_item(MatchRoleSelect(2))
                await interaction.response.edit_message(
                    content=f'First role: {current_view.first_role.mention}\\nChoose a different role for the second team.',
                    view=current_view
                )

        class MatchRoleView(discord.ui.View):
            def __init__(self):
                super().__init__(timeout=180)
                self.first_role = None
                self.second_role = None
                self.add_item(StartChooseFirstRoleButton())

        class StartChooseFirstRoleButton(discord.ui.Button):
            def __init__(self):
                super().__init__(label='Choose first role', style=discord.ButtonStyle.primary, emoji='⚔️')

            async def callback(self, interaction: discord.Interaction):
                if interaction.user.id != ctx.author.id:
                    return await interaction.response.send_message('Only the person who started this setup can choose roles.', ephemeral=True)
                current_view = self.view
                current_view.clear_items()
                current_view.add_item(MatchRoleSelect(1))
                await interaction.response.edit_message(content='Choose the first team role:', view=current_view)

        view = MatchRoleView()
        msg = await ctx.send('⚔️ **Match announcement setup**\nPress the button to choose the first team role.', view=view)
        view.message = msg

        try:
            await asyncio.wait_for(selection_done.wait(), timeout=180)
            def check(message):
                return message.author.id == ctx.author.id and message.channel.id == ctx.channel.id
            await ctx.send('🕒 Send the match time in chat using **HH:MM** (24-hour format, IST), for example `20:30`.')
            time_message = await self.bot.wait_for('message', check=check, timeout=180)
            raw_time = time_message.content.strip()
            match = re.fullmatch(r'([01]?\d|2[0-3]):([0-5]\d)', raw_time)
            if not match:
                return await ctx.send('❌ Invalid time. Run `!announce` again and enter the time as `HH:MM`, in IST.')
            hour, minute = int(match.group(1)), int(match.group(2))
            ist = ZoneInfo('Asia/Kolkata')
            now = datetime.now(ist)
            starts = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
            if starts <= now:
                starts += timedelta(days=1)
            starts_at = int(starts.timestamp())
            if not view.first_role or not view.second_role:
                return await ctx.send('❌ Role selection was not completed. Run `!announce` again.')
            embed = discord.Embed(title='⚔️ Match timings:', color=discord.Color.blurple())
            embed.description = (f'**Teams:** {view.first_role.mention} vs {view.second_role.mention}\n'
                                 f'**Match time:** <t:{starts_at}:F>\n<t:{starts_at}:R>')
            # Lock first, then post the scheduled announcement. Role pings happen only in this announcement.
            # Lock the announcement channel immediately after posting the match notice.
            # Only change @everyone's send_messages overwrite; leave other channel permissions intact.
            everyone_role = ctx.guild.default_role
            await target_channel.set_permissions(
                everyone_role,
                send_messages=False,
                reason=f'Match scheduled by {ctx.author} ({ctx.author.id}); lock until match time'
            )
            active[ctx.guild.id]['channel'] = target_channel
            active[ctx.guild.id]['locked'] = True
            await target_channel.send(content=f'{view.first_role.mention} {view.second_role.mention}', embed=embed, allowed_mentions=discord.AllowedMentions(roles=True, users=False, everyone=False))
            await asyncio.sleep(max(0, starts_at - int(time.time())))
            # Open the channel when the scheduled match time arrives.
            await target_channel.set_permissions(
                everyone_role,
                send_messages=None,
                reason='Scheduled match time reached; restoring match channel permissions'
            )
            active[ctx.guild.id]['locked'] = False
            await target_channel.send(
                f'🔓 The match channel is now open!\n⚔️ **Match time — gather here!** The match starts now.\n<t:{starts_at}:F>\n{view.first_role.mention} {view.second_role.mention}',
                allowed_mentions=discord.AllowedMentions(roles=True, users=False, everyone=False)
            )
        except asyncio.TimeoutError:
            await ctx.send('⌛ Match setup timed out. Run `!announce` to try again.')
        except asyncio.CancelledError:
            state = active.get(ctx.guild.id, {})
            locked_channel = state.get('channel')
            if state.get('locked') and locked_channel:
                try:
                    await locked_channel.set_permissions(ctx.guild.default_role, send_messages=None, reason='Match cancelled by command')
                    await locked_channel.send('🛑 The scheduled match was cancelled. Channel permissions have been restored.', allowed_mentions=discord.AllowedMentions.none())
                except discord.HTTPException:
                    pass
            raise
        except discord.Forbidden:
            await ctx.send('❌ I cannot manage channel permissions or send messages there. Check my Manage Channels, View Channel and Send Messages permissions.')
        finally:
            state = getattr(self.bot, 'active_match_announces', {}).get(ctx.guild.id)
            if state and state.get('task') is asyncio.current_task():
                getattr(self.bot, 'active_match_announces', {}).pop(ctx.guild.id, None)

    @commands.Cog.listener()
    async def on_member_join(self, member):
        if member.bot: return
        with db() as c: settings=dict(c.execute('SELECT key,value FROM cv_settings WHERE guild_id=?',(member.guild.id,)).fetchall())
        role_id=settings.get('autorole_id')
        if role_id:
            role=member.guild.get_role(int(role_id))
            if role and not role.managed:
                bot_member = member.guild.me
                if not bot_member or not bot_member.guild_permissions.manage_roles:
                    print(f'[AUTOROLE SKIPPED] guild={member.guild.id}: bot is missing Manage Roles permission')
                elif role >= bot_member.top_role:
                    print(f'[AUTOROLE SKIPPED] guild={member.guild.id}: role {role.id} is at/above the bot top role')
                else:
                    try:
                        await member.add_roles(role,reason='Configured PokéVanta autorole')
                    except (discord.Forbidden,discord.HTTPException) as exc:
                        print(f'[AUTOROLE ERROR] guild={member.guild.id} member={member.id} role={role.id}: {type(exc).__name__}: {exc}')
        channel_id=settings.get('welcome_channel'); channel=member.guild.get_channel(int(channel_id)) if channel_id else None
        if channel:
            template=settings.get('welcome_message','Welcome {user} to {server}!')
            text=template.replace('{user}',member.mention).replace('{server}',member.guild.name).replace('{member_count}',str(member.guild.member_count))
            # Keep URLs out of the visible welcome copy; configured artwork is shown as a thumbnail.
            text=re.sub(r'https?://\S+', '', text).strip()
            if not text:
                text='Make yourself at home and check out the server channels!'
            # Carl-bot-inspired layout: greeting line, server identity, decorated body and closing line.
            welcome = discord.Embed(
                description=(
                    '**WELCOME TO OUR SERVER ✨🌸**\n'
                    '━━━━━━━━━━━━━━━━━━━━\n\n'
                    f'{text[:3000]}\n\n'
                    '━━━━━━━━━━━━━━━━━━━━\n\n'
                    'Have a good time in the server!'
                ),
                color=discord.Color.from_rgb(88, 101, 242)
            )
            if member.guild.icon:
                welcome.set_author(name=member.guild.name, icon_url=member.guild.icon.url)
            else:
                welcome.set_author(name=member.guild.name)
            art=(settings.get('welcome_gif') or '').strip()
            if art and art.startswith(('https://','http://')):
                try: welcome.set_thumbnail(url=art)
                except (TypeError, ValueError): pass
            try:
                await channel.send(
                    content=f'Hello, {member.mention}. Welcome to {member.guild.name}.',
                    embed=welcome,
                    allowed_mentions=discord.AllowedMentions(users=True,roles=False,everyone=False)
                )
            except discord.HTTPException as exc:
                print(f'Welcome media/message send failed in guild {member.guild.id}: {type(exc).__name__}: {exc}')
        log_id=settings.get('log_channel'); log=member.guild.get_channel(int(log_id)) if log_id else None
        if log:
            try: await log.send(embed=discord.Embed(description=f'📥 {member.mention} joined the server.',color=discord.Color.green()))
            except discord.HTTPException: pass

    @commands.Cog.listener()
    async def on_member_remove(self, member):
        with db() as c: settings=dict(c.execute('SELECT key,value FROM cv_settings WHERE guild_id=?',(member.guild.id,)).fetchall())
        channel_id=settings.get('goodbye_channel'); channel=member.guild.get_channel(int(channel_id)) if channel_id else None
        if channel:
            text=settings.get('goodbye_message','Goodbye {user}!').replace('{user}',str(member)).replace('{server}',member.guild.name).replace('{member_count}',str(member.guild.member_count))
            try: await channel.send(text[:1900],allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException: pass
        log_id=settings.get('log_channel'); log=member.guild.get_channel(int(log_id)) if log_id else None
        if log:
            try: await log.send(embed=discord.Embed(description=f'📤 **{discord.utils.escape_markdown(str(member))}** left the server. ID: `{member.id}`',color=discord.Color.orange()))
            except discord.HTTPException: pass

    @commands.Cog.listener()
    async def on_message(self, message):
        if message.author.bot or not message.guild: return
        # Simple configurable phrase filter; this does not replace Discord AutoMod.
        words=(self.setting(message.guild.id,'blocked_words','') or '').split('|')
        content=message.content.casefold()
        if words and any(w and w.casefold() in content for w in words):
            try: await message.delete()
            except (discord.Forbidden,discord.NotFound,discord.HTTPException): pass
            return
        # Saved custom commands are invoked by their exact prefix name.
        if content.startswith(PREFIX) and len(content)>1:
            name=content[1:].split()[0].lower()
            with db() as c: row=c.execute('SELECT response FROM cv_custom_commands WHERE guild_id=? AND name=?',(message.guild.id,name)).fetchone()
            if row:
                try: await message.channel.send(row[0][:1900],allowed_mentions=discord.AllowedMentions.none())
                except discord.HTTPException: pass

    @commands.Cog.listener()
    async def on_raw_reaction_add(self, payload):
        if payload.guild_id is None or (self.bot.user and payload.user_id==self.bot.user.id): return
        emoji=str(payload.emoji)
        with db() as c:
            rr=c.execute('SELECT role_id FROM cv_reaction_roles WHERE guild_id=? AND message_id=? AND emoji=?',(payload.guild_id,payload.message_id,emoji)).fetchone()
            starboard=c.execute('SELECT value FROM cv_settings WHERE guild_id=? AND key=?',(payload.guild_id,'starboard_channel')).fetchone()
        guild=self.bot.get_guild(payload.guild_id)
        if not guild: return
        if rr:
            member=guild.get_member(payload.user_id)
            if member is None:
                try:
                    member=await guild.fetch_member(payload.user_id)
                except (discord.NotFound,discord.Forbidden,discord.HTTPException):
                    member=None
            role=guild.get_role(rr[0])
            if member and role and not member.bot:
                try:
                    await member.add_roles(role,reason='Configured reaction role')
                except (discord.Forbidden,discord.HTTPException) as exc:
                    print(f'[REACTION ROLE ADD ERROR] guild={payload.guild_id} role={rr[0]} user={payload.user_id}: {type(exc).__name__}: {exc}')
        if emoji=='⭐' and starboard:
            try:
                channel=guild.get_channel(int(starboard[0])); source=guild.get_channel(payload.channel_id)
                if not channel or not source: return
                msg=await source.fetch_message(payload.message_id)
                count=next((r.count for r in msg.reactions if str(r.emoji)=='⭐'),0)
                if count>=3 and source.id!=channel.id:
                    with db() as c: exists=c.execute('SELECT 1 FROM cv_starboard WHERE message_id=?',(msg.id,)).fetchone()
                    if not exists:
                        embed=discord.Embed(description=msg.content[:3500] or '*No text content*',color=discord.Color.gold())
                        embed.set_author(name=str(msg.author),icon_url=msg.author.display_avatar.url)
                        embed.add_field(name='Source',value=f'[Jump to message]({msg.jump_url}) • ⭐ {count}')
                        if msg.attachments: embed.set_image(url=msg.attachments[0].url)
                        await channel.send(embed=embed,allowed_mentions=discord.AllowedMentions.none())
                        with db() as c: c.execute('INSERT OR REPLACE INTO cv_starboard VALUES(?,?,?,?)',(msg.id,guild.id,channel.id,count))
            except (discord.HTTPException,discord.Forbidden,discord.NotFound): pass

    @commands.Cog.listener()
    async def on_raw_reaction_remove(self, payload):
        if payload.guild_id is None: return
        with db() as c: rr=c.execute('SELECT role_id FROM cv_reaction_roles WHERE guild_id=? AND message_id=? AND emoji=?',(payload.guild_id,payload.message_id,str(payload.emoji))).fetchone()
        if not rr: return
        guild=self.bot.get_guild(payload.guild_id)
        member=guild.get_member(payload.user_id) if guild else None
        if guild and member is None:
            try:
                member=await guild.fetch_member(payload.user_id)
            except (discord.NotFound,discord.Forbidden,discord.HTTPException):
                member=None
        role=guild.get_role(rr[0]) if guild else None
        if member and role:
            try:
                await member.remove_roles(role,reason='Configured reaction role removed')
            except (discord.Forbidden,discord.HTTPException) as exc:
                print(f'[REACTION ROLE REMOVE ERROR] guild={payload.guild_id} role={rr[0]} user={payload.user_id}: {type(exc).__name__}: {exc}')

    @commands.Cog.listener()
    async def on_message_edit(self, before, after):
        if not before.guild or before.author.bot or before.content==after.content: return
        log_id=self.setting(before.guild.id,'log_channel')
        channel=before.guild.get_channel(int(log_id)) if log_id else None
        if channel:
            e=discord.Embed(title='✏️ Message edited',description=f'Author: {before.author.mention}\n[Jump to edited message]({after.jump_url})',color=discord.Color.orange())
            e.add_field(name='Before',value=before.content[:900] or '*empty*',inline=False); e.add_field(name='After',value=after.content[:900] or '*empty*',inline=False)
            try: await channel.send(embed=e,allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException: pass

    @commands.Cog.listener()
    async def on_message_delete(self, message):
        if not message.guild or message.author.bot: return
        log_id=self.setting(message.guild.id,'log_channel'); channel=message.guild.get_channel(int(log_id)) if log_id else None
        if channel:
            e=discord.Embed(title='🗑️ Message deleted',description=f'Author: {message.author.mention}\nChannel: {message.channel.mention}',color=discord.Color.red())
            if message.content: e.add_field(name='Content',value=message.content[:1000],inline=False)
            try: await channel.send(embed=e,allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException: pass


    # Persistent reaction-based giveaways. Durations accept s/m/h/d (e.g. 30m, 2h, 1d).
    def _parse_giveaway_duration(self, value):
        match = re.fullmatch(r'\s*(\d+)\s*([smhd])\s*', value.lower())
        if not match:
            return None
        amount = int(match.group(1))
        seconds = amount * {'s': 1, 'm': 60, 'h': 3600, 'd': 86400}[match.group(2)]
        return seconds if 10 <= seconds <= 30 * 86400 else None

    async def _giveaway_participants(self, channel, message_id):
        try:
            message = await channel.fetch_message(int(message_id))
        except (discord.NotFound, discord.Forbidden, discord.HTTPException, ValueError):
            return None, None
        reaction = discord.utils.get(message.reactions, emoji='🎉')
        if reaction is None:
            return message, []
        users = []
        try:
            async for user in reaction.users(limit=None):
                if not user.bot:
                    users.append(user)
        except (discord.Forbidden, discord.HTTPException):
            return message, None
        return message, users

    async def _finish_giveaway(self, ctx, row, reroll=False):
        giveaway_id, guild_id, channel_id, message_id, prize, host_id, ends_at, winners_count, ended = row
        channel = self.bot.get_channel(channel_id)
        if channel is None:
            try:
                channel = await self.bot.fetch_channel(channel_id)
            except (discord.NotFound, discord.Forbidden, discord.HTTPException):
                return await ctx.send('❌ I cannot access the giveaway channel. Check my View Channel and Read Message History permissions.')
        message, participants = await self._giveaway_participants(channel, message_id)
        if message is None:
            return await ctx.send('❌ I cannot find that giveaway message. It may have been deleted, or I lack channel permissions.')
        if participants is None:
            return await ctx.send('❌ I could not read giveaway reactions. Check my Read Message History permission.')
        if not participants:
            winners = []
        else:
            winners = random.sample(participants, min(max(1, winners_count), len(participants)))
        if not reroll and not ended:
            with db() as c:
                c.execute('UPDATE cv_giveaways SET ended=1 WHERE id=?', (giveaway_id,))
        if winners:
            winner_text = ', '.join(user.mention for user in winners)
            result = f'🎉 Congratulations {winner_text}! You won **{prize}**!'
        else:
            result = f'🎉 Giveaway for **{prize}** ended with no valid entries.'
        try:
            await channel.send(result, allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False))
        except discord.HTTPException:
            return await ctx.send('⚠️ I selected the winner(s), but could not post in the giveaway channel.')
        return await ctx.send(('🔄 Giveaway rerolled.' if reroll else '✅ Giveaway ended.') + f' Message ID: `{message_id}`')

    def _can_use_nuke_tools(self, ctx):
        perms = ctx.author.guild_permissions
        configured_role_id = self.setting(ctx.guild.id, 'nuke_role_id')
        if configured_role_id:
            configured_role = ctx.guild.get_role(int(configured_role_id))
            if configured_role is None:
                self.setting(ctx.guild.id, 'nuke_role_id', '')
                configured_role_id = None
            elif not (perms.administrator or any(role.id == configured_role.id for role in getattr(ctx.author, 'roles', []))):
                return False, f'❌ Only members with {configured_role.mention} (or a server Administrator) can use this command.'
        if not configured_role_id and not (perms.administrator or perms.manage_channels):
            return False, '❌ You need **Manage Channels** or **Administrator** permission to use this command.'
        return True, None

    @commands.command(name='nuke')
    @commands.guild_only()
    async def nuke_channel(self, ctx, channel: discord.TextChannel = None):
        """Recreate one text channel after explicit confirmation. Usage: !nuke [#channel]."""
        guild = ctx.guild
        channel = channel or (ctx.channel if isinstance(ctx.channel, discord.TextChannel) else None)
        if channel is None or channel.guild.id != guild.id:
            return await ctx.send('❌ Choose a text channel in this server. Usage: `!nuke [#channel]`')
        perms = ctx.author.guild_permissions
        configured_role_id = self.setting(guild.id, 'nuke_role_id')
        if configured_role_id:
            configured_role = guild.get_role(int(configured_role_id))
            if configured_role is None:
                self.setting(guild.id, 'nuke_role_id', '')
                configured_role_id = None
            elif not (perms.administrator or any(role.id == configured_role.id for role in getattr(ctx.author, 'roles', []))):
                return await ctx.send(f'❌ Only members with {configured_role.mention} (or a server Administrator) can use `!nuke`.')
        if not configured_role_id and not (perms.administrator or perms.manage_channels):
            return await ctx.send('❌ You need **Manage Channels** or **Administrator** permission to use this command.')
        bot_member = guild.me
        if bot_member is None or not bot_member.guild_permissions.manage_channels:
            return await ctx.send('❌ I need **Manage Channels** permission to recreate a channel.')
        prompt = await ctx.send(
            f'⚠️ **Confirm channel reset**\nThis will replace {channel.mention} with a fresh copy. '
            'Messages in the old channel will not be copied and will be lost.\n'
            'Type `confirm` within 20 seconds to continue, or `cancel` to stop.',
            allowed_mentions=discord.AllowedMentions.none()
        )

        def check(message):
            return (message.author.id == ctx.author.id and message.channel.id == ctx.channel.id
                    and message.guild and message.guild.id == guild.id
                    and message.content.lower().strip() in {'confirm', 'cancel'})
        try:
            response = await self.bot.wait_for('message', check=check, timeout=20.0)
        except asyncio.TimeoutError:
            return await prompt.edit(content='⌛ Channel reset cancelled: confirmation timed out.')
        if response.content.lower().strip() != 'confirm':
            return await prompt.edit(content='✅ Channel reset cancelled.')
        try:
            position = channel.position
            new_channel = await channel.clone(reason=f'Channel reset requested by {ctx.author} ({ctx.author.id})')
            await new_channel.edit(position=position, reason='Keep channel in its original position after reset')
            await channel.delete(reason=f'Channel reset requested by {ctx.author} ({ctx.author.id})')
            await new_channel.send(
                f'♻️ Channel reset by {ctx.author.mention}. This is a fresh channel; previous messages were not copied.',
                allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False)
            )
            await prompt.edit(content=f'✅ Successfully reset **#{new_channel.name}**. The old channel history was not copied.')
            await self._log_admin_action(guild, 'Channel Reset', f'**Moderator:** {ctx.author.mention} (`{ctx.author.id}`)\n**Old channel:** #{channel.name} (`{channel.id}`)\n**New channel:** {new_channel.mention} (`{new_channel.id}`)')
        except discord.Forbidden:
            await prompt.edit(content='❌ I lack permission to clone, edit, delete, or send in that channel. Check my channel permissions.')
        except discord.HTTPException as exc:
            await prompt.edit(content=f'❌ Discord rejected the channel reset ({type(exc).__name__}). Check my channel permissions and try again.')

    async def _log_admin_action(self, guild, title, description):
        """Send a concise administrative audit entry to this server's configured !setlog channel."""
        try:
            log_id = self.setting(guild.id, 'log_channel')
            log_channel = guild.get_channel(int(log_id)) if log_id else None
            if log_channel:
                embed = discord.Embed(title=f'🛡️ {title}', description=description[:3500],
                                      color=discord.Color.orange(), timestamp=discord.utils.utcnow())
                embed.set_footer(text=f'Server: {guild.name} • {guild.id}')
                await log_channel.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())
        except (ValueError, discord.HTTPException, AttributeError) as exc:
            print(f'[ADMIN AUDIT LOG ERROR] {type(exc).__name__}: {exc}')

    @commands.command(name='setnukerole')
    @commands.guild_only()
    async def set_nuke_role(self, ctx, *, role: str = None):
        """Restrict !nuke to a specific role. Usage: !setnukerole @Role; !setnukerole off."""
        if not (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild):
            return await ctx.send('❌ You need **Manage Server** or **Administrator** permission to configure the nuke role.')
        if not role:
            current = self.setting(ctx.guild.id, 'nuke_role_id')
            current_role = ctx.guild.get_role(int(current)) if current and current.isdigit() else None
            return await ctx.send(f'Current nuke role: {current_role.mention if current_role else "not configured"}. Usage: `!setnukerole @Role` or `!setnukerole off`.')
        role_text = role.strip()
        if role_text.lower() in {'off', 'disable', 'none'}:
            self.setting(ctx.guild.id, 'nuke_role_id', '')
            return await ctx.send('✅ Nuke role restriction disabled. `!nuke` now requires Manage Channels or Administrator.')
        match = re.fullmatch(r'<@&(\d+)>', role_text)
        target = ctx.guild.get_role(int(match.group(1))) if match else (ctx.guild.get_role(int(role_text)) if role_text.isdigit() else None)
        if target is None:
            matches = [r for r in ctx.guild.roles if r.name.casefold() == role_text.casefold()]
            target = matches[0] if len(matches) == 1 else None
        if target is None:
            return await ctx.send('❌ I could not find that role. Use a role mention, role ID, or exact role name.')
        if target.is_default() or target.managed:
            return await ctx.send('❌ Choose a normal server role, not @everyone or an integration-managed role.')
        self.setting(ctx.guild.id, 'nuke_role_id', target.id)
        await ctx.send(f'✅ `!nuke` is now restricted to {target.mention} and server Administrators.', allowed_mentions=discord.AllowedMentions.none())
        await self._log_admin_action(ctx.guild, 'Nuke Role Updated', f'**Changed by:** {ctx.author.mention} (`{ctx.author.id}`)\n**Allowed role:** {target.name} (`{target.id}`)')

    @commands.command(name='rolewipe')
    @commands.guild_only()
    async def rolewipe_review(self, ctx):
        """Review roles that the bot could manage; this command does not delete roles."""
        if not (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_roles):
            return await ctx.send('❌ You need **Manage Roles** or **Administrator** permission to review roles.')
        bot_member = ctx.guild.me
        if not bot_member or not bot_member.guild_permissions.manage_roles:
            return await ctx.send('❌ I need **Manage Roles** permission to inspect manageable roles.')
        manageable = [r for r in reversed(ctx.guild.roles) if not r.is_default() and not r.managed and r < bot_member.top_role]
        if not manageable:
            return await ctx.send('No manageable roles found below my highest role.')
        lines = [f'• {discord.utils.escape_markdown(r.name)} — `{r.id}`' for r in manageable[:40]]
        extra = f'\n…and {len(manageable) - 40} more.' if len(manageable) > 40 else ''
        embed = discord.Embed(title='🧾 Role Review (No Changes Made)',
                              description='This is a review-only list. No roles were deleted.\n\n' + '\n'.join(lines) + extra,
                              color=discord.Color.blurple())
        embed.set_footer(text=f'{len(manageable)} manageable role(s) • Use !roledelete for an individual role')
        await ctx.send(embed=embed)

    @commands.command(name='serverraid')
    @commands.guild_only()
    async def serverraid_control(self, ctx, action: str = 'start', *, note: str = ''):
        """Clean a small amount of recent user-message history across text channels. Usage: !serverraid start|stop|status."""
        guild = ctx.guild
        perms = ctx.author.guild_permissions
        if not (perms.administrator or perms.manage_guild):
            return await ctx.send('❌ You need **Manage Server** or **Administrator** permission to run serverraid.')

        action = action.lower().strip()
        if action not in {'start', 'stop', 'status'}:
            return await ctx.send('Usage: `!serverraid start`, `!serverraid stop`, or `!serverraid status`.')

        # Shared in-memory state lets !serverraid stop interrupt an active run.
        if not hasattr(self, '_serverraid_cleanup_stop'):
            self._serverraid_cleanup_stop = {}
        if not hasattr(self, '_serverraid_cleanup_active'):
            self._serverraid_cleanup_active = {}
        stop_flags = self._serverraid_cleanup_stop
        active_flags = self._serverraid_cleanup_active
        guild_id = guild.id

        if action == 'status':
            if active_flags.get(guild_id, False):
                return await ctx.send('🧹 Serverraid cleanup is **running**. Use `!serverraid stop` to stop it.')
            return await ctx.send('ℹ️ Serverraid cleanup is **not running**. Use `!serverraid start` to clean up to 25 recent user messages in each text channel.')

        if action == 'stop':
            if not active_flags.get(guild_id, False):
                return await ctx.send('ℹ️ No serverraid cleanup is currently running.')
            stop_flags[guild_id] = True
            return await ctx.send('🛑 Stop requested. The cleanup will stop after the current channel finishes.')

        if active_flags.get(guild_id, False):
            return await ctx.send('⚠️ Serverraid cleanup is already running in this server. Use `!serverraid stop` to stop it.')

        bot_member = guild.me
        if bot_member is None:
            return await ctx.send('❌ I could not verify my server permissions.')

        channels = list(guild.text_channels)
        if not channels:
            return await ctx.send('ℹ️ This server has no text channels to clean.')

        status = await ctx.send(
            f'🧹 **Serverraid cleanup started.** Processing {len(channels)} text channels automatically; '
            'up to **25 recent user messages per channel** will be removed. Use `!serverraid stop` to stop.'
        )
        active_flags[guild_id] = True
        stop_flags[guild_id] = False
        processed = 0
        cleaned_channels = 0
        deleted_total = 0
        skipped = 0
        failed = 0
        try:
            for index, channel in enumerate(channels, start=1):
                if stop_flags.get(guild_id, False):
                    break
                channel_perms = channel.permissions_for(bot_member)
                if not (channel_perms.view_channel and channel_perms.read_message_history and channel_perms.manage_messages):
                    skipped += 1
                    processed += 1
                    continue
                try:
                    # Preserve bot messages (including this progress message) and only
                    # remove a bounded number of recent user messages in each channel.
                    deleted = await channel.purge(
                        limit=50000,
                        bulk=True,
                        check=lambda message: message.author.bot is False,
                        reason=f'Serverraid bounded cleanup requested by {ctx.author} ({ctx.author.id})'
                    )
                    deleted_total += len(deleted)
                    if deleted:
                        cleaned_channels += 1
                except (discord.Forbidden, discord.HTTPException):
                    failed += 1
                processed += 1
                # Edit one progress message rather than spamming every channel.
                if index == len(channels) or index % 5 == 0:
                    try:
                        await status.edit(content=(
                            f'🧹 **Serverraid cleanup running:** {processed}/{len(channels)} channels checked. '
                            f'Messages removed: **{deleted_total}** • Skipped: **{skipped}** • Errors: **{failed}**. '
                            'Use `!serverraid stop` to stop after the current channel.'
                        ))
                    except discord.HTTPException:
                        pass
            stopped = stop_flags.get(guild_id, False)
            final_state = 'stopped' if stopped else 'completed'
            try:
                await status.edit(content=(
                    f'{"🛑" if stopped else "✅"} **Serverraid cleanup {final_state}.** '
                    f'Channels checked: **{processed}/{len(channels)}** • Channels with messages removed: **{cleaned_channels}** '
                    f'• Messages removed: **{deleted_total}** • Skipped (permissions): **{skipped}** • Errors: **{failed}**. '
                    'This only removes up to 25 recent user messages per channel; channels, roles, and settings were left intact.'
                ))
            except discord.HTTPException:
                pass
            await self._log_admin_action(
                guild,
                'Serverraid Bounded Message Cleanup',
                f'**Requested by:** {ctx.author} (`{ctx.author.id}`)\n'
                f'**State:** {final_state}\n**Channels checked:** {processed}/{len(channels)}\n'
                f'**Channels cleaned:** {cleaned_channels}\n**Messages removed:** {deleted_total}\n'
                f'**Skipped:** {skipped}\n**Errors:** {failed}'
            )
        finally:
            active_flags[guild_id] = False
            stop_flags[guild_id] = False

    @commands.command(name='giveaway', aliases=['gstart', 'giveawaystart', 'gstartgiveaway'])
    @commands.guild_only()
    async def giveaway_start(self, ctx, duration: str = None, winners: int = 1, *, prize: str = None):
        """Start a reaction giveaway. Usage: !giveaway <duration> <winner_count> <prize>; duration examples: 30m, 2h, 1d."""
        if not duration or not prize:
            return await ctx.send('Usage: `!giveaway <duration> <winner_count> <prize>` — example: `!giveaway 2h 1 Nitro`')
        seconds = self._parse_giveaway_duration(duration)
        if seconds is None:
            return await ctx.send('❌ Invalid duration. Use `10s`, `30m`, `2h`, or `1d` (10 seconds to 30 days).')
        if not 1 <= winners <= 20:
            return await ctx.send('❌ Winner count must be between 1 and 20.')
        if not ctx.guild or not (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild):
            return await ctx.send('❌ Giveaway commands require **Manage Server** or **Administrator** permission in this server.')
        ends_at = int(time.time()) + seconds
        embed = discord.Embed(title='🎉 GIVEAWAY', description=f'**Prize:** {discord.utils.escape_markdown(prize)[:200]}\n**Host:** {ctx.author.mention}\n**Winners:** {winners}\n**Ends:** <t:{ends_at}:R>\n\nReact with 🎉 to enter!', color=discord.Color.gold())
        embed.set_footer(text='PokéVanta Giveaways')
        try:
            message = await ctx.send(embed=embed, allowed_mentions=discord.AllowedMentions(users=True, roles=False, everyone=False))
            await message.add_reaction('🎉')
        except discord.HTTPException:
            return await ctx.send('❌ I could not create the giveaway. Check Send Messages, Embed Links, and Add Reactions permissions.')
        with db() as c:
            c.execute('INSERT INTO cv_giveaways(guild_id,channel_id,message_id,prize,host_id,ends_at,winners_count,ended) VALUES(?,?,?,?,?,?,?,0)',
                      (ctx.guild.id, ctx.channel.id, message.id, prize[:200], ctx.author.id, ends_at, winners))
        await ctx.send(f'✅ Giveaway created! End it with `!giveawayend {message.id}` or reroll it with `!giveawayreroll {message.id}`.')

    @commands.command(name='giveawayend', aliases=['gend', 'gendgiveaway', 'endgiveaway'])
    @commands.guild_only()
    async def giveaway_end(self, ctx, message_id: int):
        """End a giveaway by its giveaway message ID. Alias: !gend."""
        if not ctx.guild or not (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild):
            return await ctx.send('❌ Giveaway commands require **Manage Server** or **Administrator** permission in this server.')
        with db() as c:
            row = c.execute('SELECT id,guild_id,channel_id,message_id,prize,host_id,ends_at,winners_count,ended FROM cv_giveaways WHERE message_id=? AND guild_id=?', (message_id, ctx.guild.id)).fetchone()
        if not row:
            return await ctx.send('❌ I could not find a giveaway with that message ID in this server.')
        if row[8]:
            return await ctx.send('❌ That giveaway has already ended. Use `!giveawayreroll <message_id>` to pick again.')
        await self._finish_giveaway(ctx, row)

    @commands.command(name='giveawayreroll', aliases=['greroll', 'grerollgiveaway', 'rerollgiveaway'])
    @commands.guild_only()
    async def giveaway_reroll(self, ctx, message_id: int):
        """Pick new winner(s) for an ended giveaway. Alias: !greroll."""
        if not ctx.guild or not (ctx.author.guild_permissions.administrator or ctx.author.guild_permissions.manage_guild):
            return await ctx.send('❌ Giveaway commands require **Manage Server** or **Administrator** permission in this server.')
        with db() as c:
            row = c.execute('SELECT id,guild_id,channel_id,message_id,prize,host_id,ends_at,winners_count,ended FROM cv_giveaways WHERE message_id=? AND guild_id=?', (message_id, ctx.guild.id)).fetchone()
        if not row:
            return await ctx.send('❌ I could not find a giveaway with that message ID in this server.')
        if not row[8]:
            return await ctx.send('❌ That giveaway is still active. End it first with `!giveawayend <message_id>`.')
        await self._finish_giveaway(ctx, row, reroll=True)




# ─────────────────────────────────────────────────────────────────────────────
# PokéVanta Events & Missions — persistent global event state and trainer goals
# ─────────────────────────────────────────────────────────────────────────────
MISSION_DEFS = {
    # High-difficulty objectives; activity is only counted when the corresponding
    # successful gameplay action is recorded by pv_record_activity.
    'daily': [
        ('catch', '🌿 Wild Collector', 'Catch 20 Pokémon', 20, 0, 35, 'rare-candy', 2),
        ('hunt', '🔎 Field Researcher', 'Complete 30 successful hunts', 30, 0, 35, 'super-potion', 3),
        ('win', '⚔️ Battle Ready', 'Win 12 NPC battles', 12, 0, 45, 'elite-charged-tm', 1),
    ],
    'weekly': [
        ('catch', '🎒 Master Collector', 'Catch 150 Pokémon', 150, 0, 150, 'rare-candy', 10),
        ('hunt', '🌎 Wild Explorer', 'Complete 250 successful hunts', 250, 0, 140, 'fast-tm', 3),
        ('win', '🏆 Battle Veteran', 'Win 60 NPC battles', 60, 0, 180, 'elite-charged-tm', 2),
    ],
}


PV_IST = timezone(timedelta(hours=5, minutes=30))


def pv_mp_week_key(now=None):
    """ISO week key in Indian Standard Time; rewards roll over Monday at 00:00 IST."""
    now = now or datetime.now(PV_IST)
    iso = now.astimezone(PV_IST).isocalendar()
    return f'{iso.year}-W{iso.week:02d}'


# Weekly Mission Point milestone rewards. Progress and claims roll over Monday 00:00 IST.
# Each weekly milestone has a different reward identity, not just a larger coin payout.
# Shape: (required MP, title, supply-crate value, XP, {inventory_item: quantity}).
MP_REWARD_TIERS = [
    (500, '🥉 Rookie Researcher', 8000, 50, {'potion': 2}),
    (1500, '🥈 Field Specialist', 15000, 125, {'rare-candy': 2}),
    (3500, '🥇 Mission Expert', 25000, 250, {'raid-pass': 2, 'super-potion': 1}),
    (7500, '👑 PokéVanta Strategist', 40000, 500, {'elite-charged-tm': 1}),
]

def pv_reward_bundle_text(bundle):
    parts=[]
    coins=int(bundle.get('coins',0)); xp=int(bundle.get('xp',0))
    if coins: parts.append(f'{max(1,coins//1500)} × Supply Crate(s)')
    if xp: parts.append(f'{xp:,} XP')
    for item,qty in bundle.get('items',{}).items():
        parts.append(f'{int(qty)} × {str(item).replace("-"," ").title()}')
    return ' + '.join(parts) if parts else 'Special reward'


def pv_grant_reward_bundle(uid, bundle):
    # Convert old coin-valued quest/event bundles into useful supply crates, not routine currency.
    add_progress(uid, xp=int(bundle.get('xp',0)))
    crate_count=max(0,int(bundle.get('coins',0))//1500)
    for _ in range(crate_count):
        item=random.choice(('rare-candy','super-potion','raid-pass','fast-tm','charged-tm'))
        change_item(uid,item,1)
    for item,qty in bundle.get('items',{}).items():
        if int(qty)>0:
            change_item(uid, item, int(qty))


EVENT_TYPES = {
    'rift': {
        'title': '🌌 The Mystery of the Rift',
        'description': 'A space-time rift is destabilizing! Catch Pokémon and win battles to stabilize the anomaly.',
        'coins': 0, 'points': 50, 'flavor': '🌀 Rift Stabilizer Badge'
    },
    'surge': {
        'title': '✨ Shiny Surge',
        'description': 'A wave of shimmering energy is sweeping the wilds. Every successful hunt and catch pushes back the surge.',
        'coins': 0, 'points': 80, 'flavor': '✨ Shimmer Seeker Badge'
    },
    'fossil': {
        'title': '🦴 Fossil Frenzy',
        'description': 'Ancient Pokémon are stirring! Catch fossil Pokémon and help researchers uncover the region’s prehistoric secrets.',
        'coins': 0, 'points': 70, 'flavor': '🦴 Fossil Researcher Badge'
    },
    'champion': {
        'title': '🏆 Champion Challenge',
        'description': 'Prove your skill in battle and take on legendary opponents to climb the Champion Challenge standings.',
        'coins': 0, 'points': 100, 'flavor': '🏆 Champion Challenger Badge'
    },
    'angler': {
        'title': '🎣 The Grand Angler Tournament',
        'description': 'Cast your line, collect fish of every rarity, and help the community land the legendary catch.',
        'coins': 0, 'points': 130, 'flavor': '🎣 Grand Angler Badge'
    },
    'showdown': {
        'title': '🎮 Trainer Showdown',
        'description': 'Step into the neon-lit Trainer Arena! Complete fair, player-versus-player mini-games, climb the standings, and help the community reach the Showdown goal. Only completed games count—stake size never increases event points.',
        'coins': 0, 'points': 150, 'flavor': '🎮 Trainer Showdown Badge'
    },
}

# Event art is intentionally not bundled or selected automatically. Developers
# can configure a persistent image URL per event using !eventimage.

def pv_event_image_url(event_type):
    """Return a developer-configured image URL for one event, if present."""
    key = str(event_type or '').strip().lower()
    if key not in EVENT_TYPES:
        return None
    try:
        with db() as c:
            row = c.execute('SELECT image_url FROM pv_event_images WHERE event_type=?', (key,)).fetchone()
        return row[0] if row and row[0] else None
    except sqlite3.Error as exc:
        print(f'[EVENT IMAGE] Could not read configured image: {exc!r}')
        return None

def pv_apply_event_image(embed, event_type):
    """Attach only the manually configured image; otherwise leave embed imageless."""
    image_url = pv_event_image_url(event_type)
    if image_url:
        embed.set_image(url=image_url)
    return embed


def pv_period(kind):
    now = datetime.now(timezone.utc)
    if kind == 'daily': return now.strftime('%Y-%m-%d')
    monday = now.date() - timedelta(days=now.weekday())
    return monday.isoformat()

def pv_ensure_missions(uid):
    with db() as c:
        for period in ('daily','weekly'):
            key = pv_period(period)
            for mission_key, *_ in MISSION_DEFS[period]:
                c.execute('INSERT OR IGNORE INTO pv_mission_progress(user_id,period,mission_key,progress,claimed) VALUES(?,?,?,0,0)',(uid,key,mission_key))

def pv_record_activity(uid, activity, amount=1, guild_id=None):
    """Record only a completed qualifying action; safe to call from battle/catch handlers."""
    if amount <= 0: return
    pv_ensure_missions(uid)
    now = int(time.time())
    with db() as c:
        for period in ('daily','weekly'):
            period_key = pv_period(period)
            mission_activity = 'win' if activity in {'raid_win','legendary_win'} else activity
            keys = [m[0] for m in MISSION_DEFS[period] if m[0] == mission_activity]
            for key in keys:
                c.execute('UPDATE pv_mission_progress SET progress=MIN(progress+?,?) WHERE user_id=? AND period=? AND mission_key=?', (amount, next(m[3] for m in MISSION_DEFS[period] if m[0]==key), uid, period_key, key))
        event = c.execute("SELECT id,event_type,goal,progress,status,ends_at FROM pv_events WHERE id=1").fetchone()
        if event and event[4] == 'active' and event[5] > now:
            # Event contribution is deliberately event-specific. Most importantly,
            # only trainers who explicitly joined can add personal OR community progress.
            # Points scale with effort and rarity. Bonus activity values are
            # calibrated so a shiny/fossil catch receives its advertised total,
            # rather than being accidentally double-counted with a normal catch.
            event_weights = {
                'rift': {'hunt': 2, 'catch': 5, 'win': 8},
                'surge': {'hunt': 2, 'catch': 3, 'shiny_catch': 27},  # shiny catch = 30 total
                'fossil': {'fossil_catch': 23, 'catch': 2},  # fossil catch = 25 total
                'champion': {'win': 10, 'legendary_win': 35},
                'angler': {'fish_common': 3, 'fish_uncommon': 7, 'fish_rare': 15, 'fish_epic': 30, 'fish_legendary': 60},
                'showdown': {'bet_play': 10, 'bet_win': 15},
            }
            joined = c.execute('SELECT 1 FROM pv_event_users WHERE event_id=1 AND user_id=? AND joined=1',(uid,)).fetchone()
            contribution = event_weights.get(event[1], {}).get(activity, 0) * amount if joined else 0
            if contribution > 0:
                c.execute('UPDATE pv_event_users SET points=points+? WHERE event_id=1 AND user_id=? AND joined=1',(contribution,uid))
                c.execute("UPDATE pv_events SET progress=MIN(goal,progress+?), status=CASE WHEN progress+?>=goal THEN 'ended' ELSE status END WHERE id=1 AND status='active'",(contribution,contribution))
                completed=c.execute("SELECT id,event_type,title,description,goal,progress,starts_at,ends_at,status FROM pv_events WHERE id=1 AND status='ended'").fetchone()
                if completed and completed[5]>=completed[4]:
                    c.execute('INSERT INTO pv_event_history(event_id,event_type,title,description,goal,progress,starts_at,ends_at,status) SELECT ?,?,?,?,?,?,?,?,? WHERE NOT EXISTS (SELECT 1 FROM pv_event_history WHERE event_id=? AND starts_at=?)', (*completed, completed[0], completed[6]))

# Event rewards are contribution-tiered: a single action cannot claim the event reward.
# Multipliers are applied to the event template reward and community-goal bonus.
EVENT_CONTRIBUTION_TIERS = (
    (25, 0.20, "🥉 Scout", "Minimum eligibility"),
    (75, 0.40, "🥈 Explorer", "Active contributor"),
    (150, 0.70, "🥇 Veteran", "Major contributor"),
    (300, 1.00, "💎 Elite", "Top contribution tier"),
)

def pv_event_reward_tier(contribution):
    eligible = None
    for threshold, multiplier, label, description in EVENT_CONTRIBUTION_TIERS:
        if contribution >= threshold:
            eligible = (threshold, multiplier, label, description)
    return eligible


def pv_event_catalog_embed():
    e = discord.Embed(
        title='🌌 PokéVanta Events',
        description='Choose an event for its complete rules, tasks, story, and rewards: `!eventinfo <event>`.\nUse `!event` to check the current event.',
        color=discord.Color.from_rgb(118, 83, 220),
    )
    for key, cfg in EVENT_TYPES.items():
        e.add_field(name=f"{cfg['title']} · `{key}`", value=cfg['description'], inline=False)
    e.set_footer(text='Event keys: rift, surge, fossil, champion, angler, showdown')
    return e


EVENT_STORY_STAGES = {
    'rift': [
        (0, '🌫️ Stage I — Strange Signals', 'The first distortions appear. Hunt, catch, and battle to gather Rift readings.'),
        (20, '🌀 Stage II — The Fracture Opens', 'The anomaly grows stronger. Every contribution helps stabilize the fracture.'),
        (45, '🔮 Stage III — Echoes Beyond', 'Strange echoes cross into the region. The community is closing in on the source.'),
        (70, '⚡ Stage IV — Core Instability', 'The Rift Core is exposed. Push the global meter to its final threshold.'),
        (100, '🐉 Finale — The Rift Falls Silent', 'The community has reached the event goal. Eligible contributors can claim their rewards.'),
    ],
    'surge': [(0, '✨ Stage I — First Glimmers', 'Shimmering energy is spreading.'), (35, '🌟 Stage II — The Shining Wave', 'The surge is intensifying; shiny discoveries are especially valuable.'), (70, '💫 Stage III — Lightbreak', 'The final wave is here. Keep contributing toward the community goal.'), (100, '🏁 Finale — The Surge Settles', 'The wave has passed. Eligible contributors can claim rewards.')],
    'fossil': [(0, '🦴 Stage I — Dusty Footprints', 'Researchers are finding traces of ancient life.'), (35, '🪨 Stage II — Excavation Site', 'More fossils are emerging from the rock.'), (70, '🦕 Stage III — Ancient Awakening', 'The discoveries are nearing their climax.'), (100, '🏛️ Finale — Museum of Wonders', 'The community has completed the expedition.')],
    'champion': [(0, '🥊 Stage I — Open Qualifiers', 'Battle victories earn the community standing.'), (35, '⚔️ Stage II — Elite Bracket', 'The competition is heating up.'), (70, '👑 Stage III — Champion’s Trial', 'Every qualifying victory brings the final goal closer.'), (100, '🏆 Finale — Champion Crowned', 'The challenge is complete. Eligible competitors can claim rewards.')],
    'angler': [(0, '🎣 Stage I — Cast Off', 'The tournament waters are open.'), (35, '🐟 Stage II — Deeper Waters', 'Rarer catches bring larger contributions.'), (70, '🌊 Stage III — The Big One', 'The community is closing in on its legendary catch.'), (100, '🏅 Finale — Legendary Landing', 'The tournament goal is complete.')],
    'showdown': [(0, '🎰 Stage I — Neon Warm-Up', 'Complete eligible mini-games; stake size never increases event points.'), (35, '💠 Stage II — High Stakes Energy', 'The arena is buzzing. Completed games and wins move the goal.'), (70, '🔥 Stage III — Final Round', 'The final stretch is underway.'), (100, '🏆 Finale — Showdown Complete', 'The community goal is reached; eligible players can claim rewards.')],
}

def pv_event_stage(event_type, pct):
    stages = EVENT_STORY_STAGES.get(event_type, EVENT_STORY_STAGES['rift'])
    current = stages[0]
    upcoming = None
    for i, stage in enumerate(stages):
        if pct >= stage[0]:
            current = stage
            upcoming = stages[i + 1] if i + 1 < len(stages) else None
    return current, upcoming

def pv_event_embed(row, user_points=0):
    now=int(time.time()); remaining=max(0,row[7]-now)
    hours, rem = divmod(remaining,3600); mins=rem//60
    goal=max(1,int(row[4])); progress=min(goal,int(row[5])); pct=int(progress*100/goal)
    filled=min(12,pct//(100//12))
    bar='🟪'*filled+'▫️'*(12-filled)
    stage, upcoming = pv_event_stage(row[1], pct)
    next_text = f"\n**Next:** {upcoming[1]} at {upcoming[0]}%" if upcoming else '\n**All chapters unlocked!**'
    e=discord.Embed(title=f'{row[2]}',description=f'{row[3]}\n\n**Chapter:** {stage[1]}\n{bar} **{progress:,}/{goal:,}** · **{pct}%**{next_text}\n**Your contribution:** `{user_points:,} pts` · **Time left:** `{hours}h {mins}m`\nJoin: `!event join` · Rewards: `!event rewards` · Info: `!eventinfo {row[1]}`',color=discord.Color.from_rgb(118,83,220))
    e.set_footer(text='PokéVanta • Global event progress is shared across participating servers')
    return pv_apply_event_image(e, row[1] if len(row) > 1 else None)

class EventsMissions(commands.Cog):
    def __init__(self, bot): self.bot=bot

    async def _announce(self, row, title, description):
        channel_id=row[9] if len(row)>9 else None
        if not channel_id: return
        channel=self.bot.get_channel(int(channel_id))
        if channel:
            embed=discord.Embed(title=title,description=description,color=discord.Color.from_rgb(118,83,220),timestamp=discord.utils.utcnow())
            embed.set_footer(text='PokéVanta Global Event • Powered by Vanta')
            pv_apply_event_image(embed, row[1] if len(row) > 1 else None)
            try: await channel.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException: pass

    @commands.command(name='missions')
    async def missions(self,ctx,period:str='all'):
        period=period.lower()
        if period not in {'all','daily','weekly'}: return await ctx.send('Use `!missions`, `!missions daily`, or `!missions weekly`.')
        pv_ensure_missions(ctx.author.id)
        sections=[]
        with db() as c:
            for kind in ('daily','weekly'):
                if period not in ('all',kind): continue
                period_key=pv_period(kind); lines=[]
                for key,title,desc,target,coins,points,item,item_qty in MISSION_DEFS[kind]:
                    row=c.execute('SELECT progress,claimed FROM pv_mission_progress WHERE user_id=? AND period=? AND mission_key=?',(ctx.author.id,period_key,key)).fetchone()
                    progress,claimed=row or (0,0)
                    mark='✅' if progress>=target and claimed else ('🎁' if progress>=target else '▫️')
                    lines.append(f'{mark} **{title}** — {desc}\n`{min(progress,target)}/{target}` • **{max(0,coins//1500)} Supply Crates** + **{points} MP** + **{item_qty} × {item.replace("-", " ").title()}**'+(' • Claimed' if claimed else ''))
                sections.append((f'📅 {kind.title()} missions', '\n\n'.join(lines)))
        e=discord.Embed(title='📜 Trainer Mission Board',description='Complete gameplay objectives to earn Mission Points and useful item supplies. Claim each completed mission once.',color=discord.Color.from_rgb(65,160,125))
        for title,value in sections:e.add_field(name=title,value=value,inline=False)
        e.set_footer(text='Daily missions reset at 00:00 UTC • Weekly missions reset Monday 00:00 UTC')
        await ctx.send(embed=e)

    @commands.command(name='missionclaim')
    async def missionclaim(self,ctx):
        uid=ctx.author.id; pv_ensure_missions(uid); total_coins=total_points=claimed=0; item_rewards={}
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            for kind in ('daily','weekly'):
                period_key=pv_period(kind)
                for key,title,desc,target,coins,points,item,item_qty in MISSION_DEFS[kind]:
                    row=c.execute('SELECT progress,claimed FROM pv_mission_progress WHERE user_id=? AND period=? AND mission_key=?',(uid,period_key,key)).fetchone()
                    if row and row[0]>=target and not row[1]:
                        c.execute('UPDATE pv_mission_progress SET claimed=1 WHERE user_id=? AND period=? AND mission_key=?',(uid,period_key,key))
                        total_coins+=coins;total_points+=points;claimed+=1;item_rewards[item]=item_rewards.get(item,0)+item_qty
            if total_points:
                c.execute('INSERT INTO pv_mission_points(user_id,points) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET points=points+excluded.points',(uid,total_points))
                week_key = pv_mp_week_key()
                c.execute('INSERT INTO pv_mp_weekly_points(user_id,week_key,points) VALUES(?,?,?) ON CONFLICT(user_id,week_key) DO UPDATE SET points=points+excluded.points',(uid,week_key,total_points))
        if not claimed:return await ctx.send(embed=discord.Embed(title='🎁 No rewards to claim',description='Finish a mission first, or you may have already claimed every completed reward. Use `!missions` to check progress.',color=discord.Color.orange()))
        add_progress(uid)
        for _ in range(max(0,total_coins//1500)):
            change_item(uid,random.choice(('rare-candy','super-potion','raid-pass','fast-tm','charged-tm')),1)
        for reward_item,reward_qty in item_rewards.items(): change_item(uid,reward_item,reward_qty)
        item_text='\n'.join(f'• **{qty} × {item.replace("-"," ").title()}**' for item,qty in item_rewards.items())
        e=discord.Embed(title='🎉 Mission rewards claimed!',description=f'**Missions completed:** {claimed}\n**Supply crates:** {max(0,total_coins//1500)}\n**Mission Points:** +{total_points} MP\n**Bonus items:**\n{item_text or "None"}',color=discord.Color.gold())
        e.set_footer(text='Keep going, Trainer — new objectives are waiting!')
        await ctx.send(embed=e)

    @commands.command(name='mprewards', aliases=['mprewardshop', 'missionrewards'])
    async def mprewards(self,ctx):
        uid = ctx.author.id
        week_key = pv_mp_week_key()
        with db() as c:
            row = c.execute('SELECT points FROM pv_mp_weekly_points WHERE user_id=? AND week_key=?',(uid,week_key)).fetchone()
            claimed = {r[0] for r in c.execute('SELECT tier FROM pv_mp_weekly_reward_claims WHERE user_id=? AND week_key=?',(uid,week_key)).fetchall()}
        points = int(row[0]) if row else 0
        lines = []
        for tier,(need,title,coins,xp,items) in enumerate(MP_REWARD_TIERS,1):
            status = '✅ Claimed this week' if tier in claimed else ('🎁 Ready to claim' if points >= need else f'🔒 Need {need-points:,} more MP')
            bundle={'coins':coins,'xp':xp,'items':items}
            lines.append(f'{status} — **{title}**\n`{points:,}/{need:,} weekly MP` → {pv_reward_bundle_text(bundle)}')
        e = discord.Embed(title='🏅 Weekly Mission Point Rewards',description=f'**Your weekly Mission Points:** `{points:,} MP`\n**Current reward week:** `{week_key}` (IST)\n\n'+'\n\n'.join(lines),color=discord.Color.gold())
        e.add_field(name='How it works',value='Earn MP by completing and claiming daily/weekly missions and eligible event rewards. Use `!mpclaim` to claim every unlocked tier. Progress and tier claims reset automatically every Monday at **00:00 IST (UTC+05:30)**; your lifetime MP leaderboard total is preserved.',inline=False)
        e.set_footer(text='Weekly rewards can be earned again next week. Each tier pays once per week.')
        await ctx.send(embed=e)

    @commands.command(name='mpclaim', aliases=['claimmp'])
    async def mpclaim(self,ctx):
        uid = ctx.author.id
        week_key = pv_mp_week_key()
        total_coins = total_xp = 0
        item_rewards = {}
        rewards = []
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            row = c.execute('SELECT points FROM pv_mp_weekly_points WHERE user_id=? AND week_key=?',(uid,week_key)).fetchone()
            points = int(row[0]) if row else 0
            for tier,(need,title,coins,xp,items) in enumerate(MP_REWARD_TIERS,1):
                if points >= need:
                    cur = c.execute('INSERT OR IGNORE INTO pv_mp_weekly_reward_claims(user_id,week_key,tier,claimed_at) VALUES(?,?,?,?)',(uid,week_key,tier,int(time.time())))
                    if cur.rowcount:
                        total_coins += coins; total_xp += xp
                        for item,qty in items.items(): item_rewards[item]=item_rewards.get(item,0)+qty
                        rewards.append(f'• **{title}** — {pv_reward_bundle_text({"coins":coins,"xp":xp,"items":items})}')
        if not rewards:
            return await ctx.send('🔒 No new weekly Mission Point reward is ready. Check `!mprewards` for this week’s progress. Rewards reset Monday at 00:00 IST (UTC+05:30).')
        add_progress(uid,xp=total_xp)
        for _ in range(max(0,total_coins//1500)):
            change_item(uid,random.choice(('rare-candy','super-potion','raid-pass','fast-tm','charged-tm')),1)
        for item,qty in item_rewards.items(): change_item(uid,item,qty)
        item_text=', '.join(f'{qty} × {item.replace("-"," ").title()}' for item,qty in item_rewards.items()) or 'None'
        e = discord.Embed(title='🎉 Weekly Mission Rewards Claimed!',description='\n'.join(rewards)+f'\n\n**Supply crates:** {max(0,total_coins//1500)} · **Total XP:** +{total_xp:,}\n**Bonus items:** {item_text}',color=discord.Color.gold())
        e.set_footer(text=f'Claimed for week {week_key} IST • New weekly progress starts Monday 00:00 IST')
        await ctx.send(embed=e)

    @commands.command(name='missionboard')
    async def missionboard(self,ctx):
        with db() as c: rows=c.execute('SELECT user_id,points FROM pv_mission_points ORDER BY points DESC,user_id ASC LIMIT 10').fetchall()
        e=discord.Embed(title='🏆 Mission Hall of Fame',description='\n'.join(f'**{i}.** <@{uid}> — **{points:,} MP**' for i,(uid,points) in enumerate(rows,1)) or 'No mission points yet. Complete missions to claim your place!',color=discord.Color.gold())
        e.set_footer(text='Rankings are global across PokéVanta servers')
        await ctx.send(embed=e)

    @commands.command(name='event')
    async def event(self,ctx,action:str='status',*,argument:str=''):
        action=action.lower(); uid=ctx.author.id
        # Shop and wallet actions are available even when no global event is active.
        if action == 'shop': return await self.eventshop(ctx)
        if action in {'tokens','wallet'}: return await self.eventtokens(ctx)
        if action in {'inventory','inv'}: return await self.eventinventory(ctx)
        if action == 'buy':
            if not argument.strip(): return await ctx.send('Usage: `!event buy <item_key>`. Browse items with `!event shop`.')
            return await self.eventbuy(ctx, item=argument.strip())
        if action in {'exchange', 'redeem'}:
            return await self.eventexchange(ctx, item=argument.strip() or 'relics')
        with db() as c: row=c.execute('SELECT id,event_type,title,description,goal,progress,starts_at,ends_at,status,announcement_channel,rewards_claimed FROM pv_events WHERE id=1').fetchone()
        if row and row[8]=='active' and row[7]<=int(time.time()):
            with db() as c:
                ended_at=int(time.time())
                c.execute("UPDATE pv_events SET status='ended' WHERE id=1 AND status='active'")
                c.execute("INSERT INTO pv_event_history(event_id,event_type,title,description,goal,progress,starts_at,ends_at,status) SELECT id,event_type,title,description,goal,progress,starts_at,?,'ended' FROM pv_events WHERE id=1 AND NOT EXISTS (SELECT 1 FROM pv_event_history WHERE event_id=1 AND ends_at=?)",(ended_at,ended_at))
                row=c.execute('SELECT id,event_type,title,description,goal,progress,starts_at,ends_at,status,announcement_channel,rewards_claimed FROM pv_events WHERE id=1').fetchone()
        if action in {'status','', 'join','rewards','leaderboard','claim','history','badges','info','catalog','types','story'}:
            if action in {'info','catalog','types'}:
                return await ctx.send(embed=pv_event_catalog_embed())
            if action == 'story':
                if not row:
                    return await ctx.send('🌙 No event story is active right now. Use `!events` to preview the event worlds.')
                pct = int(min(max(0, row[5]), max(1, row[4])) * 100 / max(1, row[4]))
                stages = EVENT_STORY_STAGES.get(row[1], EVENT_STORY_STAGES['rift'])
                lines = []
                for threshold, name, desc in stages:
                    unlocked = pct >= threshold
                    lines.append(f"{'🟪' if unlocked else '🔒'} **{name}** · `{threshold}%`\n{desc}")
                e = discord.Embed(title=f"📖 Event Chronicle — {row[2]}", description='\n\n'.join(lines), color=discord.Color.from_rgb(118,83,220))
                e.set_footer(text='Chapters unlock from shared community progress. Your personal contribution is tracked separately.')
                return await ctx.send(embed=pv_apply_event_image(e, row[1]))
            if action=='history':
                with db() as c: history=c.execute('SELECT title,progress,goal,starts_at,ends_at,status FROM pv_event_history ORDER BY archive_id DESC LIMIT 10').fetchall()
                lines=[]
                for title,progress,goal,started,ended,status in history:
                    lines.append(f'**{title}** — {min(progress,goal):,}/{goal:,} points • {datetime.fromtimestamp(started,timezone.utc).strftime("%d %b %Y")} to {datetime.fromtimestamp(ended,timezone.utc).strftime("%d %b %Y")} • `{status}`')
                e=discord.Embed(title='📚 Global Event Archives',description='\n'.join(lines) or 'No completed events have been archived yet.',color=discord.Color.blurple())
                return await ctx.send(embed=e)
            if action=='badges':
                with db() as c: badges=c.execute('SELECT badge_name,event_type,earned_at FROM pv_event_badges WHERE user_id=? ORDER BY earned_at DESC LIMIT 20',(uid,)).fetchall()
                lines=[f'🏅 **{name}** — `{etype}` • <t:{earned}:d>' for name,etype,earned in badges]
                e=discord.Embed(title=f'🏅 {ctx.author.display_name} — Event Achievements',description='\n'.join(lines) or 'No event achievements yet. Badges are earned for major contributions (150+ points), Elite contributions (300+), and verified top-three event finishes—not for simply joining.',color=discord.Color.gold())
                return await ctx.send(embed=e)
            if (not row or row[8] not in {'active','paused'} or (row[8]=='active' and row[7]<=int(time.time()))) and action in {'status', ''}:
                return await ctx.send(embed=discord.Embed(title='🌙 No active global event',description='No event is running right now. Check `!events` for upcoming event types.',color=discord.Color.blurple()))
            if not row or row[8] not in {'active','paused','ended'} or (row[8]=='active' and row[7]<=int(time.time())):
                return await ctx.send(embed=discord.Embed(title='🌙 No active global event',description='No event is running right now. Check `!events` for event types.',color=discord.Color.blurple()))
            if action=='join':
                if row[8] != 'active' or row[7] <= int(time.time()):
                    return await ctx.send('🔒 You can only join an event while it is active. Wait for the next event announcement.')
                with db() as c:
                    c.execute('INSERT INTO pv_event_users(event_id,user_id,points,joined,claimed) VALUES(1,?,0,1,0) ON CONFLICT(event_id,user_id) DO UPDATE SET joined=1',(uid,))
                return await ctx.send(embed=discord.Embed(title='🧭 You joined the event!',description=f'You are registered for **{row[2]}**. Only actions completed after joining count. The activities that earn points depend on this event; use `!event rewards` for its contribution rules.',color=discord.Color.green()))
            with db() as c:
                user=c.execute('SELECT points,joined,claimed FROM pv_event_users WHERE event_id=1 AND user_id=?',(uid,)).fetchone()
            points=user[0] if user else 0
            if action=='leaderboard':
                with db() as c: leaders=c.execute('SELECT user_id,points FROM pv_event_users WHERE event_id=1 AND joined=1 ORDER BY points DESC,user_id ASC LIMIT 10').fetchall()
                e=discord.Embed(title=f'🏆 {row[2]} — Global Leaderboard',description='\n'.join(f'**{i}.** <@{u}> — **{pts:,} pts**' for i,(u,pts) in enumerate(leaders,1)) or 'No trainers have contributed yet.',color=discord.Color.gold());e.set_footer(text='Global rankings across all PokéVanta servers');return await ctx.send(embed=e)
            if action=='rewards':
                reward_cfg=EVENT_TYPES.get(row[1],EVENT_TYPES['rift'])
                tier_lines=[]
                token_tiers = ((25, 5, '🥉 Scout'), (75, 15, '🥈 Explorer'), (150, 30, '🥇 Veteran'), (300, 50, '💎 Elite'))
                for threshold,tokens,label in token_tiers:
                    if threshold == 25: tier_lines.append(f'**{label} — {threshold}+ contribution:** {tokens} Event Tokens')
                    else: tier_lines.append(f'**{label} — {threshold}+ contribution:** {tokens} Event Tokens')
                activity_guides = {
                    'rift': '🌌 **Rift tasks:** successful hunts (+2), catches (+5), and regular battle wins (+8).',
                    'surge': '✨ **Shiny Surge tasks:** hunts (+2), catches (+3), and shiny catches (+30 total).',
                    'fossil': '🦴 **Fossil research tasks:** fossil Pokémon catches (+25 total). Catch fossil species to help uncover ancient discoveries.',
                    'champion': '🏆 **Champion tasks:** regular battle wins (+10) and legendary boss victories (+35).',
                    'angler': '🎣 **Tournament tasks:** common fish (+3), uncommon (+7), rare (+15), epic (+30), and legendary fish (+60). Cast with `!fish`; your fish are kept until sold.',
                    'showdown': '🎮 **Arena tasks:** finish a mini-game (+10); win it for an extra +15. Stake size does not affect points. Join the event first, then play `!bet @user <amount>` and choose a game.',
                }
                guide = activity_guides.get(row[1], 'Complete the event-specific objectives shown in this guide.')
                e=discord.Embed(title='🎁 Event Rewards & Achievement Track',description=f"**{row[2]}**\n\n{guide}\n\nJoin with `!event join` before completing qualifying actions. Only your own contribution counts toward your personal tier. Rewards unlock when the community reaches its goal or the event ends.\n\n**🎟️ Contribution reward tiers**\n"+'\n'.join(tier_lines)+f"\n\n**🌍 Community clear bonus:** when the global goal is reached, your tier also earns +20 Event Tokens and bonus Mission Points.\n\n**🏅 Achievement rules**\n• Joining or claiming the basic reward does **not** grant a badge.\n• **Veteran achievement (150+ contribution):** earns the event's themed achievement badge.\n• **Elite achievement (300+ contribution):** earns the themed badge plus an Elite Contributor badge.\n• **Top 3 leaderboard finishers:** earn a permanent 1st, 2nd, or 3rd-place medal when they claim after the event ends.\n\nUse `!event leaderboard` to track standings, `!event claim` to collect rewards, and `!event badges` to view earned achievements.",color=discord.Color.gold());return await ctx.send(embed=pv_apply_event_image(e,row[1]))
            if action=='claim':
                if row[8]!='ended' and row[5]<row[4]:return await ctx.send('⏳ Event rewards become claimable when the event ends or its goal is reached.')
                if not user or not user[1]:return await ctx.send('Join the event with `!event join` and contribute before claiming rewards.')
                if user[2]:return await ctx.send('✅ You have already claimed this event reward.')
                contribution=int(user[0] or 0)
                tier=pv_event_reward_tier(contribution)
                if not tier:
                    return await ctx.send(embed=discord.Embed(title='🔒 More event contribution required',description=f"You have **{contribution} contribution points**. You need at least **25 points** to claim an event reward.\n\nJoin before acting, then complete this event's specific objectives. Use `!event rewards` to view its activities and reward tiers.",color=discord.Color.orange()))
                threshold,multiplier,tier_label,tier_description=tier
                reward_cfg=EVENT_TYPES.get(row[1],EVENT_TYPES['rift'])
                token_base = 5 if contribution < 75 else 15 if contribution < 150 else 30 if contribution < 300 else 50
                goal_reached=row[5]>=row[4]
                token_bonus = 20 if goal_reached else 0
                total_tokens = token_base + token_bonus
                earned_badges=[]
                now_badge=int(time.time())
                with db() as c:
                    cur=c.execute('UPDATE pv_event_users SET claimed=1 WHERE event_id=1 AND user_id=? AND claimed=0',(uid,))
                    if not cur.rowcount:return await ctx.send('✅ You have already claimed this event reward.')
                    c.execute('INSERT INTO pv_event_wallets(user_id,tokens) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET tokens=tokens+excluded.tokens',(uid,total_tokens))
                    # Badges are achievement-based, never participation rewards.
                    candidates=[]
                    if contribution >= 150:
                        candidates.append(reward_cfg['flavor'])
                    if contribution >= 300:
                        candidates.append('💎 Elite Event Contributor')
                    # Standings are finalized when the event ends; ties use user ID for stable ranking.
                    if row[8] == 'ended' or row[5] >= row[4]:
                        top=c.execute('SELECT user_id FROM pv_event_users WHERE event_id=1 AND joined=1 ORDER BY points DESC,user_id ASC LIMIT 3').fetchall()
                        placements={int(r[0]):i+1 for i,r in enumerate(top)}
                        place=placements.get(uid)
                        if place == 1: candidates.append('🥇 Event Champion — 1st Place')
                        elif place == 2: candidates.append('🥈 Event Finalist — 2nd Place')
                        elif place == 3: candidates.append('🥉 Event Finalist — 3rd Place')
                    for badge_name in candidates:
                        # A claim is one-time per event run, so each earned badge is inserted once
                        # for this run; future runs of the same event can earn another medal.
                        c.execute('INSERT INTO pv_event_badges(user_id,event_type,badge_name,earned_at) VALUES(?,?,?,?)',(uid,row[1],badge_name,now_badge))
                        earned_badges.append(badge_name)
                achievement='\n'.join(f'🏅 {name}' for name in earned_badges) if earned_badges else 'No badge this time — badges are reserved for major contributions and verified top-three finishes.'
                extra=f'\n**Community clear bonus:** +{token_bonus} Event Tokens' if token_bonus else '\n**Community clear bonus:** Not unlocked this time.'
                return await ctx.send(embed=discord.Embed(title='🎉 Event reward claimed!',description=f'**Event:** {row[2]}\n**Contribution:** {contribution:,} points\n**Reward tier:** {tier_label}\n**Event Tokens earned:** +{total_tokens} 🪙\n{extra}\n**Spend your tokens:** `!event shop` · **Wallet:** `!event tokens`\n**Achievements:** {achievement}\nUse `!event badges` to view your permanent achievements.',color=discord.Color.gold()))
            if action in {'status', ''} and row[8] not in {'active','paused'}:
                return await ctx.send(embed=discord.Embed(title='🌙 No active global event',description='No event is running right now. Check `!events` for event types.',color=discord.Color.blurple()))
            return await ctx.send(embed=pv_event_embed(row,points))
        if uid not in OWNER_IDS:return await ctx.send('🔒 Event management commands are restricted to PokéVanta developers.')
        if action=='start':
            parts=argument.split('|'); etype=(parts[0].strip().lower() if parts else 'rift')
            valid={key:value['title'] for key,value in EVENT_TYPES.items()}
            if etype not in valid:return await ctx.send('Event types: `rift`, `surge`, `fossil`, `champion`, `angler`, `showdown`. Example: `!event start showdown|2500|48`.')
            goal=1000;duration=24;channel_id=ctx.channel.id
            if len(parts)>1:
                try:goal=max(100,min(1000000,int(parts[1])))
                except ValueError:return await ctx.send('Goal must be a number between 100 and 1,000,000.')
            if len(parts)>2:
                try:duration=max(1,min(168,int(parts[2])))
                except ValueError:return await ctx.send('Duration must be between 1 and 168 hours.')
            title=valid[etype];desc=EVENT_TYPES[etype]['description']
            with db() as c:
                old=c.execute('SELECT status,ends_at FROM pv_events WHERE id=1').fetchone()
                if old and old[0] in {'active','paused'} and old[1]>int(time.time()):return await ctx.send('⚠️ A global event is already active. Use `!event status` or end it first with `!event end`.')
                c.execute('INSERT OR REPLACE INTO pv_events(id,event_type,title,description,goal,progress,starts_at,ends_at,status,announcement_channel,rewards_claimed) VALUES(1,?,?,?, ?,0,?,?,\'active\',?,0)',(etype,title,desc,goal,int(time.time()),int(time.time())+duration*3600,channel_id))
                c.execute('DELETE FROM pv_event_users WHERE event_id=1')
                fresh=c.execute('SELECT id,event_type,title,description,goal,progress,starts_at,ends_at,status,announcement_channel,rewards_claimed FROM pv_events WHERE id=1').fetchone()
            e=pv_event_embed(fresh,0);e.title='🌠 A New Global Event Begins!';e.set_footer(text=f'Event launched by {ctx.author.display_name} • Join with !event join')
            pv_apply_event_image(e, etype)
            await ctx.send(embed=e)
            await self._announce(fresh,'🌠 A New Global Event Begins!',f'**{title}** has begun! Use `!event` to view progress and `!event join` to register.');return
        if action=='end':
            with db() as c:
                if not row or row[8] not in {'active','paused'}:return await ctx.send('There is no active event to end.')
                ended_at=int(time.time())
                c.execute("UPDATE pv_events SET status='ended',ends_at=? WHERE id=1",(ended_at,))
                c.execute("INSERT INTO pv_event_history(event_id,event_type,title,description,goal,progress,starts_at,ends_at,status) SELECT id,event_type,title,description,goal,progress,starts_at,?,'ended' FROM pv_events WHERE id=1",(ended_at,))
            return await ctx.send(embed=discord.Embed(title='🏁 Global event ended',description=f'**{row[2]}** has ended. Eligible participants can use `!event claim`.',color=discord.Color.gold()))
        if action=='pause':
            now=int(time.time())
            with db() as c:c.execute("UPDATE pv_events SET status='paused',paused_at=? WHERE id=1 AND status='active'",(now,))
            return await ctx.send('⏸️ Global event paused. Its timer is frozen until `!event resume`.')
        if action=='resume':
            now=int(time.time())
            with db() as c:
                c.execute("UPDATE pv_events SET ends_at=ends_at+CASE WHEN paused_at IS NOT NULL THEN ?-paused_at ELSE 0 END,paused_at=NULL,status='active' WHERE id=1 AND status='paused'",(now,))
            return await ctx.send('▶️ Global event resumed; the remaining time has been preserved.')
        if action=='setgoal':
            try:goal=max(100,min(1000000,int(argument.strip())))
            except ValueError:return await ctx.send('Usage: `!event setgoal <100-1000000>`.')
            with db() as c:cur=c.execute('UPDATE pv_events SET goal=? WHERE id=1',(goal,))
            if cur.rowcount==0:return await ctx.send('No event exists. Start one with `!event start rift`.')
            return await ctx.send(f'🎯 Global event goal updated to **{goal:,} points**.')
        if action=='setduration':
            try:hours=max(1,min(168,int(argument.strip())))
            except ValueError:return await ctx.send('Usage: `!event setduration <hours>`.')
            with db() as c:cur=c.execute('UPDATE pv_events SET ends_at=?,paused_at=NULL WHERE id=1',(int(time.time())+hours*3600,))
            if cur.rowcount==0:return await ctx.send('No event exists. Start one with `!event start rift`.')
            return await ctx.send(f'⏱️ Global event duration updated to **{hours} hours** from now.')
        if action=='announce':
            if not row:return await ctx.send('No event exists to announce.')
            await self._announce(row,'🌌 Global Event Update',f'**{row[2]}** is underway! Use `!event` for progress.');return await ctx.send('📣 Event announcement sent to its configured channel, if available.')
        if action=='status':return await ctx.send('No active event.')
        return await ctx.send('Unknown event action. Use `!event` for status or developer actions: `start`, `end`, `pause`, `resume`, `setgoal`, `setduration`, `announce`.')

    @commands.command(name='eventimage', aliases=['evimage'])
    async def eventimage(self, ctx, action: str = '', event_type: str = '', image_url: str = ''):
        """Developer control for persistent, per-event image URLs."""
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('🔒 Event image settings are restricted to PokéVanta developers.')
        action = (action or '').strip().lower()
        event_type = (event_type or '').strip().lower()
        if action == 'list':
            with db() as c:
                configured = dict(c.execute('SELECT event_type, image_url FROM pv_event_images ORDER BY event_type').fetchall())
            lines = []
            for key, cfg in EVENT_TYPES.items():
                url = configured.get(key)
                lines.append(f"**{key}** — {'Configured' if url else 'No image (no picture shown)'}" + (f"\n<{url}>" if url else ''))
            return await ctx.send(embed=discord.Embed(title='🖼️ Event image settings', description='\n'.join(lines), color=discord.Color.from_rgb(118,83,220)))
        if action == 'show':
            if event_type not in EVENT_TYPES:
                return await ctx.send('Choose an event: `rift`, `surge`, `fossil`, `champion`, `angler`, `showdown`. Usage: `!eventimage show rift`')
            url = pv_event_image_url(event_type)
            if not url:
                return await ctx.send(f'🖼️ `{event_type}` has no configured image. Its event embeds will show no picture.')
            e = discord.Embed(title=f'🖼️ Image for {EVENT_TYPES[event_type]["title"]}', color=discord.Color.from_rgb(118,83,220))
            e.set_image(url=url)
            return await ctx.send(content=f'Configured URL: <{url}>', embed=e)
        if action == 'remove':
            if event_type not in EVENT_TYPES:
                return await ctx.send('Choose an event: `rift`, `surge`, `fossil`, `champion`, `angler`, `showdown`. Usage: `!eventimage remove rift`')
            with db() as c:
                cur = c.execute('DELETE FROM pv_event_images WHERE event_type=?', (event_type,))
            if cur.rowcount:
                return await ctx.send(f'✅ Removed the saved image for `{event_type}`. Event embeds will show no picture until you set one again.')
            return await ctx.send(f'ℹ️ `{event_type}` did not have a saved image.')
        if action == 'set':
            if event_type not in EVENT_TYPES:
                return await ctx.send('Choose an event: `rift`, `surge`, `fossil`, `champion`, `angler`, `showdown`. Usage: `!eventimage set rift https://example.com/rift.png`')
            # URLs are parsed locally; this command does not fetch anything or block gameplay.
            from urllib.parse import urlparse
            parsed = urlparse((image_url or '').strip())
            if parsed.scheme != 'https' or not parsed.netloc or any(ch.isspace() for ch in image_url):
                return await ctx.send('Please provide a valid HTTPS image URL. Example: `!eventimage set rift https://example.com/rift.png`')
            image_url = image_url.strip()
            with db() as c:
                c.execute('INSERT INTO pv_event_images(event_type,image_url,updated_by,updated_at) VALUES(?,?,?,?) ON CONFLICT(event_type) DO UPDATE SET image_url=excluded.image_url, updated_by=excluded.updated_by, updated_at=excluded.updated_at', (event_type, image_url, ctx.author.id, int(time.time())))
            return await ctx.send(f'✅ Saved the image for `{event_type}`. It will persist across restarts and be used in future embeds/announcements for that event until you change or remove it.')
        return await ctx.send('**Event image commands (developer only)**\n`!eventimage set <event> <https-image-URL>`\n`!eventimage show <event>`\n`!eventimage remove <event>`\n`!eventimage list`\nEvents: `rift`, `surge`, `fossil`, `champion`, `angler`, `showdown`. No image is shown unless you configure one.')

    @commands.command(name='devhelp', aliases=['devcommands', 'devcmds'], description='Developer-only: list current Pokémon and event administration commands.')
    async def devhelp(self, ctx):
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('🔒 This command is restricted to configured PokéVanta developers. Add your Discord user ID to OWNER_IDS / DISCORD_OWNER_IDS and restart the bot.')
        e = discord.Embed(title='🛠️ PokéVanta Developer Command Guide', description='Current developer tools for Pokémon gameplay, economy, and the Event Token shop. Double-check currency or inventory changes before confirming.', color=discord.Color.from_rgb(118, 83, 220))
        e.add_field(name='🎮 Pokémon & gameplay', value='`!pokemonadd @user <pokemon name>` — add normal Pokémon; prefix with `shiny` or `radiant` for variants (confirmation)\n`!removepokemon @user <box ID>` — remove Pokémon (confirmation)\n`!radiantremove @user <box ID>` — remove only a Radiant Pokémon (confirmation)\n`!mufasa <pokemon name> <IV %> <level>` — spawn a server-wide shiny; no arguments chooses a random shiny\n`!pass add @user <quantity>` — grant Raid Passes\n`!gameoff` / `!gameon` — maintenance pause/resume', inline=False)
        e.add_field(name='💰 Economy & inventory', value='`!coinsadd @user <amount>` / `!removecoins @user <amount>` — adjust VantaCoins\n`!eventtoken add @user <amount>` / `remove` — adjust Event Tokens\n`!eventitem add @user <event_relic|champion_trophy> <quantity>` / `remove` — manage shop collectibles', inline=False)
        e.add_field(name='🌌 Events & missions', value='`!event start <type>|<goal>|<hours>` — start global event\n`!event end` / `pause` / `resume` — manage event state\n`!event setgoal <points>` / `setduration <hours>` / `announce`\n`!eventimage set <event> <HTTPS URL>` / `show` / `remove` / `list`\n`!mprewards` / `!mpclaim` — weekly MP rewards (reset Monday 00:00 IST)', inline=False)
        e.add_field(name='🧩 Setup & logs', value='`!setupitememojis` — install shop item emojis\n`!setupvantacoin` — configure VantaCoin emoji\n`!gamelogs` — view developer Pokémon/trading/economy logs', inline=False)
        e.set_footer(text='Developer-only tools require an ID in OWNER_IDS. Weekly MP progress and claims roll over Monday 00:00 IST (UTC+05:30); lifetime MP remains intact.')
        await ctx.send(embed=e)

    @commands.command(name='eventtoken', aliases=['eventtokenadmin', 'etokenadmin'], description='Developer-only: add or remove a trainer’s Event Tokens.')
    async def eventtoken_admin(self, ctx, action: str = '', member: discord.Member = None, amount: int = None):
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('🔒 This command is restricted to configured PokéVanta developers.')
        action = (action or '').lower().strip()
        if action not in {'add', 'remove'} or member is None or amount is None:
            return await ctx.send('Usage: `!eventtoken add @user <amount>` or `!eventtoken remove @user <amount>`.')
        if amount <= 0 or amount > 1_000_000_000:
            return await ctx.send('❌ Amount must be between 1 and 1,000,000,000 Event Tokens.')
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_event_wallets(user_id,tokens) VALUES(?,0)', (member.id,))
            row = c.execute('SELECT tokens FROM pv_event_wallets WHERE user_id=?', (member.id,)).fetchone()
            old_balance = int(row[0]) if row else 0
            new_balance = old_balance + amount if action == 'add' else max(0, old_balance - amount)
            c.execute('UPDATE pv_event_wallets SET tokens=? WHERE user_id=?', (new_balance, member.id))
        actual = new_balance - old_balance
        verb = 'Added' if actual >= 0 else 'Removed'
        return await ctx.send(f'✅ {verb} **{abs(actual):,} Event Tokens** {"to" if actual >= 0 else "from"} {member.mention}. New balance: **{new_balance:,} Event Tokens**.')

    @commands.command(name='eventitem', aliases=['eventitemadmin', 'eshopadmin'], description='Developer-only: grant or remove permanent Event Shop collectibles.')
    async def eventitem_admin(self, ctx, action: str = '', member: discord.Member = None, item_key: str = '', quantity: int = 1):
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('🔒 This command is restricted to configured PokéVanta developers.')
        action = (action or '').lower().strip()
        item_key = (item_key or '').lower().strip()
        allowed = {'event_relic': 'Event Relic', 'champion_trophy': 'Champion Trophy'}
        if action not in {'add', 'remove'} or member is None or item_key not in allowed:
            return await ctx.send('Usage: `!eventitem add @user <event_relic|champion_trophy> <quantity>` or `!eventitem remove @user <event_relic|champion_trophy> <quantity>`.')
        if quantity <= 0 or quantity > 100000:
            return await ctx.send('❌ Quantity must be between 1 and 100,000.')
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_event_shop_inventory(user_id,item_key,quantity) VALUES(?,?,0)', (member.id, item_key))
            row = c.execute('SELECT quantity FROM pv_event_shop_inventory WHERE user_id=? AND item_key=?', (member.id, item_key)).fetchone()
            old_qty = int(row[0]) if row else 0
            new_qty = old_qty + quantity if action == 'add' else max(0, old_qty - quantity)
            c.execute('UPDATE pv_event_shop_inventory SET quantity=? WHERE user_id=? AND item_key=?', (new_qty, member.id, item_key))
        actual = new_qty - old_qty
        verb = 'Granted' if actual >= 0 else 'Removed'
        return await ctx.send(f'✅ {verb} **{abs(actual)} × {allowed[item_key]}** {"to" if actual >= 0 else "from"} {member.mention}. New quantity: **{new_qty}**.')

    @commands.command(name='eventtokens', aliases=['eventwallet', 'etokens'])
    async def eventtokens(self, ctx):
        """Show the trainer's persistent event-token balance."""
        with db() as c:
            row = c.execute('SELECT tokens FROM pv_event_wallets WHERE user_id=?', (ctx.author.id,)).fetchone()
        balance = int(row[0]) if row else 0
        e = discord.Embed(title='🪙 Event Token Wallet', description=f'{ctx.author.mention}, you have **{balance:,} Event Tokens**.\n\nEarn tokens by contributing to global events and claiming your event reward. Spend them with `!event shop` and `!event buy <item>`.', color=discord.Color.from_rgb(118,83,220))
        await ctx.send(embed=e)

    @commands.command(name='eventshop', aliases=['eshop'])
    async def eventshop(self, ctx):
        """Browse the Event Token shop."""
        items = [
            ('battle_cache', '🎒 Champion Supply Cache', '125 tokens', 'Receive 30 Rare Candies, 3 Elite Charged TMs, and 5 Raid Passes'),
            ('mp_bundle', '📘 Grand Mission Archive', '200 tokens', 'Receive 500 Mission Points'),
            ('event_relic', '🔮 Event Relic', '75 tokens', 'Collect 10 relics and exchange them for one random Shiny Legendary Pokémon'),
            ('champion_trophy', '🏆 Champion Trophy', '625 tokens', 'Premium permanent collectible for dedicated event grinders'),
        ]
        e = discord.Embed(title='🛍️ PokéVanta Event Shop', description='Trade your hard-earned Event Tokens for useful rewards and limited event collectibles. Purchases are permanent and token spending is checked atomically.', color=discord.Color.from_rgb(118,83,220))
        for key, name, price, desc in items:
            e.add_field(name=f'{name} · {price}', value=f'{desc}\n`!event buy {key}`', inline=False)
        e.set_footer(text='Check your balance with !event tokens • View owned collectibles with !event inventory')
        await ctx.send(embed=e)

    @commands.command(name='eventbuy', aliases=['ebuy'])
    async def eventbuy(self, ctx, *, item: str):
        """Buy an item from the Event Token shop."""
        item = item.strip().lower().replace(' ', '_')
        catalog = {
            'battle_cache': (125, '🎒 Champion Supply Cache', 'battle_cache'),
            'mp_bundle': (200, '📘 Grand Mission Archive', 'mp'),
            'event_relic': (75, '🔮 Event Relic', 'collectible'),
            'champion_trophy': (625, '🏆 Champion Trophy', 'collectible'),
        }
        if item not in catalog:
            return await ctx.send('❓ That item is not in the shop. Use `!event shop` to see available items and exact item keys.')
        cost, name, kind = catalog[item]
        uid = ctx.author.id
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_event_wallets(user_id,tokens) VALUES(?,0)', (uid,))
            row = c.execute('SELECT tokens FROM pv_event_wallets WHERE user_id=?', (uid,)).fetchone()
            if not row or int(row[0]) < cost:
                balance = int(row[0]) if row else 0
                return await ctx.send(f'🔒 **{name}** costs {cost} Event Tokens, but your balance is {balance}. Earn more through events!')
            c.execute('UPDATE pv_event_wallets SET tokens=tokens-? WHERE user_id=? AND tokens>=?', (cost, uid, cost))
            if kind == 'collectible':
                c.execute('INSERT INTO pv_event_shop_inventory(user_id,item_key,quantity) VALUES(?,?,1) ON CONFLICT(user_id,item_key) DO UPDATE SET quantity=quantity+1', (uid,item))
            elif kind == 'mp':
                c.execute('INSERT INTO pv_mission_points(user_id,points) VALUES(?,500) ON CONFLICT(user_id) DO UPDATE SET points=points+500', (uid,))
                week_key = pv_mp_week_key()
                c.execute('INSERT INTO pv_mp_weekly_points(user_id,week_key,points) VALUES(?,?,500) ON CONFLICT(user_id,week_key) DO UPDATE SET points=points+500', (uid,week_key))
        if kind == 'battle_cache':
            change_item(uid,'rare-candy',30); change_item(uid,'elite-charged-tm',3); change_item(uid,'raid-pass',5)
            result = '30 Rare Candies, 3 Elite Charged TMs, and 5 Raid Passes'
        elif kind == 'mp':
            result = '+500 Mission Points'
        else:
            result = 'added to your permanent Event Shop inventory'
        with db() as c:
            balance_row = c.execute('SELECT tokens FROM pv_event_wallets WHERE user_id=?', (uid,)).fetchone()
        balance = int(balance_row[0]) if balance_row else 0
        return await ctx.send(embed=discord.Embed(title='✅ Event Shop Purchase Complete', description=f'**Purchased:** {name}\n**Cost:** {cost} Event Tokens\n**Received:** {result}\n**Remaining balance:** {balance} 🪙', color=discord.Color.green()))

    async def eventexchange(self, ctx, *, item: str = 'relics'):
        """Exchange ten Event Relics for one random Shiny Legendary Pokémon."""
        item = item.strip().lower().replace(' ', '_')
        if item not in {'relic', 'relics', 'event_relic', 'event_relics', 'shiny_legendary'}:
            return await ctx.send('Usage: `!event exchange relics` — exchange **10 Event Relics** for one random Shiny Legendary Pokémon.')
        # Deliberately curated Legendary pool; mythical Pokémon are excluded.
        legendary_pool = [
            'articuno','zapdos','moltres','mewtwo','raikou','entei','suicune','lugia','ho-oh',
            'regirock','regice','registeel','latias','latios','kyogre','groudon','rayquaza',
            'uxie','mesprit','azelf','dialga','palkia','heatran','regigigas','giratina','cresselia',
            'cobalion','terrakion','virizion','tornadus','thundurus','landorus','reshiram','zekrom','kyurem',
            'xerneas','yveltal','zygarde','tapu-koko','tapu-lele','tapu-bulu','tapu-fini',
            'type-null','silvally','cosmog','cosmoem','solgaleo','lunala','necrozma',
            'zacian','zamazenta','eternatus','kubfu','urshifu','regieleki','regidrago','glastrier','spectrier','calyrex',
            'wo-chien','chien-pao','ting-lu','chi-yu','koraidon','miraidon','okidogi','munkidori','fezandipiti','ogerpon','terapagos'
        ]
        import random as _random
        chosen_name = _random.choice(legendary_pool)
        try:
            data = await pokemon_data(chosen_name)
        except Exception:
            return await ctx.send('⚠️ The Pokémon service is temporarily unavailable. No Relics were spent; please try again shortly.')
        level = 50
        hp = max_hp(data, level)
        uid = ctx.author.id
        with db() as c:
            row = c.execute("SELECT quantity FROM pv_event_shop_inventory WHERE user_id=? AND item_key='event_relic'", (uid,)).fetchone()
            quantity = int(row[0]) if row else 0
            if quantity < 10:
                return await ctx.send(f'🔮 You need **10 Event Relics** for this exchange. You currently have **{quantity}/10**. Buy more with `!event buy event_relic`.')
            # This reward is guaranteed Shiny, so it is routed into Unclaimed Storage.
            # Spend relics only after the eligibility and balance checks above succeed.
            c.execute("UPDATE pv_event_shop_inventory SET quantity=quantity-10 WHERE user_id=? AND item_key='event_relic' AND quantity>=10", (uid,))
            cur = c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp) VALUES(?,?,?,?,?,?,?)', (uid, data['id'], data['name'], level, 1, hp, hp))
            instance_id = cur.lastrowid
            rare_saved = bool(c.execute('SELECT 1 FROM pokemon WHERE instance_id=? AND user_id=? AND unclaimed=1',(instance_id,uid)).fetchone())
        reward_line = f'**Unclaimed ID:** `{instance_id}` · use `!unclaimed` to view it' if rare_saved else '**Result:** Unclaimed Storage was full (10/10), so the Shiny Legendary vanished.'
        e = discord.Embed(title='✨🔮 Relic Exchange Successful!', description=f'{ctx.author.mention} exchanged **10 Event Relics** for a random **Shiny Legendary Pokémon**!\n\n**Reward:** ✨ **{display_name(data)}** · Level **{level}**\n{reward_line}\n**Relics remaining:** **{quantity - 10}**', color=discord.Color.gold())
        e.set_footer(text='The Legendary is selected randomly from the Event Relic exchange pool.')
        await ctx.send(embed=e)

    @commands.command(name='eventinventory', aliases=['einventory', 'eventinv'])
    async def eventinventory(self, ctx):
        """Show permanent collectibles bought from the Event Token shop."""
        names = {'event_relic':'🔮 Event Relic', 'champion_trophy':'🏆 Champion Trophy'}
        with db() as c:
            rows = c.execute('SELECT item_key,quantity FROM pv_event_shop_inventory WHERE user_id=? AND quantity>0 ORDER BY item_key', (ctx.author.id,)).fetchall()
            wallet = c.execute('SELECT tokens FROM pv_event_wallets WHERE user_id=?', (ctx.author.id,)).fetchone()
        lines = [f'{names.get(key,key)} × **{qty}**' for key,qty in rows]
        e = discord.Embed(title='🎒 Event Shop Collection', description='\n'.join(lines) or 'No Event Shop collectibles yet. Visit `!event shop` to browse rewards.', color=discord.Color.from_rgb(118,83,220))
        e.add_field(name='Token balance', value=f'{int(wallet[0]) if wallet else 0:,} 🪙 Event Tokens', inline=False)
        await ctx.send(embed=e)

    @commands.command(name='events')
    async def events_catalog(self, ctx):
        """Show all global event types, descriptions, rewards, and participation rules."""
        await ctx.send(embed=pv_event_catalog_embed())

    @commands.command(name='eventinfo', aliases=['eventdetails'])
    async def eventinfo(self, ctx, *, event: str = ''):
        key = event.strip().lower().replace(' ', '_').replace('-', '_')
        aliases = {
            'rift': 'rift', 'mystery_of_the_rift': 'rift', 'mystery_rift': 'rift',
            'surge': 'surge', 'shiny_surge': 'surge',
            'fossil': 'fossil', 'fossil_frenzy': 'fossil',
            'champion': 'champion', 'champion_challenge': 'champion',
            'angler': 'angler', 'grand_angler_tournament': 'angler', 'tournament': 'angler',
            'showdown': 'showdown', 'vantacoin_showdown': 'showdown',
        }
        key = aliases.get(key, key)
        cfg = EVENT_TYPES.get(key)
        if not cfg:
            return await ctx.send('Usage: `!eventinfo <rift|surge|fossil|champion|angler|showdown>`.')
        activities = {
            'rift': 'Successful hunts: +2 · Catches: +5 · NPC battle wins: +8',
            'surge': 'Successful hunts: +2 · Catches: +3 · Shiny catches: +30 total',
            'fossil': 'Fossil Pokémon catches: +25 total',
            'champion': 'NPC battle wins: +10 · Legendary boss wins: +35',
            'angler': 'Common fish: +3 · Uncommon: +7 · Rare: +15 · Epic: +30 · Legendary: +60',
            'showdown': 'Completed mini-game: +10 · Win bonus: +15. Stake size does not affect points.',
        }
        stages = EVENT_STORY_STAGES.get(key, [])
        stage_text = '\n'.join(f'`{threshold}%` {name} — {desc}' for threshold, name, desc in stages) or 'Story stages are not configured.'
        e = discord.Embed(title=f"{cfg['title']} — Complete Info", description=cfg['description'], color=discord.Color.from_rgb(118,83,220))
        e.add_field(name='🎯 How to earn contribution', value=activities[key] + '\nJoin first with `!event join`; only qualifying actions after joining count.', inline=False)
        e.add_field(name='🎁 Rewards', value='25+ pts: 5 tokens · 75+ pts: 15 · 150+ pts: 30 · 300+ pts: 50.\nIf the community goal is reached: +20 Event Tokens and contribution-scaled Mission Points.', inline=False)
        e.add_field(name='🏅 Achievements', value=f"150+ pts: {cfg['flavor']} · 300+ pts: Elite Event Contributor · Top 3: permanent placement medal when claiming. Joining alone gives no badge.\nCommunity contribution value: {cfg['points']} points.", inline=False)
        e.add_field(name='📖 Story chapters', value=stage_text[:1024], inline=False)
        e.add_field(name='Commands', value='`!event` status · `!event rewards` tiers/tasks · `!event leaderboard` standings · `!event story` chapters · `!event claim` rewards · `!event badges` achievements', inline=False)
        await ctx.send(embed=pv_apply_event_image(e, key))

    @commands.command(name='eventhelp')
    async def eventhelp(self,ctx):
        description = """**Player commands**
`!missions [daily|weekly]` · View objectives
`!missionclaim` · Claim completed missions
`!missionboard` · Global mission rankings
`!mprewards` / `!mpclaim` · View and claim weekly MP milestones
`!events` · Event list | `!eventinfo <event>` · Full details for one event
`!event` · View the current global event
`!event join` · Register for the event
`!event rewards` · View rewards
`!event leaderboard` · Global event rankings
`!event claim` · Claim eligible event rewards
`!event shop` / `!event buy <item>` · Spend Event Tokens
`!event exchange relics` · Exchange 10 Event Relics for a random Shiny Legendary
`!event tokens` / `!event inventory` · Wallet and collectibles
Shop economy: 125-token Champion Supply Cache, 200-token MP bundle, 75-token Relic, 625-token Trophy
`!event history` · Event archive
`!event story` · View chapters and unlocks
`!event badges` · View your earned event achievements
`!fish` · Cast your line
`!fish inventory` · View your fish basket
`!fish sell all` / `!fish sell <quantity>` · Sell fish

**Developer commands**
`!event start <type>|<goal>|<hours>` · Start event (types: rift, surge, fossil, champion, angler, showdown)
`!event end` · End it
`!event pause` / `!event resume` · Pause or resume
`!event setgoal <points>` · Change target
`!event setduration <hours>` · Change remaining duration
`!event announce` · Reannounce event
`!eventimage set <event> <HTTPS image URL>` · Set persistent event art
`!eventimage show <event>` / `remove <event>` / `list` · Manage event art
`!eventtoken add/remove @user <amount>` · Adjust Event Tokens
`!eventitem add/remove @user <item_key> <quantity>` · Manage shop collectibles
`!devhelp` · Full developer command guide"""
        e=discord.Embed(title='🌌 PokéVanta Events & Missions', description=description, color=discord.Color.from_rgb(118,83,220))
        e.set_footer(text='Global event data is stored in the configured database file')
        await ctx.send(embed=e)


# ---------------------------------------------------------------------------
# PokéVanta MMORPG expansion. New systems use additive pv_* tables and the
# existing pokemon / inventory / players tables. No legacy tables are replaced.
# ---------------------------------------------------------------------------


class ExploreMiniGameView(discord.ui.View):
    """One-shot, trainer-owned exploration mini-game with safe reward handling."""
    def __init__(self, cog, ctx, game):
        super().__init__(timeout=60)
        self.cog = cog
        self.ctx = ctx
        self.game = game
        self.finished = False
        if game['kind'] == 'riddle':
            for index, option in enumerate(game['options']):
                button = discord.ui.Button(label=option[:80], style=discord.ButtonStyle.primary)
                async def choose(interaction, picked=index):
                    await self.resolve(interaction, picked)
                button.callback = choose
                self.add_item(button)
        else:
            for index, label in enumerate(('Open the mossy chest', 'Open the stone chest', 'Open the wooden chest')):
                button = discord.ui.Button(label=label, style=discord.ButtonStyle.secondary)
                async def choose(interaction, picked=index):
                    await self.resolve(interaction, picked)
                button.callback = choose
                self.add_item(button)

    async def resolve(self, interaction, picked):
        if interaction.user.id != self.ctx.author.id:
            return await interaction.response.send_message(
                'This discovery belongs to the trainer who started the exploration.',
                ephemeral=True,
            )
        if self.finished:
            return await interaction.response.send_message('This exploration event has already been completed.', ephemeral=True)

        self.finished = True
        for child in self.children:
            child.disabled = True

        uid = self.ctx.author.id
        if self.game['kind'] == 'riddle':
            if picked == self.game['answer']:
                loot = grant_game_reward(uid, xp=40, rolls=2)
                result = (
                    f'✅ Correct! **{self.game["explanation"]}**\n'
                    f'You earned **{loot}** and **40 XP**.'
                )
                title = '🧠 Riddle Solved!'
                color = discord.Color.gold()
            else:
                loot = grant_game_reward(uid, xp=5, rolls=1)
                correct = self.game['options'][self.game['answer']]
                result = (
                    f'Not quite! The answer was **{correct}**.\n'
                    f'The wandering researcher gives you **{loot}** and **5 XP** for trying.'
                )
                title = '📚 The Researcher Reveals the Answer'
                color = discord.Color.blurple()
        else:
            if picked == self.game['treasure']:
                loot = grant_game_reward(uid, xp=25, rolls=2)
                bonus = ''
                if random.random() < 0.35:
                    item = random.choice(('potion', 'super-potion', 'rare-candy', 'fast-tm'))
                    change_item(uid, item, 1)
                    bonus = f'\n🎒 Bonus find: **1 × {item.replace("-", " ").title()}**!'
                result = f'🎉 You found the hidden stash: **{loot}** and **25 XP**!{bonus}'
                title = '🗝️ Treasure Found!'
                color = discord.Color.gold()
            else:
                loot = grant_game_reward(uid, xp=5, rolls=1)
                result = f'The chest is empty, but you recover **{loot}** and gain **5 XP** tucked beneath it.'
                title = '📦 An Empty Chest'
                color = discord.Color.blurple()

        embed = discord.Embed(title=title, description=result, color=color)
        embed.set_footer(text='Exploration event completed • Explore again after your cooldown')
        await interaction.response.edit_message(embed=embed, view=self)

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        for child in self.children:
            child.disabled = True
        try:
            if getattr(self, 'message', None):
                await self.message.edit(
                    embed=discord.Embed(
                        title='🍃 The moment has passed',
                        description='The clues faded away before you could investigate them.',
                        color=discord.Color.dark_grey(),
                    ),
                    view=self,
                )
        except discord.HTTPException:
            pass


class AdventureStoryView(discord.ui.View):
    """Trainer-owned branching story. Every choice resolves once and pays once."""
    def __init__(self, ctx, story):
        super().__init__(timeout=75)
        self.ctx, self.story, self.finished = ctx, story, False
        for index, choice in enumerate(story['choices']):
            button = discord.ui.Button(label=choice['label'][:80], style=discord.ButtonStyle.primary)
            async def choose(interaction, picked=index):
                await self.resolve(interaction, picked)
            button.callback = choose
            self.add_item(button)

    async def resolve(self, interaction, picked):
        if interaction.user.id != self.ctx.author.id:
            return await interaction.response.send_message('Only the trainer who discovered this story can choose its path.', ephemeral=True)
        if self.finished:
            return await interaction.response.send_message('This story has already reached its ending.', ephemeral=True)
        self.finished = True
        for item in self.children:
            item.disabled = True
        outcome = self.story['choices'][picked]
        add_progress(self.ctx.author.id, xp=outcome['xp'])
        supply_count=max(1,int(outcome.get('coins',0))//500)
        supply_items=[]
        for _ in range(supply_count):
            item=random.choice(('rare-candy','potion','super-potion','raid-pass','fast-tm'))
            change_item(self.ctx.author.id,item,1); supply_items.append(item.replace('-', ' ').title())
        bonus = ''
        if outcome.get('item'):
            change_item(self.ctx.author.id, outcome['item'], 1)
            bonus = f"\n🎒 Found: **1 × {outcome['item'].replace('-', ' ').title()}**"
        embed = discord.Embed(
            title=outcome['title'],
            description=f"{outcome['text']}\n\n🎒 **Supplies:** {', '.join(supply_items)} · ✨ **+{outcome['xp']} XP**{bonus}",
            color=discord.Color.green() if outcome['xp'] >= 50 else discord.Color.blurple(),
        )
        embed.set_footer(text='Story completed • Your choice has been saved')
        await interaction.response.edit_message(embed=embed, view=self)

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        for item in self.children:
            item.disabled = True
        try:
            if getattr(self, 'message', None):
                await self.message.edit(content='⌛ The trail has gone quiet. This story has expired.', view=self)
        except discord.HTTPException:
            pass


class CavePuzzleView(discord.ui.View):
    """One-attempt cave puzzle with a trainer-only, one-time reward."""
    def __init__(self, cog, ctx, puzzle, day_key):
        super().__init__(timeout=75)
        self.cog, self.ctx, self.puzzle, self.day_key, self.finished = cog, ctx, puzzle, day_key, False
        for index, label in enumerate(puzzle['options']):
            button = discord.ui.Button(label=label[:80], style=discord.ButtonStyle.secondary)
            async def choose(interaction, picked=index):
                await self.resolve(interaction, picked)
            button.callback = choose
            self.add_item(button)

    async def resolve(self, interaction, picked):
        if interaction.user.id != self.ctx.author.id:
            return await interaction.response.send_message('This cave puzzle belongs to the trainer who entered it.', ephemeral=True)
        if self.finished:
            return await interaction.response.send_message('This puzzle has already been solved or attempted.', ephemeral=True)
        self.finished = True
        for item in self.children:
            item.disabled = True
        uid = self.ctx.author.id
        if picked == self.puzzle['answer']:
            xp=70
            loot=grant_game_reward(uid,xp=xp,rolls=3)
            bonus = ''
            if random.random() < 0.30:
                item = random.choice(('rare-candy', 'super-potion', 'potion'))
                change_item(uid, item, 1)
                bonus = f"\n🎒 Bonus: **1 × {item.replace('-', ' ').title()}**"
            self.cog._daily_progress(uid, 'cave_solver')
            with db() as c:
                c.execute('UPDATE pv_cave_daily SET completed=1 WHERE user_id=? AND day_key=?', (uid, self.day_key))
            desc = f"✅ {self.puzzle['explanation']}\n\nYou earned **{loot}** and **{xp} XP**.{bonus}"
            title, color = '💎 Cave Puzzle Solved!', discord.Color.gold()
        else:
            loot=grant_game_reward(uid,xp=10,rolls=1)
            desc = f"The mechanism resets. The answer was **{self.puzzle['options'][self.puzzle['answer']]}**.\nYou still earned **{loot}** and **10 XP** for trying."
            title, color = '🪨 The Cave Remains Sealed', discord.Color.dark_grey()
            with db() as c:
                c.execute('UPDATE pv_cave_daily SET completed=1 WHERE user_id=? AND day_key=?', (uid, self.day_key))
        embed = discord.Embed(title=title, description=desc, color=color)
        embed.set_footer(text='One cave puzzle attempt per day')
        await interaction.response.edit_message(embed=embed, view=self)

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        # A timed-out puzzle did not produce an answer; release its reserved daily attempt.
        with db() as c:
            c.execute('UPDATE pv_cave_daily SET completed=0 WHERE user_id=? AND day_key=? AND completed=2',
                      (self.ctx.author.id, self.day_key))
        for item in self.children:
            item.disabled = True
        try:
            if getattr(self, 'message', None):
                await self.message.edit(content='⌛ The cave mechanism has gone dormant. Your unfinished attempt was returned; you can try again today.', view=self)
        except discord.HTTPException:
            pass


class TypeMasterView(discord.ui.View):
    """One-question Pokémon type-immunity quiz."""
    def __init__(self, cog, ctx, quiz):
        super().__init__(timeout=60)
        self.cog, self.ctx, self.quiz, self.finished = cog, ctx, quiz, False
        for index, label in enumerate(quiz['options']):
            button = discord.ui.Button(label=label.title(), style=discord.ButtonStyle.primary)
            async def choose(interaction, picked=index):
                await self.resolve(interaction, picked)
            button.callback = choose
            self.add_item(button)

    async def resolve(self, interaction, picked):
        if interaction.user.id != self.ctx.author.id:
            return await interaction.response.send_message('Only the trainer who started this quiz can answer.', ephemeral=True)
        if self.finished:
            return await interaction.response.send_message('This quiz question has already been answered.', ephemeral=True)
        self.finished = True
        for item in self.children:
            item.disabled = True
        uid = self.ctx.author.id
        correct = picked == self.quiz['answer']
        if correct:
            day = self.cog._day_key()
            with db() as c:
                c.execute('INSERT OR IGNORE INTO pv_type_daily(user_id,day_key,completed) VALUES(?,?,0)', (uid, day))
                first = c.execute('UPDATE pv_type_daily SET completed=1 WHERE user_id=? AND day_key=? AND completed=0', (uid, day)).rowcount
            if first:
                xp = 45
                loot = grant_game_reward(uid, xp=xp, rolls=2)
                self.cog._daily_progress(uid, 'type_scholar')
                reward = f'You earned **{loot}** and **{xp} XP**.'
            else:
                reward = 'You already claimed today’s Type Master reward, but your type knowledge is sharp!'
            title, color = '⚡ Type Master: Correct!', discord.Color.gold()
            desc = f"**{self.quiz['options'][self.quiz['answer']].title()}** is immune to {self.quiz['attack'].title()}-type moves.\n{reward}"
        else:
            loot = grant_game_reward(uid, xp=5, rolls=1)
            title, color = '📘 Type Master: Not Quite!', discord.Color.blurple()
            desc = f"The correct answer is **{self.quiz['options'][self.quiz['answer']].title()}**. It takes no damage from {self.quiz['attack'].title()}-type moves. You earned **{loot}** and **5 XP** for participating."
        embed = discord.Embed(title=title, description=desc, color=color)
        embed.set_footer(text='A Type Master reward can be claimed once per day')
        await interaction.response.edit_message(embed=embed, view=self)

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        for item in self.children:
            item.disabled = True
        try:
            if getattr(self, 'message', None):
                await self.message.edit(content='⌛ The quiz timed out. Try Type Master again when you are ready.', view=self)
        except discord.HTTPException:
            pass


class MMORPG(commands.Cog):
    REGIONS = {
        'kanto': (1,151, ['Pallet Town','Viridian Forest','Mt. Moon','Cerulean Cape','Power Plant','Seafoam Islands','Victory Road']),
        'johto': (152,251, ['New Bark Town','Ilex Forest','Ruins of Alph','Lake of Rage','Burned Tower','Whirl Islands','Mt. Silver']),
        'hoenn': (252,386, ['Littleroot Town','Petalburg Woods','Granite Cave','Mt. Chimney','Meteor Falls','Seafloor Cavern','Sky Pillar']),
        'sinnoh': (387,493, ['Twinleaf Town','Eterna Forest','Mt. Coronet','Fuego Ironworks','Lake Acuity','Turnback Cave','Spear Pillar']),
        'unova': (494,649, ['Nuvema Town','Pinwheel Forest','Chargestone Cave','Desert Resort','Dragonspiral Tower','Relic Castle','Giant Chasm']),
        'kalos': (650,721, ['Vaniville Town','Santalune Forest','Reflection Cave','Frost Cavern','Lost Hotel','Sea Spirit’s Den','Victory Road']),
        'alola': (722,809, ['Iki Town','Verdant Cavern','Lush Jungle','Vast Poni Canyon','Haina Desert','Resolution Cave','Altar of the Sunne']),
        'galar': (810,905, ['Postwick','Slumbering Weald','Glimwood Tangle','Galar Mine','Crown Tundra','Dynamax Adventure','Energy Plant']),
        'paldea': (906,1025, ['Cabo Poco','South Province','Tagtree Thicket','Asado Desert','Glaseado Mountain','Area Zero','Zero Lab']),
    }
    HIDDEN_LOCATIONS = {
        'kanto': ['Whispering Glade', 'Moonlit Grotto'],
        'johto': ['Bellflower Hollow', 'Silverleaf Spring'],
        'hoenn': ['Cloudfall Basin', 'Emberroot Cavern'],
        'sinnoh': ['Starlit Hollow', 'Frostglass Shrine'],
        'unova': ['Echoing Burrow', 'Obsidian Garden'],
        'kalos': ['Prismwild Grove', 'Duskpetal Ruins'],
        'alola': ['Lunafall Cove', 'Sunken Star Pool'],
        'galar': ['Thornveil Hollow', 'Glimmerdeep Mine'],
        'paldea': ['Forgotten Canopy', 'Crystalwind Hollow'],
    }
    # Daily exploration tasks each award a different useful supply, not just coins/XP.
    # Shape: (description, target, coins, XP, bonus_item, bonus_quantity).
    DAILY_EXPLORATION_MISSIONS = {
        'trailblazer': ('Explore 3 times', 3, 0, 25, 'rare-candy', 2),
        'type_scholar': ('Answer a Type Master quiz correctly', 1, 0, 40, 'fast-tm', 1),
        'cave_solver': ('Attempt a mystery cave puzzle', 1, 0, 60, 'super-potion', 2),
    }
    # Each Legendary story arc has its own themed reward bundle.
    # Shape: (title, region, goal, guardian, reward_bundle).
    QUESTS = {
        'sky_awakening': ('The Sky’s Awakening', 'hoenn', 12, 'Rayquaza', {'coins':12000,'xp':220,'items':{'fast-tm':1,'potion':3}}),
        'creation_trio': ('Echoes of Creation', 'sinnoh', 18, 'Dialga', {'coins':18000,'xp':300,'items':{'charged-tm':1,'rare-candy':2}}),
        'guardian_trial': ('Guardians of the Brass Tower', 'johto', 15, 'Lugia', {'coins':10000,'xp':260,'items':{'super-potion':3,'raid-pass':1}}),
        'abyssal_awaken': ('The Abyssal Awakening', 'hoenn', 20, 'Kyogre', {'coins':22000,'xp':400,'items':{'elite-charged-tm':1,'rare-candy':3}}),
        'unova_legend': ('The Dragon’s Truth', 'unova', 18, 'Reshiram', {'coins':16000,'xp':340,'items':{'raid-pass':2,'full-restore':1}}),
    }
    MEGA_STONES = {
        'venusaur': 'venusaurite', 'charizard': 'charizardite', 'blastoise': 'blastoisinite',
        'alakazam': 'alakazite', 'gengar': 'gengarite', 'kangaskhan': 'kangaskhanite',
        'pinsir': 'pinsirite', 'gyarados': 'gyaradosite', 'aerodactyl': 'aerodactylite',
        'mewtwo': 'mewtwonite', 'ampharos': 'ampharosite', 'scizor': 'scizorite',
        'heracross': 'heracronite', 'houndoom': 'houndoominite', 'tyranitar': 'tyranitarite',
        'blaziken': 'blazikenite', 'gardevoir': 'gardevoirite', 'mawile': 'mawilite',
        'aggron': 'aggronite', 'medicham': 'medichamite', 'manectric': 'manectite',
        'banette': 'banettite', 'absol': 'absolite', 'garchomp': 'garchompite',
        'lucario': 'lucarionite', 'abomasnow': 'abomasite', 'metagross': 'metagrossite',
        'salamence': 'salamencite', 'kangaskhan': 'kangaskhanite', 'sableye': 'sablenite',
        'sharpedo': 'sharpedonite', 'camerupt': 'cameruptite', 'altaria': 'altarianite',
        'lopunny': 'lopunnite', 'gallade': 'galladite', 'audino': 'audinite',
    }

    # Regional trainer teams and gym leaders. These are authored encounters, not random reward drops.
    REGION_TRAINERS = {
        'kanto': [('bug_catcher','Bug Catcher','Viridian Forest',['caterpie','butterfree']),('hiker','Hiker','Mt. Moon',['geodude','onix']),('swimmer','Swimmer','Cerulean Cape',['psyduck','goldeen'])],
        'johto': [('bug_catcher','Bug Catcher','Ilex Forest',['spinarak','scyther']),('sage','Sage','Ruins of Alph',['bellsprout','hoothoot']),('hiker','Hiker','Mt. Silver',['onix','donphan'])],
        'hoenn': [('ranger','Ranger','Petalburg Woods',['shroomish','roselia']),('hiker','Hiker','Granite Cave',['aron','lairon']),('swimmer','Swimmer','Seafloor Cavern',['wailmer','sharpedo'])],
        'sinnoh': [('bug_catcher','Bug Catcher','Eterna Forest',['kricketune','vespiquen']),('hiker','Hiker','Mt. Coronet',['nosepass','medicham']),('ace_trainer','Ace Trainer','Spear Pillar',['luxray','garchomp'])],
        'unova': [('ranger','Ranger','Pinwheel Forest',['lillipup','sawsbuck']),('scientist','Scientist','Chargestone Cave',['klink','galvantula']),('veteran','Veteran','Giant Chasm',['cryogonal','bisharp'])],
        'kalos': [('bug_catcher','Bug Catcher','Santalune Forest',['scatterbug','vivillon']),('hiker','Hiker','Reflection Cave',['roggenrola','carbink']),('ace_trainer','Ace Trainer','Victory Road',['hawlucha','aegislash'])],
        'alola': [('trial_guide','Trial Guide','Verdant Cavern',['yungoos','gumshoos']),('ranger','Ranger','Lush Jungle',['fomantis','lurantis']),('veteran','Veteran','Vast Poni Canyon',['toucannon','kommo-o'])],
        'galar': [('schoolboy','Schoolboy','Slumbering Weald',['wooloo','corvisquire']),('worker','Worker','Galar Mine',['rolycoly','coalossal']),('veteran','Veteran','Crown Tundra',['frosmoth','mamoswine'])],
        'paldea': [('student','Student','South Province',['lechonk','pawmi']),('ranger','Ranger','Tagtree Thicket',['shroodle','grafaiai']),('veteran','Veteran','Area Zero',['iron-treads','roaring-moon'])],
    }
    GYM_LEADERS = {
        'kanto': ('Brock','Boulder Badge','Victory Road',['geodude','onix','rhydon']),
        'johto': ('Whitney','Plain Badge','Mt. Silver',['clefairy','miltank','granbull']),
        'hoenn': ('Roxanne','Stone Badge','Sky Pillar',['geodude','nosepass','aron']),
        'sinnoh': ('Roark','Coal Badge','Spear Pillar',['geodude','cranidos','rampardos']),
        'unova': ('Lenora','Basic Badge','Giant Chasm',['herdier','watchog','unfezant']),
        'kalos': ('Viola','Bug Badge','Victory Road',['surskit','vivillon','pinsir']),
        'alola': ('Hala','Fightinium Trial','Altar of the Sunne',['makuhita','crabrawler','hariyama']),
        'galar': ('Milo','Grass Badge','Energy Plant',['gossifleur','eldegoss','flapple']),
        'paldea': ('Katy','Bug Badge','Zero Lab',['nymble','tarountula','lokix']),
    }
    RIVAL_TEAMS = {
        'kanto':['eevee','kadabra','arcanine'], 'johto':['bayleef','crobat','ampharos'],
        'hoenn':['grovyle','loudred','manectric'], 'sinnoh':['staravia','floatzel','lucario'],
        'unova':['dewott','zebstrika','krookodile'], 'kalos':['frogadier','flabebe','pyroar'],
        'alola':['dartrix','lycanroc','vikavolt'], 'galar':['drizzile','corvisquire','drednaw'],
        'paldea':['floragato','kilowattrel','ceruledge'],
    }
    GUILD_FOUNDING_FEE = 5_000_000
    GUILD_WEEKLY_MISSIONS = {
        'explore': ('Explore as a guild', 25, 500),
        'trainer': ('Defeat regional trainers', 8, 750),
        'dungeon': ('Clear dungeon floors', 10, 1000),
    }


    def __init__(self, bot):
        self.bot = bot
        self.active_rpg_starts = set()

    def _day_key(self):
        return datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%Y-%m-%d')

    def _ensure_daily_exploration(self, uid):
        day = self._day_key()
        with db() as c:
            for key, (_, target, coins, xp, item, qty) in self.DAILY_EXPLORATION_MISSIONS.items():
                c.execute('INSERT OR IGNORE INTO pv_explore_daily(user_id,day_key,mission_key,progress,target,claimed,reward_coins,reward_xp,reward_item,reward_qty) VALUES(?,?,?,0,?,0,?,?,?,?)', (uid,day,key,target,coins,xp,item,qty))
                # Refresh today's unclaimed reward definition after an update; never alter a reward already claimed.
                c.execute('UPDATE pv_explore_daily SET reward_coins=?,reward_xp=?,reward_item=?,reward_qty=? WHERE user_id=? AND day_key=? AND mission_key=? AND claimed=0', (coins,xp,item,qty,uid,day,key))
        return day

    def _daily_progress(self, uid, mission_key, amount=1):
        if mission_key not in self.DAILY_EXPLORATION_MISSIONS:
            return
        day = self._ensure_daily_exploration(uid)
        with db() as c:
            c.execute('UPDATE pv_explore_daily SET progress=MIN(target,progress+?) WHERE user_id=? AND day_key=? AND mission_key=?', (max(0,int(amount)),uid,day,mission_key))

    async def cog_check(self, ctx):
        if GAMEPLAY_MAINTENANCE_ENABLED:
            await ctx.send('🛠️ **PokéVanta is currently under maintenance.** Please try again later.')
            return False
        with db() as c:
            row=c.execute('SELECT started FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
        if not row or not row[0]:
            await ctx.send('🧭 Start your adventure first with `!start`.')
            return False
        return True

    async def cog_load(self):
        with db() as c:
            c.executescript('''
            CREATE TABLE IF NOT EXISTS pv_travel(user_id INTEGER PRIMARY KEY, region TEXT NOT NULL DEFAULT 'kanto', location TEXT NOT NULL DEFAULT 'Pallet Town', explored INTEGER NOT NULL DEFAULT 0, updated_at INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS pv_region_unlocks(user_id INTEGER NOT NULL, region TEXT NOT NULL, unlocked_at INTEGER NOT NULL, PRIMARY KEY(user_id,region));
            CREATE TABLE IF NOT EXISTS pv_region_progress(user_id INTEGER NOT NULL, region TEXT NOT NULL, explorations INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,region));
            CREATE TABLE IF NOT EXISTS pv_explore_cooldowns(user_id INTEGER PRIMARY KEY, last_explore INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS pv_eggs(egg_id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL, egg_type TEXT NOT NULL, region TEXT NOT NULL, progress INTEGER NOT NULL DEFAULT 0, required INTEGER NOT NULL, created_at INTEGER NOT NULL, source TEXT NOT NULL DEFAULT 'exploration', hatched INTEGER NOT NULL DEFAULT 0);
            CREATE INDEX IF NOT EXISTS idx_pv_eggs_user ON pv_eggs(user_id,hatched,egg_id);
            CREATE TABLE IF NOT EXISTS pv_egg_claims(user_id INTEGER PRIMARY KEY, claimed_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS pv_quest_progress(user_id INTEGER NOT NULL, quest_key TEXT NOT NULL, progress INTEGER NOT NULL DEFAULT 0, claimed INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id,quest_key));
            CREATE TABLE IF NOT EXISTS pv_dungeon_runs(user_id INTEGER PRIMARY KEY, dungeon TEXT NOT NULL, floor INTEGER NOT NULL DEFAULT 1, max_floor INTEGER NOT NULL DEFAULT 10, started_at INTEGER NOT NULL, state TEXT NOT NULL DEFAULT 'active');
            CREATE TABLE IF NOT EXISTS pv_dungeon_history(run_id INTEGER PRIMARY KEY AUTOINCREMENT,user_id INTEGER NOT NULL,dungeon TEXT NOT NULL,floor_reached INTEGER NOT NULL,result TEXT NOT NULL,finished_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS pv_guilds(guild_id INTEGER PRIMARY KEY AUTOINCREMENT,name TEXT NOT NULL COLLATE NOCASE UNIQUE,owner_id INTEGER NOT NULL,level INTEGER NOT NULL DEFAULT 1,xp INTEGER NOT NULL DEFAULT 0,created_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS pv_guild_members(user_id INTEGER PRIMARY KEY,guild_id INTEGER NOT NULL,role TEXT NOT NULL DEFAULT 'member',joined_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS pv_guild_contributions(user_id INTEGER NOT NULL,guild_id INTEGER NOT NULL,week_key TEXT NOT NULL,points INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,guild_id,week_key));
            CREATE TABLE IF NOT EXISTS pv_mega_stones(user_id INTEGER NOT NULL,stone TEXT NOT NULL,quantity INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,stone));
            CREATE TABLE IF NOT EXISTS pv_mega_active(user_id INTEGER PRIMARY KEY,instance_id INTEGER NOT NULL,activated_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS pv_mega_history(user_id INTEGER NOT NULL,instance_id INTEGER NOT NULL,used_at INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS pv_hidden_locations(user_id INTEGER NOT NULL,region TEXT NOT NULL,location TEXT NOT NULL,unlocked_at INTEGER NOT NULL,PRIMARY KEY(user_id,region,location));
            CREATE TABLE IF NOT EXISTS pv_explore_daily(user_id INTEGER NOT NULL,day_key TEXT NOT NULL,mission_key TEXT NOT NULL,progress INTEGER NOT NULL DEFAULT 0,target INTEGER NOT NULL,claimed INTEGER NOT NULL DEFAULT 0,reward_coins INTEGER NOT NULL,reward_xp INTEGER NOT NULL,PRIMARY KEY(user_id,day_key,mission_key));
            CREATE TABLE IF NOT EXISTS pv_cave_daily(user_id INTEGER NOT NULL,day_key TEXT NOT NULL,completed INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,day_key));
            CREATE TABLE IF NOT EXISTS pv_type_daily(user_id INTEGER NOT NULL,day_key TEXT NOT NULL,completed INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(user_id,day_key));
            CREATE INDEX IF NOT EXISTS idx_pv_explore_daily_user_day ON pv_explore_daily(user_id,day_key);
            CREATE TABLE IF NOT EXISTS pv_rpg_profiles(user_id INTEGER PRIMARY KEY,trainer_xp INTEGER NOT NULL DEFAULT 0,trainer_level INTEGER NOT NULL DEFAULT 1);
            CREATE TABLE IF NOT EXISTS pv_rpg_trainer_wins(user_id INTEGER NOT NULL,region TEXT NOT NULL,trainer_key TEXT NOT NULL,won_at INTEGER NOT NULL,PRIMARY KEY(user_id,region,trainer_key));
            CREATE TABLE IF NOT EXISTS pv_rpg_badges(user_id INTEGER NOT NULL,region TEXT NOT NULL,badge_name TEXT NOT NULL,earned_at INTEGER NOT NULL,PRIMARY KEY(user_id,region));
            CREATE TABLE IF NOT EXISTS pv_rpg_rival_wins(user_id INTEGER NOT NULL,region TEXT NOT NULL,won_at INTEGER NOT NULL,PRIMARY KEY(user_id,region));
            CREATE TABLE IF NOT EXISTS pv_rpg_cooldowns(user_id INTEGER PRIMARY KEY,last_battle INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS pv_guild_missions(guild_id INTEGER NOT NULL,week_key TEXT NOT NULL,mission_key TEXT NOT NULL,progress INTEGER NOT NULL DEFAULT 0,claimed INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(guild_id,week_key,mission_key));
            CREATE TABLE IF NOT EXISTS pv_guild_boss_weekly(guild_id INTEGER NOT NULL,week_key TEXT NOT NULL,progress INTEGER NOT NULL DEFAULT 0,claimed INTEGER NOT NULL DEFAULT 0,PRIMARY KEY(guild_id,week_key));
            CREATE TABLE IF NOT EXISTS pv_guild_boss_attempts(guild_id INTEGER NOT NULL,week_key TEXT NOT NULL,user_id INTEGER NOT NULL,won_at INTEGER NOT NULL,PRIMARY KEY(guild_id,week_key,user_id));
            ''')
        with db() as c:
            daily_cols={r[1] for r in c.execute('PRAGMA table_info(pv_explore_daily)').fetchall()}
            if 'reward_item' not in daily_cols: c.execute("ALTER TABLE pv_explore_daily ADD COLUMN reward_item TEXT NOT NULL DEFAULT ''")
            if 'reward_qty' not in daily_cols: c.execute('ALTER TABLE pv_explore_daily ADD COLUMN reward_qty INTEGER NOT NULL DEFAULT 0')

    def _grant_trainer_xp(self, uid, amount):
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_rpg_profiles(user_id) VALUES(?)',(uid,))
            c.execute('UPDATE pv_rpg_profiles SET trainer_xp=trainer_xp+? WHERE user_id=?',(max(0,int(amount)),uid))
            row=c.execute('SELECT trainer_xp,trainer_level FROM pv_rpg_profiles WHERE user_id=?',(uid,)).fetchone()
            total,level=row
            while total >= level*500:
                total -= level*500
                level += 1
            c.execute('UPDATE pv_rpg_profiles SET trainer_xp=?,trainer_level=? WHERE user_id=?',(total,level,uid))
            return level,total

    def _rpg_cooldown_remaining(self, uid):
        with db() as c:
            row=c.execute('SELECT last_battle FROM pv_rpg_cooldowns WHERE user_id=?',(uid,)).fetchone()
        return max(0,20-(int(time.time())-(row[0] if row else 0)))

    def _rpg_start_cooldown(self, uid):
        with db() as c:
            c.execute('INSERT INTO pv_rpg_cooldowns(user_id,last_battle) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET last_battle=excluded.last_battle',(uid,int(time.time())))

    async def _start_rpg_battle(self, ctx, opponent_names, opponent_level, title, on_win, *, allow_cooldown=True):
        uid=ctx.author.id
        active=ACTIVE_VIEWS.get(uid)
        if active is not None or uid in self.active_rpg_starts:
            return await ctx.send('⚠️ Finish your current battle or encounter before starting an RPG challenge.')
        with db() as c:
            if c.execute('SELECT 1 FROM encounters WHERE user_id=? UNION SELECT 1 FROM boss_encounters WHERE user_id=? UNION SELECT 1 FROM raid_encounters WHERE user_id=?',(uid,uid,uid)).fetchone():
                return await ctx.send('⚠️ Finish your current hunt, raid or Legendary encounter before starting an RPG challenge.')
            party=c.execute('SELECT DISTINCT p.* FROM team t JOIN pokemon p ON p.instance_id=t.instance_id WHERE t.user_id=? AND p.hp>0 ORDER BY t.slot',(uid,)).fetchall()
        if not party:
            return await ctx.send('❌ You need at least one healthy Pokémon in your team. Use `!setteam <Pokémon ID> <slot>` and heal it first.')
        if allow_cooldown:
            remaining=self._rpg_cooldown_remaining(uid)
            if remaining:return await ctx.send(f'⏳ RPG battle cooldown: wait **{remaining}s** before another challenge.')
        self.active_rpg_starts.add(uid)
        try:
            status=await ctx.send(f'⚔️ Preparing **{title}**… loading the opposing team.')
            enemies=[]
            try:
                for species in opponent_names:
                    enemy=await pokemon_data(species)
                    enemy['_level']=max(1,min(300,int(opponent_level)))
                    enemies.append(enemy)
            except Exception as exc:
                print(f'[RPG OPPONENT LOAD ERROR] {title}: {exc!r}')
                return await status.edit(content='⚠️ The Pokémon data service could not load this opponent. No battle was started; try again shortly.')
            view=NPCBattleView(uid,party[0],enemies[0])
            view.trainer_mode=True
            view.trainer_label=title
            view.trainer_team=enemies
            view.trainer_index=0
            view.trainer_complete_callback=on_win
            view.trainer_rewards_done=False
            view.party=list(party)
            await view.build()
            own_data=await pokemon_data(party[0][2])
            e=discord.Embed(title=f'⚔️ {title}',description=(f'**Your team:** {len(party)} healthy Pokémon\n'
                f'**Lead:** {party[0][3].title()} Lv.{party[0][4]} · HP {hp_bar(party[0][8],party[0][9])}\n\n'
                f'**Opponent:** {display_name(enemies[0])} Lv.{enemies[0]["_level"]}\n'
                f'**Opposing team:** {len(enemies)} Pokémon\nHP {hp_bar(view.enemy_hp,view.enemy_max_hp)}\n\n'
                'Choose a move using the buttons. Switch Pokémon when your active Pokémon needs help.'),color=discord.Color.red())
            art=[]
            try:
                own_art=await battle_sprite_file(own_data,shiny=bool(len(party[0])>6 and party[0][6]),radiant=bool(len(party[0])>12 and party[0][12]));e.set_thumbnail(url=f'attachment://{own_art.filename}');art.append(own_art)
            except Exception as exc: print(f'[RPG PLAYER ART] {exc!r}')
            try:
                enemy_art=await battle_sprite_file(enemies[0],shiny=bool(enemies[0].get('_shiny') or enemies[0].get('shiny')),radiant=bool(enemies[0].get('_radiant') or enemies[0].get('radiant')));e.set_image(url=f'attachment://{enemy_art.filename}');art.append(enemy_art)
            except Exception as exc: print(f'[RPG ENEMY ART] {exc!r}')
            view.message=status
            await status.edit(content=None,embed=e,view=view,attachments=art)
            ACTIVE_VIEWS[uid]=view
            self._rpg_start_cooldown(uid)
            return view

        finally:
            self.active_rpg_starts.discard(uid)

    @commands.command(name='rpg', aliases=['mmorpg','adventurehelp'], description='Show the complete MMORPG adventure guide.')
    async def rpg_guide(self,ctx):
        e=discord.Embed(title='🧭 PokéVanta MMORPG — How to Play',description=(
            '**1. Start and prepare**\n`!start` → `!team` → `!setteam <Pokémon ID> <slot>` → `!select <Pokémon ID>`. Keep your team healthy with Potions.\n\n'
            '**2. Explore the world**\n`!regions` shows regions, `!region` shows your current location, `!travel <location>` moves you, and `!explore` discovers Pokémon, eggs, items, events and progress. Hidden locations unlock as you explore.\n\n'
            '**3. Fight trainers**\nUse `!trainers` at your current location, then `!trainer challenge <name>`. Battles use your existing move buttons, type matchups, status effects, held items and team switching.\n\n'
            '**4. Earn badges and beat rivals**\nDefeat all three regional trainers, travel to the gym location shown by `!gyms`, then use `!gym challenge`. `!badges` shows your achievements. Badges unlock the next region; use `!rival` after a badge to complete that region’s rival chapter.\n\n'
            '**5. Clear dungeons**\n`!dungeon list` → `!dungeon enter <name>` → `!dungeon explore`. Each floor starts a real Pokémon battle. Beat the enemy to advance; every fifth floor has a milestone reward. `!dungeon status` checks progress and `!dungeon leave` ends the run.\n\n'
            '**6. Story, eggs and Mega Evolution**\nUse `!quests` / `!quest`, `!egg`, `!eggs`, `!mega stones` and `!mega activate <Pokémon ID>`. Legendary quest rewards and battles remain separate.\n\n'
            '**7. Join a guild**\n`!guild create <name>` costs **5,000,000 VantaCoins**. Joining an existing guild is free. Use `!guild info`, `!guild contribute <amount>`, `!guild missions`, `!guild mission claim <key>` and `!guild boss challenge`. Five different guild members must win the weekly boss challenge to earn its shared Guild XP reward.'))
        e.add_field(name='Useful commands',value='`!rpgprofile` · `!trainers` · `!trainer challenge <name>` · `!gyms` · `!gym challenge` · `!badges` · `!rival` · `!dungeon` · `!quests` · `!guild missions` · `!guild boss challenge`',inline=False)
        e.set_footer(text='RPG trainer battles and dungeon battles use your existing Pokémon battle system. Keep a healthy team ready!')
        await ctx.send(embed=e)

    @commands.command(name='rpgprofile', aliases=['trainerprofile'], description='View your MMORPG trainer progression.')
    async def rpg_profile(self,ctx):
        uid=ctx.author.id
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_rpg_profiles(user_id) VALUES(?)',(uid,))
            xp,level=c.execute('SELECT trainer_xp,trainer_level FROM pv_rpg_profiles WHERE user_id=?',(uid,)).fetchone()
            wins=c.execute('SELECT COUNT(*) FROM pv_rpg_trainer_wins WHERE user_id=?',(uid,)).fetchone()[0]
            badges=c.execute('SELECT COUNT(*) FROM pv_rpg_badges WHERE user_id=?',(uid,)).fetchone()[0]
            rivals=c.execute('SELECT COUNT(*) FROM pv_rpg_rival_wins WHERE user_id=?',(uid,)).fetchone()[0]
        await ctx.send(embed=discord.Embed(title=f'🧑‍🚀 {ctx.author.display_name} · RPG Profile',description=f'**Trainer Level:** {level}\n**Trainer XP:** {xp}/{level*500}\n**Trainers defeated:** {wins}\n**Gym badges:** {badges}/9\n**Rivals defeated:** {rivals}/9',color=discord.Color.blurple()))

    @commands.command(name='trainers', description='Show trainers available at your current MMORPG location.')
    async def trainers(self,ctx):
        region,location,_=self._travel(ctx.author.id)
        entries=[x for x in self.REGION_TRAINERS.get(region,[]) if x[2].lower()==location.lower()]
        if not entries:return await ctx.send(f'👣 No regional trainer is waiting at **{location}**. Travel to another location in {region.title()} and use `!trainers` again.')
        with db() as c:
            lines=[]
            for key,name,place,team in entries:
                won=bool(c.execute('SELECT 1 FROM pv_rpg_trainer_wins WHERE user_id=? AND region=? AND trainer_key=?',(ctx.author.id,region,key)).fetchone())
                lines.append(f'**{name}** · {"Defeated ✅" if won else "Ready to challenge"}\nTeam: {", ".join(x.title() for x in team)}\nChallenge: `!trainer challenge {name}`')
        await ctx.send(embed=discord.Embed(title=f'👤 Trainers · {location}',description='\n\n'.join(lines),color=discord.Color.blurple()))

    @commands.group(name='trainer',invoke_without_command=True)
    async def trainer(self,ctx):
        await ctx.send('Use `!trainers` to find trainers at your current location, then `!trainer challenge <name>` to battle one.')

    @trainer.command(name='challenge')
    async def trainer_challenge(self,ctx,*,name:str):
        region,location,_=self._travel(ctx.author.id)
        found=next((x for x in self.REGION_TRAINERS.get(region,[]) if x[2].lower()==location.lower() and (x[0].lower()==name.lower().replace(' ','_') or x[1].lower()==name.lower())),None)
        if not found:return await ctx.send('❌ That trainer is not at your current location. Use `!trainers` to see who you can challenge here.')
        key,label,place,team=found
        with db() as c:
            if c.execute('SELECT 1 FROM pv_rpg_trainer_wins WHERE user_id=? AND region=? AND trainer_key=?',(ctx.author.id,region,key)).fetchone():return await ctx.send('✅ You have already defeated this trainer. Find another trainer or challenge the regional gym.')
        lead=await owned_lead(ctx.author.id)
        level=max(3,min(300,(lead[4] if lead else 5)+2))
        async def won(inter):
            with db() as c:c.execute('INSERT OR IGNORE INTO pv_rpg_trainer_wins(user_id,region,trainer_key,won_at) VALUES(?,?,?,?)',(ctx.author.id,region,key,int(time.time())))
            add_progress(ctx.author.id,coins=250,xp=0)
            rpg_level,rpg_xp=self._grant_trainer_xp(ctx.author.id,100)
            await self._guild_contribute(ctx.author.id,5)
            await self._guild_mission_progress(ctx.author.id,'trainer')
            await inter.followup.send(f'🏅 You defeated **{label}**! +250 VantaCoins · +100 Trainer XP (Trainer Lv.{rpg_level}). Regional trainer progress: use `!gyms` to check your gym unlock.',ephemeral=False)
        return await self._start_rpg_battle(ctx,team,level,f'{label} · {region.title()}',won)

    @commands.command(name='gyms',description='View regional gym leaders and badge requirements.')
    async def gyms(self,ctx):
        region,location,_=self._travel(ctx.author.id)
        with db() as c:
            lines=[]
            for key,(leader,badge,gym_location,team) in self.GYM_LEADERS.items():
                wins=c.execute('SELECT COUNT(*) FROM pv_rpg_trainer_wins WHERE user_id=? AND region=?',(ctx.author.id,key)).fetchone()[0]
                earned=bool(c.execute('SELECT 1 FROM pv_rpg_badges WHERE user_id=? AND region=?',(ctx.author.id,key)).fetchone())
                unlocked=c.execute('SELECT 1 FROM pv_region_unlocks WHERE user_id=? AND region=?',(ctx.author.id,key)).fetchone()
                status='Badge earned ✅' if earned else ('Ready' if wins>=3 else f'{wins}/3 trainers defeated')
                lines.append(f'**{key.title()} — {leader}**\n{badge} · {gym_location}\n{status} · {"Unlocked" if unlocked else "Region locked"}')
        await ctx.send(embed=discord.Embed(title='🏟️ Regional Gyms',description='\n\n'.join(lines),color=discord.Color.gold()))

    @commands.group(name='gym',invoke_without_command=True)
    async def gym(self,ctx):
        await ctx.send('Use `!gyms` to see regional gym requirements. After defeating all three regional trainers, travel to the listed gym location and use `!gym challenge`.')

    @gym.command(name='challenge')
    async def gym_challenge(self,ctx):
        region,location,_=self._travel(ctx.author.id)
        leader,badge,gym_location,team=self.GYM_LEADERS[region]
        with db() as c:
            unlocked=bool(c.execute('SELECT 1 FROM pv_region_unlocks WHERE user_id=? AND region=?',(ctx.author.id,region)).fetchone())
            wins=c.execute('SELECT COUNT(*) FROM pv_rpg_trainer_wins WHERE user_id=? AND region=?',(ctx.author.id,region)).fetchone()[0]
            earned=bool(c.execute('SELECT 1 FROM pv_rpg_badges WHERE user_id=? AND region=?',(ctx.author.id,region)).fetchone())
        if not unlocked:return await ctx.send('🔒 This region is still locked. Progress through earlier regions first.')
        if earned:return await ctx.send(f'🏅 You already earned the **{badge}** in {region.title()}.')
        if wins<3:return await ctx.send(f'🔒 Defeat all three regional trainers first. Progress: **{wins}/3**. Use `!trainers` at each trainer location.')
        if location.lower()!=gym_location.lower():return await ctx.send(f'📍 Travel to **{gym_location}** in {region.title()} before challenging Gym Leader **{leader}**.')
        lead=await owned_lead(ctx.author.id)
        level=max(8,min(300,(lead[4] if lead else 5)+5))
        async def won(inter):
            with db() as c:
                c.execute('INSERT OR IGNORE INTO pv_rpg_badges(user_id,region,badge_name,earned_at) VALUES(?,?,?,?)',(ctx.author.id,region,badge,int(time.time())))
                order=list(self.REGIONS)
                if region in order and order.index(region)+1<len(order):
                    next_region=order[order.index(region)+1]
                    c.execute('INSERT OR IGNORE INTO pv_region_unlocks(user_id,region,unlocked_at) VALUES(?,?,?)',(ctx.author.id,next_region,int(time.time())))
            add_progress(ctx.author.id,coins=5000,xp=0)
            rpg_level,_=self._grant_trainer_xp(ctx.author.id,500)
            await self._guild_contribute(ctx.author.id,20)
            await inter.followup.send(f'🏆 **Gym victory!** You earned the **{badge}** and 5,000 VantaCoins! Trainer Level: {rpg_level}.',ephemeral=False)
        return await self._start_rpg_battle(ctx,team,level,f'Gym Leader {leader}',won)

    @commands.command(name='badges',description='View all regional gym badges you have earned.')
    async def badges(self,ctx):
        with db() as c:rows=c.execute('SELECT region,badge_name,earned_at FROM pv_rpg_badges WHERE user_id=? ORDER BY earned_at',(ctx.author.id,)).fetchall()
        if not rows:return await ctx.send('🏅 You have no gym badges yet. Defeat regional trainers and challenge your first gym!')
        await ctx.send(embed=discord.Embed(title='🏅 Gym Badge Case',description='\n'.join(f'**{region.title()}** — {badge} · <t:{stamp}:d>' for region,badge,stamp in rows),color=discord.Color.gold()))

    @commands.command(name='rival',description='Challenge your regional rival after earning the local gym badge.')
    async def rival(self,ctx):
        region,_,_=self._travel(ctx.author.id)
        with db() as c:
            badge=c.execute('SELECT 1 FROM pv_rpg_badges WHERE user_id=? AND region=?',(ctx.author.id,region)).fetchone()
            beaten=c.execute('SELECT 1 FROM pv_rpg_rival_wins WHERE user_id=? AND region=?',(ctx.author.id,region)).fetchone()
        if not badge:return await ctx.send('🔒 Earn this region’s gym badge before challenging your rival.')
        if beaten:return await ctx.send('✅ You have already defeated your rival in this region. Travel onward for the next chapter.')
        row=await owned_lead(ctx.author.id);level=max(10,min(300,(row[4] if row else 10)+7))
        async def won(inter):
            with db() as c:
                c.execute('INSERT OR IGNORE INTO pv_rpg_rival_wins(user_id,region,won_at) VALUES(?,?,?)',(ctx.author.id,region,int(time.time())))
                order=list(self.REGIONS)
                if region in order and order.index(region)+1<len(order):c.execute('INSERT OR IGNORE INTO pv_region_unlocks(user_id,region,unlocked_at) VALUES(?,?,?)',(ctx.author.id,order[order.index(region)+1],int(time.time())))
            add_progress(ctx.author.id,coins=200000,xp=0)
            lvl,_=self._grant_trainer_xp(ctx.author.id,250)
            await inter.followup.send(f'🌟 Rival defeated! +200,000 VantaCoins · +250 Trainer XP. Trainer Level {lvl}.',ephemeral=False)
        return await self._start_rpg_battle(ctx,self.RIVAL_TEAMS[region],level,f'{region.title()} Rival',won)

    def _species_id(self, species):
        try: return int(str(species.get('url','')).rstrip('/').split('/')[-1])
        except (ValueError, IndexError, AttributeError): return 0

    def _pool(self, region, legendary=False):
        lo, hi, _ = self.REGIONS[region]
        items = [x for x in POKEMON_LIST if lo <= self._species_id(x) <= hi]
        if legendary:
            items = [x for x in items if x.get('name','') in LEGENDARY_NAMES]
        else:
            items = [x for x in items if x.get('name','') not in LEGENDARY_NAMES]
        return items or POKEMON_LIST

    async def _award_pokemon(self, uid, species_name, shiny=False, level=10):
        data = await pokemon_data(species_name)
        level = max(1, min(300, int(level)))
        hp = max_hp(data, level)
        with db() as c:
            owned, capacity = pokemon_storage_status(c, uid)
            if not shiny and owned >= capacity:
                raise ValueError('POKEMON_STORAGE_FULL')
            cur = c.execute('INSERT INTO pokemon(user_id,dex_id,name,level,shiny,hp,max_hp) VALUES(?,?,?,?,?,?,?)',
                            (uid, data['id'], data['name'], level, int(shiny), hp, hp))
            iid = cur.lastrowid
            stored = c.execute('SELECT unclaimed FROM pokemon WHERE instance_id=? AND user_id=?',(iid,uid)).fetchone()
            if not stored:
                bid = None
            elif stored[0]:
                bid = f'U{iid}'
            else:
                bid = assign_box_id(c, uid, iid)
        return data, bid

    def _travel(self, uid):
        with db() as c:
            c.execute("INSERT OR IGNORE INTO pv_travel(user_id,region,location) VALUES(?,'kanto','Pallet Town')", (uid,))
            c.execute("INSERT OR IGNORE INTO pv_region_unlocks(user_id,region,unlocked_at) VALUES(?,'kanto',?)", (uid,int(time.time())))
            return c.execute('SELECT region,location,explored FROM pv_travel WHERE user_id=?',(uid,)).fetchone()

    @commands.command(name='regions')
    async def regions(self, ctx):
        current = self._travel(ctx.author.id)[0]
        with db() as c: unlocked={r[0] for r in c.execute('SELECT region FROM pv_region_unlocks WHERE user_id=?',(ctx.author.id,)).fetchall()}
        lines = []
        for key, (_,_,places) in self.REGIONS.items():
            mark = '🟢' if key == current else '🔓' if key in unlocked else '🔒'
            lines.append(f'{mark} **{key.title()}** — {len(places)} exploration locations')
        e=discord.Embed(title='🌍 PokéVanta World Atlas',description='\n'.join(lines),color=discord.Color.blurple())
        e.set_footer(text='Regions unlock in order. Use !region and !travel to explore.')
        await ctx.send(embed=e)

    @commands.command(name='region')
    async def region(self, ctx, *, name: str = ''):
        region, location, explored = self._travel(ctx.author.id)
        if name:
            key=name.lower().strip()
            if key not in self.REGIONS: return await ctx.send('❌ Unknown region. Use `!regions`.')
            with db() as c: is_unlocked=c.execute('SELECT 1 FROM pv_region_unlocks WHERE user_id=? AND region=?',(ctx.author.id,key)).fetchone()
            if not is_unlocked: return await ctx.send(f'🔒 **{key.title()}** is locked. Complete the regional exploration objective or questline to unlock it.')
            region=key; location=self.REGIONS[key][2][0]
            with db() as c: c.execute('UPDATE pv_travel SET region=?,location=? WHERE user_id=?',(region,location,ctx.author.id))
        lo,hi,places=self.REGIONS[region]
        e=discord.Embed(title=f'🗺️ {region.title()} Region',description=f'**Current location:** {location}\n**Pokémon species range:** #{lo}–#{hi}\n**Explorations:** {explored}\n\n**Known locations**\n'+'\n'.join(f'• {x}' for x in places),color=discord.Color.blurple())
        e.set_footer(text='Use !travel <location> to move and !explore to discover the area.')
        await ctx.send(embed=e)

    @commands.command(name='travel')
    async def travel(self, ctx, *, destination: str):
        region, current, explored = self._travel(ctx.author.id)
        places=self.REGIONS[region][2]
        match=next((x for x in places if x.lower()==destination.lower().strip()),None)
        if not match:
            with db() as c:
                hidden=c.execute('SELECT location FROM pv_hidden_locations WHERE user_id=? AND region=?',(ctx.author.id,region)).fetchall()
            match=next((r[0] for r in hidden if r[0].lower()==destination.lower().strip()),None)
        if not match:
            return await ctx.send(f'❌ That location is not available in {region.title()}. Use `!hidden` to see discovered places. Known locations: '+', '.join(places))
        with db() as c: c.execute('UPDATE pv_travel SET location=?,updated_at=? WHERE user_id=?',(match,int(time.time()),ctx.author.id))
        await ctx.send(f'🧭 You travelled to **{match}, {region.title()}**. Use `!explore` to search the area.')

    @commands.command(name='explore')
    async def explore(self, ctx):
        uid=ctx.author.id
        if GAMEPLAY_MAINTENANCE_ENABLED: return await ctx.send('🛠️ PokéVanta gameplay is under maintenance.')
        region, location, explored=self._travel(uid)
        now=int(time.time())
        explore_cooldown_remaining = 0
        newly_unlocked = []
        with db() as c:
            # Serialize the cooldown check/update. Without this lock, two nearly
            # simultaneous !explore messages could both receive rewards.
            c.execute('BEGIN IMMEDIATE')
            c.execute('INSERT OR IGNORE INTO pv_explore_cooldowns(user_id,last_explore) VALUES(?,0)',(uid,))
            last=c.execute('SELECT last_explore FROM pv_explore_cooldowns WHERE user_id=?',(uid,)).fetchone()[0]
            if now-last<25:
                explore_cooldown_remaining = 25-(now-last)
            else:
                c.execute('UPDATE pv_explore_cooldowns SET last_explore=? WHERE user_id=?',(now,uid))
                c.execute('UPDATE pv_travel SET explored=explored+1,updated_at=? WHERE user_id=?',(now,uid))
                c.execute('UPDATE pv_eggs SET progress=MIN(progress+1,required) WHERE user_id=? AND hatched=0',(uid,))
                c.execute('INSERT INTO pv_region_progress(user_id,region,explorations) VALUES(?,?,1) ON CONFLICT(user_id,region) DO UPDATE SET explorations=explorations+1',(uid,region))
                region_steps=c.execute('SELECT explorations FROM pv_region_progress WHERE user_id=? AND region=?',(uid,region)).fetchone()[0]
                hidden_locations=self.HIDDEN_LOCATIONS.get(region, [])
                newly_unlocked=[]
                for threshold, hidden_name in ((8, hidden_locations[0] if hidden_locations else None),(16, hidden_locations[1] if len(hidden_locations)>1 else None)):
                    if hidden_name and region_steps >= threshold:
                        cur_hidden=c.execute('INSERT OR IGNORE INTO pv_hidden_locations(user_id,region,location,unlocked_at) VALUES(?,?,?,?)',(uid,region,hidden_name,now))
                        if cur_hidden.rowcount:
                            newly_unlocked.append(hidden_name)
                quest_keys=[k for k,v in self.QUESTS.items() if v[1]==region]
                for quest_key in quest_keys:
                    c.execute('INSERT INTO pv_quest_progress(user_id,quest_key,progress) VALUES(?,?,1) ON CONFLICT(user_id,quest_key) DO UPDATE SET progress=progress+1',(uid,quest_key))
                if region_steps>=20:
                    region_order=list(self.REGIONS)
                    next_index=region_order.index(region)+1
                    if next_index<len(region_order):
                        c.execute('INSERT OR IGNORE INTO pv_region_unlocks(user_id,region,unlocked_at) VALUES(?,?,?)',(uid,region_order[next_index],now))
        if explore_cooldown_remaining:
            return await ctx.send(f'⏳ The area is quiet. Explore again in **{explore_cooldown_remaining}s**.')
        await self._guild_contribute(uid,1)
        await self._guild_mission_progress(uid,'explore')
        self._daily_progress(uid, 'trailblazer')
        if newly_unlocked:
            await ctx.send('🗝️ **A hidden location has been discovered!**\n' + '\n'.join(f'• **{place}** — use `!travel {place}` to visit it' for place in newly_unlocked))

        # Some explorations become interactive discoveries instead of resolving
        # immediately. Buttons are private to the initiating trainer and can pay
        # out only once.
        if random.random() < 0.12:
            stories = [
                {'title':'📜 The Lost Field Journal','description':f'A weathered journal lies beside the trail in **{location}**. Its owner may still be nearby. What do you do?', 'choices':[
                    {'label':'Return it to the researcher','title':'🤝 A Grateful Researcher','text':'A nearby researcher recognizes the journal and rewards your honesty.', 'coins':650,'xp':45,'item':'potion'},
                    {'label':'Study its field notes','title':'🔎 Useful Discoveries','text':'The notes reveal a safer path and a few forgotten supplies.', 'coins':450,'xp':65,'item':'potion'},
                    {'label':'Follow the marked trail','title':'🌿 A Quiet Discovery','text':'The journal map leads you to a peaceful clearing with a small reward.', 'coins':800,'xp':35,'item':None},
                ]},
                {'title':'🌉 The Old Wooden Bridge','description':f'You find a creaking bridge over a clear stream near **{location}**. A small pack is visible on the other side.', 'choices':[
                    {'label':'Cross slowly','title':'🧭 Safe Passage','text':'You cross carefully and recover the abandoned travel pack.', 'coins':700,'xp':40,'item':'super-potion'},
                    {'label':'Search the stream bank','title':'💧 Riverside Find','text':'You spot useful supplies tucked between smooth stones.', 'coins':500,'xp':55,'item':'potion'},
                    {'label':'Mark the bridge on your map','title':'🗺️ Helpful Cartography','text':'Your map gains a useful landmark. Future travellers will thank you.', 'coins':850,'xp':50,'item':None},
                ]},
                {'title':'🐾 Strange Footprints','description':f'Unusual tracks cross the path in **{location}**. They lead in three directions. Which trail do you follow?', 'choices':[
                    {'label':'Follow the tiny tracks','title':'🍃 A Gentle Encounter','text':'You discover a hidden supply pouch and leave the area undisturbed.', 'coins':400,'xp':70,'item':'potion'},
                    {'label':'Inspect the rocky trail','title':'⛰️ Rocky Cache','text':'A forgotten supply pouch is wedged beneath a boulder.', 'coins':900,'xp':30,'item':'potion'},
                    {'label':'Look for signs nearby','title':'🔍 Ranger’s Reward','text':'Your careful observation helps a ranger locate a lost supply crate.', 'coins':600,'xp':60,'item':'super-potion'},
                ]},
            ]
            story = random.choice(stories)
            view = AdventureStoryView(ctx, story)
            embed = discord.Embed(title=story['title'], description=story['description']+'\n\n**Choose how to continue:**', color=discord.Color.blurple())
            message = await ctx.send(embed=embed, view=view)
            view.message = message
            return

        if random.random() < 0.18:
            if random.random() < 0.55:
                riddles = [
                    ('Which Pokémon evolves from Eevee with a Water Stone?',
                     ['Jolteon', 'Vaporeon', 'Flareon', 'Espeon'], 1,
                     'Vaporeon evolves from Eevee when exposed to a Water Stone.'),
                    ('Which type is completely immune to Electric-type moves?',
                     ['Grass', 'Ground', 'Dragon', 'Water'], 1,
                     'Ground-type Pokémon are immune to Electric-type moves.'),
                    ('Which Pokémon is #001 in the National Pokédex?',
                     ['Pikachu', 'Charmander', 'Bulbasaur', 'Squirtle'], 2,
                     'Bulbasaur is #001 in the National Pokédex.'),
                    ('Which region is home to Pallet Town?',
                     ['Johto', 'Hoenn', 'Kanto', 'Sinnoh'], 2,
                     'Pallet Town is the starting town in the Kanto region.'),
                ]
                question, options, answer, explanation = random.choice(riddles)
                game = {'kind':'riddle', 'options':options, 'answer':answer, 'explanation':explanation}
                view = ExploreMiniGameView(self, ctx, game)
                embed = discord.Embed(
                    title='🧑‍🔬 A Researcher Needs Your Help!',
                    description=f'While exploring **{location}**, you meet a Pokémon researcher.\n\n**{question}**\nChoose your answer below. You have 60 seconds!',
                    color=discord.Color.blurple(),
                )
            else:
                game = {'kind':'treasure', 'treasure':random.randrange(3)}
                view = ExploreMiniGameView(self, ctx, game)
                embed = discord.Embed(
                    title='🗝️ Three Chests in the Clearing',
                    description=f'You discover three old chests hidden near **{location}**. One contains a forgotten supply stash.\n\nChoose a chest before the trail disappears!',
                    color=discord.Color.gold(),
                )
            message = await ctx.send(embed=embed, view=view)
            view.message = message
            return

        roll=random.random()
        if roll < .16:
            egg_type=random.choices(['common','regional','rare'],[70,25,5])[0]
            required={'common':3,'regional':5,'rare':8}[egg_type]
            with db() as c:
                cur=c.execute('INSERT INTO pv_eggs(user_id,egg_type,region,required,created_at,source) VALUES(?,?,?,?,?,?)',(uid,egg_type,region,required,now,'exploration'))
                egg_id=cur.lastrowid
            discovery = random.choice(['Something glimmers beneath the roots...', 'A warm egg is tucked safely inside an old nest!', 'You hear a faint tapping from a patch of moss...'])
            return await ctx.send(f'🥚 **{discovery}**\nYou discovered a **{egg_type.title()} Egg** in {location}!\nEgg ID: `{egg_id}` · Incubation: **0/{required} exploration steps**. Keep exploring to hatch it with `!egg hatch {egg_id}`.')
        if roll < .55:
            pool=self._pool(region)
            species=random.choice(pool)['name']
            level=random.randint(5,25)
            shiny=random.randint(1,1000)==1
            try:
                data,bid=await self._award_pokemon(uid,species,shiny,level)
            except ValueError as exc:
                if 'POKEMON_STORAGE_FULL' in str(exc):
                    owned, capacity = pokemon_storage_status_for_user(uid)
                    return await ctx.send(pokemon_storage_full_message(owned, capacity))
                raise
            loot=grant_game_reward(uid,xp=20,rolls=1)
            flavor = random.choice([
                'Rustling leaves reveal a surprise!',
                'A wild Pokémon steps out from the tall grass!',
                'You hear a cry nearby and spot a new Pokémon!',
                'Your careful exploration leads to a rare encounter!',
            ])
            if isinstance(bid,str) and bid.startswith('U'):
                reward_id=f'📥 Saved in `!unclaimed` · Unclaimed ID `{bid[1:]}`.'
            elif bid is None:
                reward_id='⚠️ Unclaimed Storage was full (10/10), so the Shiny Pokémon vanished.'
            else:
                reward_id=f'Pokémon ID: `{bid}`'
            return await ctx.send(f'🌿 **{flavor}**\n**Wild encounter in {location}!**\n{("✨ " if shiny else "")}**{display_name(data)}** Lv.{level} joined your collection!\n{reward_id} · +20 XP · 🎒 {loot}')
        if roll < .78:
            loot=grant_game_reward(uid,xp=10,rolls=2)
            return await ctx.send(f'💎 You discovered a hidden supply cache in **{location}**!\nYou found **{loot}** and gained **10 XP**.')
        item=random.choice(['potion','super-potion','rare-candy','fast-tm'])
        change_item(uid,item,1)
        flavor = random.choice([
            'A hidden supply pouch was caught in the branches!',
            'You discover a forgotten travel pack!',
            'A helpful item was left behind near the trail!',
            'You spot a supply crate tucked behind a rock!',
        ])
        await ctx.send(f'🎒 **{flavor}**\nYou searched **{location}** and found **1 × {item.replace("-"," ").title()}**!')

    @commands.command(name='hidden')
    async def hidden(self, ctx):
        region = self._travel(ctx.author.id)[0]
        with db() as c:
            rows = c.execute('SELECT location,unlocked_at FROM pv_hidden_locations WHERE user_id=? AND region=? ORDER BY unlocked_at,location', (ctx.author.id,region)).fetchall()
            steps = c.execute('SELECT explorations FROM pv_region_progress WHERE user_id=? AND region=?', (ctx.author.id,region)).fetchone()
        if not rows:
            return await ctx.send(f'🗝️ No hidden locations discovered in **{region.title()}** yet. Keep exploring! First secret areas begin unlocking after 8 exploration steps.')
        lines = [f'🌟 **{row[0]}** — discovered <t:{row[1]}:R> · `!travel {row[0]}`' for row in rows]
        await ctx.send(embed=discord.Embed(title=f'🗝️ Hidden Locations · {region.title()}', description='\n'.join(lines), color=discord.Color.gold()))

    @commands.group(name='explorem', invoke_without_command=True)
    async def exploremissions(self, ctx):
        day = self._ensure_daily_exploration(ctx.author.id)
        with db() as c:
            rows = c.execute('SELECT mission_key,progress,target,claimed,reward_coins,reward_xp,reward_item,reward_qty FROM pv_explore_daily WHERE user_id=? AND day_key=? ORDER BY mission_key', (ctx.author.id,day)).fetchall()
        lines=[]
        for key,progress,target,claimed,coins,xp,item,qty in rows:
            label=self.DAILY_EXPLORATION_MISSIONS[key][0]
            status='✅ Claimed' if claimed else '🎁 Ready to claim' if progress>=target else '⏳ In progress'
            lines.append(f'**{label}**\n`{key}` · **{progress}/{target}** · {status}\nReward: {xp} XP + {qty} × {item.replace("-"," ").title()}')
        embed=discord.Embed(title='📅 Daily Exploration Missions',description='\n\n'.join(lines),color=discord.Color.blurple())
        embed.set_footer(text='Resets daily at 00:00 India Standard Time • !explorem claim <mission_key>')
        await ctx.send(embed=embed)

    @exploremissions.command(name='claim')
    async def exploremission_claim(self, ctx, mission_key: str):
        key=mission_key.lower().strip()
        if key not in self.DAILY_EXPLORATION_MISSIONS:
            return await ctx.send('❌ Choose `trailblazer`, `type_scholar`, or `cave_solver`. View `!explorem` for details.')
        day=self._ensure_daily_exploration(ctx.author.id)
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            row=c.execute('SELECT progress,target,claimed,reward_coins,reward_xp,reward_item,reward_qty FROM pv_explore_daily WHERE user_id=? AND day_key=? AND mission_key=?',(ctx.author.id,day,key)).fetchone()
            if not row:
                return await ctx.send('❌ Daily mission could not be loaded. Try again.')
            progress,target,claimed,coins,xp,item,qty=row
            if claimed:
                return await ctx.send('✅ You already claimed this mission reward today.')
            if progress<target:
                return await ctx.send(f'⏳ Mission not complete yet: **{progress}/{target}**.')
            c.execute('UPDATE pv_explore_daily SET claimed=1 WHERE user_id=? AND day_key=? AND mission_key=? AND claimed=0',(ctx.author.id,day,key))
        add_progress(ctx.author.id,xp=xp)
        if item and qty>0: change_item(ctx.author.id,item,qty)
        await ctx.send(f'🎉 **Daily mission claimed!**\nYou received **{xp} XP** and **{qty} × {item.replace("-"," ").title() if item else "no bonus item"}**.')

    @commands.command(name='cave')
    async def cave(self, ctx):
        uid=ctx.author.id
        day=self._day_key()
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_cave_daily(user_id,day_key,completed) VALUES(?,?,0)',(uid,day))
            completed=c.execute('SELECT completed FROM pv_cave_daily WHERE user_id=? AND day_key=?',(uid,day)).fetchone()[0]
            if completed:
                return await ctx.send('🪨 You have already attempted today’s mystery cave. Return after the daily reset!')
            # Reserve today's attempt before displaying the puzzle, preventing duplicate concurrent entries.
            c.execute('UPDATE pv_cave_daily SET completed=2 WHERE user_id=? AND day_key=? AND completed=0',(uid,day))
        self._daily_progress(uid, 'cave_solver')
        puzzles=[
            {'question':'I have cities but no houses, forests but no trees, and rivers but no water. What am I?','options':['A map','A mirror','A clock','A book'],'answer':0,'explanation':'A map can show cities, forests and rivers without containing the real things.'},
            {'question':'What gets wetter the more it dries?','options':['A towel','A candle','A shadow','A stone'],'answer':0,'explanation':'A towel absorbs water while drying something else.'},
            {'question':'What has many keys but cannot open a single door?','options':['A piano','A treasure chest','A compass','A lantern'],'answer':0,'explanation':'A piano has keys used to play music.'},
        ]
        puzzle=random.choice(puzzles)
        correct_answer=puzzle['options'][puzzle['answer']]
        random.shuffle(puzzle['options'])
        puzzle['answer']=puzzle['options'].index(correct_answer)
        view=CavePuzzleView(self,ctx,puzzle,day)
        embed=discord.Embed(title='🕯️ Mystery Cave: Ancient Mechanism',description=f'An inscription glows on the cavern wall:\n\n**{puzzle["question"]}**\n\nChoose the answer to unlock the chamber. You have 75 seconds.',color=discord.Color.dark_purple())
        message=await ctx.send(embed=embed,view=view)
        view.message=message

    @commands.command(name='typemaster', aliases=['typequiz'])
    async def typemaster(self, ctx):
        immune_types=[attack for attack, defenders in TYPE_CHART.items() if any(multiplier==0 for multiplier in defenders.values())]
        attack=random.choice(immune_types)
        answer_type=random.choice([defender for defender,multiplier in TYPE_CHART[attack].items() if multiplier==0])
        wrong_pool=[t for t in TYPE_CHART if t!=answer_type and TYPE_CHART[attack].get(t,1)!=0]
        options=random.sample(wrong_pool,3)+[answer_type]
        random.shuffle(options)
        quiz={'attack':attack,'options':options,'answer':options.index(answer_type)}
        view=TypeMasterView(self,ctx,quiz)
        embed=discord.Embed(title='⚡ Type Master Challenge',description=f'**Which Pokémon type is completely immune to {attack.title()}-type moves?**\n\nChoose one answer. You have 60 seconds. A correct answer earns a daily reward.',color=discord.Color.blurple())
        message=await ctx.send(embed=embed,view=view)
        view.message=message

    async def _guild_mission_progress(self, uid, mission_key, amount=1):
        if mission_key not in self.GUILD_WEEKLY_MISSIONS:return
        with db() as c:
            member=c.execute('SELECT guild_id FROM pv_guild_members WHERE user_id=?',(uid,)).fetchone()
            if not member:return
            gid=member[0]
            week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
            _,target,_=self.GUILD_WEEKLY_MISSIONS[mission_key]
            c.execute('INSERT OR IGNORE INTO pv_guild_missions(guild_id,week_key,mission_key,progress,claimed) VALUES(?,?,?,0,0)',(gid,week,mission_key))
            c.execute('UPDATE pv_guild_missions SET progress=MIN(?,progress+?) WHERE guild_id=? AND week_key=? AND mission_key=?',(target,max(0,int(amount)),gid,week,mission_key))

    async def _guild_contribute(self, uid, points):
        week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
        with db() as c:
            row=c.execute('SELECT guild_id FROM pv_guild_members WHERE user_id=?',(uid,)).fetchone()
            if not row:return
            gid=row[0]
            c.execute('INSERT INTO pv_guild_contributions(user_id,guild_id,week_key,points) VALUES(?,?,?,?) ON CONFLICT(user_id,guild_id,week_key) DO UPDATE SET points=points+excluded.points',(uid,gid,week,points))
            c.execute('UPDATE pv_guilds SET xp=xp+? WHERE guild_id=?',(points,gid))
            c.execute('UPDATE pv_guilds SET level=1+CAST(xp/1000 AS INTEGER) WHERE guild_id=?',(gid,))

    @commands.group(name='egg', invoke_without_command=True)
    async def egg(self, ctx):
        await ctx.send('🥚 **PokéVanta Egg System**\n`!egg claim` · Claim your one-time starter egg\n`!eggs` · View eggs\n`!egg hatch <egg ID>` · Hatch a fully incubated egg\nEggs are discovered through exploration and dungeon rewards. Explore to incubate them; no breeding is involved.')

    @egg.command(name='claim')
    async def egg_claim(self,ctx):
        uid=ctx.author.id
        with db() as c:
            if c.execute('SELECT 1 FROM pv_egg_claims WHERE user_id=?',(uid,)).fetchone():return await ctx.send('❌ Your one-time starter egg has already been claimed. Find more eggs through `!explore` and dungeons.')
            c.execute('INSERT INTO pv_egg_claims(user_id,claimed_at) VALUES(?,?)',(uid,int(time.time())))
            cur=c.execute("INSERT INTO pv_eggs(user_id,egg_type,region,required,created_at,source) VALUES(?,'starter','kanto',2,?,'starter')",(uid,int(time.time())))
        await ctx.send(f'🎁 You received a **Starter Egg**! Egg ID: `{cur.lastrowid}`. It needs **2 exploration steps** to hatch.')

    @commands.command(name='eggs')
    async def eggs(self,ctx):
        with db() as c: rows=c.execute('SELECT egg_id,egg_type,region,progress,required,source FROM pv_eggs WHERE user_id=? AND hatched=0 ORDER BY egg_id',(ctx.author.id,)).fetchall()
        if not rows:return await ctx.send('🥚 You have no unhatched eggs. Discover one with `!explore`.')
        lines=[f'`{r[0]}` **{r[1].title()} Egg** · {r[2].title()} · Incubation **{r[3]}/{r[4]}** · {"Ready to hatch" if r[3]>=r[4] else "Incubating"}' for r in rows]
        await ctx.send(embed=discord.Embed(title='🥚 Egg Storage',description='\n'.join(lines),color=discord.Color.gold()))

    @egg.command(name='hatch')
    async def egg_hatch(self,ctx,egg_id:int):
        uid=ctx.author.id
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            row=c.execute('SELECT egg_type,region,progress,required,hatched FROM pv_eggs WHERE egg_id=? AND user_id=?',(egg_id,uid)).fetchone()
            if not row:return await ctx.send('❌ That egg ID is not yours.')
            if row[4]:return await ctx.send('❌ That egg has already hatched.')
            if row[2]<row[3]:return await ctx.send(f'⏳ This egg needs **{row[3]-row[2]}** more exploration steps. Current progress: {row[2]}/{row[3]}.')
            c.execute('UPDATE pv_eggs SET hatched=1 WHERE egg_id=? AND user_id=? AND hatched=0',(egg_id,uid))
        egg_type,region,_,_,_=row
        pool=self._pool(region,legendary=(egg_type=='legendary'))
        if egg_type=='starter': pool=[x for x in pool if x['name'] in {'bulbasaur','charmander','squirtle'}] or pool
        if egg_type=='rare': pool=[x for x in pool if x['name'] not in LEGENDARY_NAMES]
        species=random.choice(pool)['name']
        shiny=random.randint(1,250 if egg_type in {'rare','legendary'} else 1000)==1
        level=random.randint(10,30)
        try:data,bid=await self._award_pokemon(uid,species,shiny,level)
        except Exception as exc:
            with db() as c:c.execute('UPDATE pv_eggs SET hatched=0 WHERE egg_id=? AND user_id=?',(egg_id,uid))
            if 'POKEMON_STORAGE_FULL' in str(exc):
                owned, capacity = pokemon_storage_status_for_user(uid)
                return await ctx.send(pokemon_storage_full_message(owned, capacity) + '\nYour egg is safe and can be hatched after making room.')
            return await ctx.send('⚠️ Pokémon data could not be loaded. Your egg is safe; try again shortly.')
        if isinstance(bid,str) and bid.startswith('U'):
            reward_id=f'📥 Saved in `!unclaimed` · Unclaimed ID `{bid[1:]}`.'
        elif bid is None:
            reward_id='⚠️ Unclaimed Storage was full (10/10), so the Shiny Pokémon vanished.'
        else:
            reward_id=f'Pokémon ID: `{bid}`'
        await ctx.send(f'🎉 **Your {egg_type.title()} Egg hatched!**\n{("✨ " if shiny else "")}**{display_name(data)}** Lv.{level} joined your collection!\n{reward_id}')

    @commands.group(name='dungeon', invoke_without_command=True)
    async def dungeon(self,ctx):
        await ctx.send('🏰 **Mystery Dungeons**\n`!dungeon list` · Browse dungeons\n`!dungeon enter <name>` · Start a run (requires a selected team)\n`!dungeon explore` · Fight the current floor encounter\n`!dungeon status` · View progress\n`!dungeon leave` · End the run and keep earned rewards\nEvery floor is saved, so a restart will not erase your run.')

    @dungeon.command(name='list')
    async def dungeon_list(self,ctx):
        await ctx.send(embed=discord.Embed(title='🏰 Mystery Dungeon Atlas',description='🌲 **Verdant Labyrinth** — 5 floors · beginner\n🌋 **Ember Mountain** — 10 floors · intermediate\n🌌 **Abyssal Rift** — 15 floors · advanced\n🕰️ **Temporal Tower** — 20 floors · expert\nUse `!dungeon enter <name>`.',color=discord.Color.dark_purple()))

    @dungeon.command(name='enter')
    async def dungeon_enter(self,ctx,*,name:str):
        uid=ctx.author.id
        if ACTIVE_VIEWS.get(uid):return await ctx.send('⚠️ Finish your current battle or encounter before entering a dungeon.')
        with db() as c:
            pending=c.execute('SELECT 1 FROM encounters WHERE user_id=? UNION SELECT 1 FROM boss_encounters WHERE user_id=? UNION SELECT 1 FROM raid_encounters WHERE user_id=?',(uid,uid,uid)).fetchone()
        if pending:return await ctx.send('⚠️ Resolve your active hunt, Legendary encounter or raid before entering a dungeon.')
        key=name.lower().strip().replace(' ','_')
        aliases={'verdant':'verdant_labyrinth','verdant_labyrinth':'verdant_labyrinth','ember':'ember_mountain','ember_mountain':'ember_mountain','abyssal':'abyssal_rift','abyssal_rift':'abyssal_rift','temporal':'temporal_tower','temporal_tower':'temporal_tower'}
        key=aliases.get(key)
        if not key:return await ctx.send('❌ Choose Verdant Labyrinth, Ember Mountain, Abyssal Rift or Temporal Tower.')
        maxfloors={'verdant_labyrinth':5,'ember_mountain':10,'abyssal_rift':15,'temporal_tower':20}[key]
        with db() as c:
            if c.execute('SELECT 1 FROM pv_dungeon_runs WHERE user_id=?',(uid,)).fetchone():return await ctx.send('⚠️ You already have an active dungeon. Use `!dungeon status` or `!dungeon leave`.')
            team=c.execute('SELECT COUNT(*) FROM team t JOIN pokemon p ON p.instance_id=t.instance_id WHERE t.user_id=? AND p.hp>0',(uid,)).fetchone()[0]
            if team<1:return await ctx.send('❌ Select at least one healthy Pokémon with `!select` before entering.')
            c.execute('INSERT INTO pv_dungeon_runs(user_id,dungeon,floor,max_floor,started_at,state) VALUES(?,?,1,?,?,\'active\')',(uid,key,maxfloors,int(time.time())))
        await ctx.send(f'🚪 You entered **{key.replace("_"," ").title()}**. Your run is saved. Use `!dungeon explore` to begin floor 1.')

    @dungeon.command(name='status')
    async def dungeon_status(self,ctx):
        with db() as c:r=c.execute('SELECT dungeon,floor,max_floor,started_at FROM pv_dungeon_runs WHERE user_id=?',(ctx.author.id,)).fetchone()
        if not r:return await ctx.send('You are not currently in a dungeon. Use `!dungeon list`.')
        await ctx.send(f'🏰 **{r[0].replace("_"," ").title()}** · Floor **{r[1]}/{r[2]}**\nRun started <t:{r[3]}:R>. Progress is saved.')

    @dungeon.command(name='explore')
    async def dungeon_explore(self,ctx):
        uid=ctx.author.id
        with db() as c:
            r=c.execute("SELECT dungeon,floor,max_floor FROM pv_dungeon_runs WHERE user_id=? AND state='active'",(uid,)).fetchone()
            region_row=c.execute('SELECT region FROM pv_travel WHERE user_id=?',(uid,)).fetchone()
        if not r:return await ctx.send('❌ You are not in a dungeon. Use `!dungeon enter <name>`.')
        key,floor,maxfloors=r
        region=region_row[0] if region_row else 'kanto'
        lo,hi,_=self.REGIONS.get(region,self.REGIONS['kanto'])
        pool=[x for x in POKEMON_LIST if lo<=self._species_id(x)<=hi and x.get('name','') not in LEGENDARY_NAMES]
        if not pool:pool=POKEMON_LIST
        boss_floor=(floor%5==0 or floor==maxfloors)
        if boss_floor:
            boss_species=random.choice([x for x in pool if x.get('name','') not in LEGENDARY_NAMES] or pool)['name']
            enemy_names=[boss_species,random.choice(pool)['name']]
        else:
            enemy_names=[random.choice(pool)['name']]
            if floor%3==0:enemy_names.append(random.choice(pool)['name'])
        lead=await owned_lead(uid)
        level=max(3,min(300,(lead[4] if lead else 5)+floor//2+2))
        async def won(inter):
            with db() as c:
                current=c.execute("SELECT dungeon,floor,max_floor FROM pv_dungeon_runs WHERE user_id=? AND state='active'",(uid,)).fetchone()
                if not current or current[0]!=key or current[1]!=floor:return
                c.execute('UPDATE pv_eggs SET progress=MIN(progress+1,required) WHERE user_id=? AND hatched=0',(uid,))
                active_region=(c.execute('SELECT region FROM pv_travel WHERE user_id=?',(uid,)).fetchone() or ('kanto',))[0]
                for quest_key,quest_cfg in self.QUESTS.items():
                    if quest_cfg[1]==active_region:
                        c.execute('INSERT INTO pv_quest_progress(user_id,quest_key,progress) VALUES(?,?,1) ON CONFLICT(user_id,quest_key) DO UPDATE SET progress=progress+1',(uid,quest_key))
                if floor>=maxfloors:
                    c.execute('DELETE FROM pv_dungeon_runs WHERE user_id=?',(uid,))
                    c.execute("INSERT INTO pv_dungeon_history(user_id,dungeon,floor_reached,result,finished_at) VALUES(?,?,?,'cleared',?)",(uid,key,floor,int(time.time())))
                    cleared=True
                else:
                    c.execute('UPDATE pv_dungeon_runs SET floor=floor+1 WHERE user_id=?',(uid,))
                    cleared=False
            floor_loot=grant_game_reward(uid,xp=25*floor,rolls=1 if floor<5 else 2)
            extra=''
            if floor%5==0:
                stone=random.choice(list(self.MEGA_STONES.values()))
                with db() as c:c.execute('INSERT INTO pv_mega_stones(user_id,stone,quantity) VALUES(?,?,1) ON CONFLICT(user_id,stone) DO UPDATE SET quantity=quantity+1',(uid,stone))
                extra+=f'\n🌟 Milestone reward: **{stone.replace("-"," ").title()}**.'
            if random.random()<.22 and not cleared:
                egg_type=random.choice(['common','regional','rare']);req={'common':3,'regional':5,'rare':8}[egg_type]
                with db() as c:c.execute('INSERT INTO pv_eggs(user_id,egg_type,region,required,created_at,source) VALUES(?,?,?,?,?,?)',(uid,egg_type,region,req,int(time.time()),'dungeon'))
                extra+=f'\n🥚 You found a **{egg_type.title()} Egg**.'
            await self._guild_contribute(uid,3 if not cleared else 25)
            await self._guild_mission_progress(uid,'dungeon')
            if cleared:
                final_loot=grant_game_reward(uid,xp=500,guaranteed_items={'rare-candy':10,'elite-charged-tm':1,'raid-pass':3},rolls=2)
                await inter.followup.send(f'🏆 **Dungeon cleared!** You conquered all {maxfloors} floors of **{key.replace("_"," ").title()}**.\nFloor reward: {floor_loot}.\nFinal reward: {final_loot} + 500 XP.{extra}',ephemeral=False)
            else:
                await inter.followup.send(f'⚔️ **Floor {floor} cleared!** You defeated the dungeon encounter.\nReward: {floor_loot} + {25*floor} XP.\nNext: floor **{floor+1}/{maxfloors}**.{extra}\nUse `!dungeon explore` when ready.',ephemeral=False)
        floor_title=f'Boss Floor {floor}' if boss_floor else f'Floor {floor}'
        return await self._start_rpg_battle(ctx,enemy_names,level,f'{key.replace("_"," " ).title()} · {floor_title}',won,allow_cooldown=False)

    @dungeon.command(name='leave')
    async def dungeon_leave(self,ctx):
        active=ACTIVE_VIEWS.get(ctx.author.id)
        if getattr(active,'trainer_mode',False) and 'Floor' in getattr(active,'trainer_label',''):
            return await ctx.send('⚠️ Finish the current dungeon battle before leaving the run. You can leave afterward and keep earned rewards.')
        with db() as c:
            r=c.execute('SELECT dungeon,floor FROM pv_dungeon_runs WHERE user_id=?',(ctx.author.id,)).fetchone()
            if not r:return await ctx.send('You are not in a dungeon.')
            c.execute('DELETE FROM pv_dungeon_runs WHERE user_id=?',(ctx.author.id,))
            c.execute('INSERT INTO pv_dungeon_history(user_id,dungeon,floor_reached,result,finished_at) VALUES(?,?,?,\'left\',?)',(ctx.author.id,r[0],r[1],int(time.time())))
        await ctx.send(f'🚪 You left **{r[0].replace("_"," ").title()}** at floor {r[1]}. Your already-earned rewards are kept.')

    @commands.group(name='mega', invoke_without_command=True)
    async def mega(self,ctx):
        await ctx.send('🌟 **Mega Evolution**\n`!mega stones` · View Mega Stones\n`!mega activate <Pokémon box ID>` · Prepare one Mega Evolution for your next supported battle\nMega Evolution is temporary and does not change your stored Pokémon species.')

    @mega.command(name='stones')
    async def mega_stones(self,ctx):
        with db() as c: rows=c.execute('SELECT stone,quantity FROM pv_mega_stones WHERE user_id=? AND quantity>0 ORDER BY stone',(ctx.author.id,)).fetchall()
        await ctx.send(embed=discord.Embed(title='💎 Mega Stone Collection',description='\n'.join(f'• **{s.replace("-"," ").title()}** × {q}' for s,q in rows) or 'No Mega Stones yet. Defeat every fifth Mystery Dungeon floor to find a Mega Stone.',color=discord.Color.purple()))

    @mega.command(name='activate')
    async def mega_activate(self,ctx,pokemon_box_id:int):
        uid=ctx.author.id
        with db() as c:
            iid=resolve_box_id(c,uid,pokemon_box_id)
            row=c.execute('SELECT name FROM pokemon WHERE instance_id=? AND user_id=?',(iid,uid)).fetchone() if iid else None
            if not row:return await ctx.send('❌ That Pokémon ID is not yours.')
            stone=self.MEGA_STONES.get(row[0].lower())
            if not stone:return await ctx.send(f'❌ **{row[0].title()}** has no Mega Evolution in the current catalogue.')
            if c.execute('SELECT 1 FROM pv_mega_active WHERE user_id=?',(uid,)).fetchone():return await ctx.send('A Mega Evolution is already prepared for your next supported battle.')
            c.execute('BEGIN IMMEDIATE')
            owned=c.execute('SELECT quantity FROM pv_mega_stones WHERE user_id=? AND stone=?',(uid,stone)).fetchone()
            if not owned or owned[0]<1:return await ctx.send(f'🔒 You need **{stone.title()}**. Find compatible Mega Stones in Mystery Dungeons.')
            c.execute('UPDATE pv_mega_stones SET quantity=quantity-1 WHERE user_id=? AND stone=?',(uid,stone))
            c.execute('INSERT INTO pv_mega_active(user_id,instance_id,activated_at) VALUES(?,?,?) ON CONFLICT(user_id) DO UPDATE SET instance_id=excluded.instance_id,activated_at=excluded.activated_at',(uid,iid,int(time.time())))
        await ctx.send(f'🌟 **{row[0].title()}** is prepared for Mega Evolution! Its next supported NPC/legendary/raid battle will receive the Mega boost. The transformation expires after that battle.')

    def _resolve_quest_key(self, value):
        """Accept a player-facing quest number, internal key, or exact title."""
        raw=str(value or '').strip()
        if not raw:
            return None
        if raw.isdigit():
            index=int(raw)-1
            keys=list(self.QUESTS)
            return keys[index] if 0 <= index < len(keys) else None
        lowered=raw.casefold().replace('-', ' ').replace('_', ' ')
        for key,(title,region,goal,legendary,reward) in self.QUESTS.items():
            if lowered in {key.casefold(), key.casefold().replace('_',' '), title.casefold()}:
                return key
        return None

    def _quest_number(self, key):
        return list(self.QUESTS).index(key)+1

    @commands.group(name='quests', invoke_without_command=True)
    async def quests(self,ctx):
        lines=[]
        with db() as c:
            for number,(key,(title,region,goal,legendary,reward)) in enumerate(self.QUESTS.items(),1):
                row=c.execute('SELECT progress,claimed FROM pv_quest_progress WHERE user_id=? AND quest_key=?',(ctx.author.id,key)).fetchone()
                progress,claimed=row if row else (0,0)
                status='Reward claimed' if claimed else 'Ready to claim' if progress>=goal else 'In progress'
                lines.append(f'**#{number} · {title}**\nRegion: **{region.title()}** · Progress: **{min(progress,goal)}/{goal}** · {status}\nGuardian: **{legendary}**\nReward: {pv_reward_bundle_text(reward)}')
        description='\n\n'.join(lines) or 'No questlines are available right now.'
        description+='\n\n**How to play**\n`!quest <number>` — view a quest\n`!quest claim <number>` — claim its reward\n`!quest summon <number>` — summon its Legendary guardian\n\nYou progress by travelling to the listed region and using `!explore`.'
        await ctx.send(embed=discord.Embed(title='📜 Legendary Questlines',description=description,color=discord.Color.gold()))

    @commands.command(name='quest')
    async def quest(self,ctx,action_or_key:str='list',*,argument:str=''):
        action=action_or_key.lower().strip()
        if action in {'list','all'}:
            return await self.quests(ctx)
        if action in {'summon','claim'}:
            key=self._resolve_quest_key(argument)
            if key is None:
                return await ctx.send('❌ I could not identify that quest. Use `!quests` and enter its **number**. Example: `!quest claim 1`.')
        else:
            key=self._resolve_quest_key(action_or_key)
            if key is None:
                return await ctx.send('❌ I could not identify that quest. Use `!quests` and enter its **number**. Example: `!quest 1`.')
        title,region,goal,legendary,reward=self.QUESTS[key]
        number=self._quest_number(key)
        if action=='summon':
            with db() as c:
                progress=c.execute('SELECT progress,claimed FROM pv_quest_progress WHERE user_id=? AND quest_key=?',(ctx.author.id,key)).fetchone()
                if not progress or not progress[1]:return await ctx.send(f'🔒 Complete and claim **#{number} · {title}** before summoning its Legendary guardian. Use `!quest claim {number}` after completing it.')
                if c.execute('SELECT 1 FROM boss_encounters WHERE user_id=?',(ctx.author.id,)).fetchone():return await ctx.send('You already have a Legendary encounter. Finish it before summoning another.')
                if c.execute('SELECT 1 FROM raid_encounters WHERE user_id=? UNION SELECT 1 FROM encounters WHERE user_id=?',(ctx.author.id,ctx.author.id)).fetchone():return await ctx.send('Finish your current hunt or raid before summoning a quest guardian.')
            try: data=await pokemon_data(legendary.lower())
            except Exception:return await ctx.send('⚠️ The Legendary data service is unavailable. No encounter was created; try again shortly.')
            with db() as c:
                c.execute('INSERT INTO boss_encounters(user_id,dex_id,name,level,shiny) VALUES(?,?,?,?,0)',(ctx.author.id,data['id'],data['name'],0))
                c.execute('DELETE FROM boss_party WHERE user_id=?',(ctx.author.id,))
            return await ctx.send(f'🌌 **{legendary} has answered Quest #{number}: {title}!**\nBuild a three-Pokémon guardian squad with `!add <Pokémon ID>`, then challenge it with `!legendarybattle`.')
        if action=='claim':
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                row=c.execute('SELECT progress,claimed FROM pv_quest_progress WHERE user_id=? AND quest_key=?',(ctx.author.id,key)).fetchone()
                if not row or row[0]<goal:return await ctx.send(f'🔒 **Quest #{number} · {title}** needs {goal} exploration steps in **{region.title()}**. Current progress: **{min(row[0],goal) if row else 0}/{goal}**.')
                if row[1]:return await ctx.send('You already claimed this quest reward.')
                c.execute('UPDATE pv_quest_progress SET claimed=1 WHERE user_id=? AND quest_key=?',(ctx.author.id,key))
                region_order=list(self.REGIONS)
                if region in region_order and region_order.index(region)+1<len(region_order):
                    next_region=region_order[region_order.index(region)+1]
                    c.execute('INSERT OR IGNORE INTO pv_region_unlocks(user_id,region,unlocked_at) VALUES(?,?,?)',(ctx.author.id,next_region,int(time.time())))
            pv_grant_reward_bundle(ctx.author.id,reward)
            await self._guild_contribute(ctx.author.id,20)
            return await ctx.send(f'🏆 **Quest #{number} · {title} completed!**\n**Your reward:** {pv_reward_bundle_text(reward)}\n**Next step:** summon **{legendary}** with `!quest summon {number}`.')
        with db() as c:row=c.execute('SELECT progress,claimed FROM pv_quest_progress WHERE user_id=? AND quest_key=?',(ctx.author.id,key)).fetchone()
        amount=row[0] if row else 0
        claimed=bool(row[1]) if row else False
        status='Reward claimed' if claimed else 'Ready to claim' if amount>=goal else 'In progress'
        await ctx.send(embed=discord.Embed(title=f'📜 Quest #{number} · {title}',description=f'**Region:** {region.title()}\n**Legendary guardian:** {legendary}\n**Objective:** Explore {goal} times in {region.title()}.\n**Progress:** {min(amount,goal)}/{goal}\n**Status:** {status}\n**Reward:** {pv_reward_bundle_text(reward)}\n\n**What to do:** Travel to **{region.title()}** and use `!explore` until the objective is complete. Then use `!quest claim {number}` to collect your reward, followed by `!quest summon {number}` to call the guardian.',color=discord.Color.gold()))

    @commands.group(name='guild', invoke_without_command=True)
    async def guild(self,ctx):
        await ctx.send('🏰 **Trainer Guilds**\n`!guild create <name>` · Found a guild for **5,000,000 VantaCoins**\n`!guild join <name>` · Join a public guild for free\n`!guild leave` · Leave your guild\n`!guild transfer @member` · Transfer leadership\n`!guild info` · Guild profile\n`!guild contribute <amount>` · Donate VantaCoins for guild XP\n`!guild missions` · Weekly shared goals\n`!guild boss challenge` · Help your guild defeat its weekly boss\n`!guild leaderboard` · Top guilds\nExploration, dungeon clears and quest claims also contribute guild XP automatically.')

    @guild.command(name='create',description='Found a guild for 5,000,000 VantaCoins.')
    async def guild_create(self,ctx,*,name:str):
        name=name.strip()
        if len(name)<3 or len(name)>32:return await ctx.send('Guild names must be 3–32 characters.')
        fee=self.GUILD_FOUNDING_FEE
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            if c.execute('SELECT 1 FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone():
                c.rollback();return await ctx.send('You already belong to a guild. Leave it first.')
            wallet=c.execute('SELECT coins FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
            if not wallet or int(wallet[0])<fee:
                balance=int(wallet[0]) if wallet else 0
                c.rollback();return await ctx.send(f'❌ Creating a guild costs **5,000,000 VantaCoins**. Your balance: **{balance:,}**. You need **{max(0,fee-balance):,}** more.')
            if c.execute('SELECT 1 FROM pv_guilds WHERE name=? COLLATE NOCASE',(name,)).fetchone():
                c.rollback();return await ctx.send('That guild name is already taken. No coins were deducted.')
            try:
                cur=c.execute('INSERT INTO pv_guilds(name,owner_id,created_at) VALUES(?,?,?)',(name,ctx.author.id,int(time.time())))
                c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(fee,ctx.author.id))
                c.execute('INSERT INTO pv_guild_members(user_id,guild_id,role,joined_at) VALUES(?,?,\'leader\',?)',(ctx.author.id,cur.lastrowid,int(time.time())))
            except sqlite3.IntegrityError:
                c.rollback();return await ctx.send('Guild creation failed because that name is unavailable. No coins were deducted.')
        await ctx.send(f'🏰 **{name}** has been founded! You are its Guild Leader.\n💰 Founding fee paid: **5,000,000 VantaCoins**.')

    @guild.command(name='join',description='Join an existing public guild for free.')
    async def guild_join(self,ctx,*,name:str):
        with db() as c:
            if c.execute('SELECT 1 FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone():return await ctx.send('You already belong to a guild.')
            row=c.execute('SELECT guild_id,name FROM pv_guilds WHERE name=? COLLATE NOCASE',(name.strip(),)).fetchone()
            if not row:return await ctx.send('No guild with that name was found.')
            c.execute('INSERT INTO pv_guild_members(user_id,guild_id,joined_at) VALUES(?,?,?)',(ctx.author.id,row[0],int(time.time())))
        await ctx.send(f'✅ You joined **{row[1]}**!')

    @guild.command(name='leave')
    async def guild_leave(self,ctx):
        with db() as c:
            row=c.execute('SELECT guild_id,role FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
            if not row:return await ctx.send('You are not in a guild.')
            members=c.execute('SELECT COUNT(*) FROM pv_guild_members WHERE guild_id=?',(row[0],)).fetchone()[0]
            if row[1]=='leader' and members>1:return await ctx.send('Transfer leadership before leaving; a guild must always have a leader.')
            c.execute('DELETE FROM pv_guild_members WHERE user_id=?',(ctx.author.id,))
            if row[1]=='leader':c.execute('DELETE FROM pv_guilds WHERE guild_id=?',(row[0],))
        await ctx.send('You left your guild.')

    @guild.command(name='transfer')
    async def guild_transfer(self,ctx,member:discord.Member):
        if member.bot or member.id==ctx.author.id:return await ctx.send('Choose another human member of your guild.')
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            current=c.execute('SELECT guild_id,role FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
            target=c.execute('SELECT guild_id FROM pv_guild_members WHERE user_id=?',(member.id,)).fetchone()
            if not current or current[1]!='leader':c.rollback();return await ctx.send('Only the guild leader can transfer leadership.')
            if not target or target[0]!=current[0]:c.rollback();return await ctx.send('That member is not in your guild.')
            c.execute("UPDATE pv_guild_members SET role='member' WHERE user_id=?",(ctx.author.id,))
            c.execute("UPDATE pv_guild_members SET role='leader' WHERE user_id=?",(member.id,))
            c.execute('UPDATE pv_guilds SET owner_id=? WHERE guild_id=?',(member.id,current[0]))
        await ctx.send(f'👑 Leadership of your guild has been transferred to {member.mention}.')

    @guild.command(name='info')
    async def guild_info(self,ctx):
        with db() as c:
            r=c.execute('SELECT g.guild_id,g.name,g.owner_id,g.level,g.xp,COUNT(m.user_id) FROM pv_guild_members m JOIN pv_guilds g ON g.guild_id=m.guild_id WHERE m.user_id=? GROUP BY g.guild_id',(ctx.author.id,)).fetchone()
            if not r:return await ctx.send('You are not in a guild.')
            members=c.execute('SELECT user_id,role FROM pv_guild_members WHERE guild_id=? ORDER BY CASE role WHEN \'leader\' THEN 0 ELSE 1 END,joined_at LIMIT 15',(r[0],)).fetchall()
        e=discord.Embed(title=f'🏰 {r[1]}',description=f'**Level:** {r[3]} · **XP:** {r[4]} / {r[3]*1000}\n**Members:** {r[5]}\n**Leader:** <@{r[2]}>\n\n'+'\n'.join(f'• <@{u}> — {role.title()}' for u,role in members),color=discord.Color.blurple())
        await ctx.send(embed=e)

    @guild.command(name='contribute')
    async def guild_contribute(self,ctx,amount:int):
        if amount<100 or amount>100000:return await ctx.send('Contribution must be between 100 and 100,000 VantaCoins.')
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            row=c.execute('SELECT guild_id FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
            if not row:return await ctx.send('Join a guild first.')
            wallet=c.execute('SELECT coins FROM players WHERE user_id=?',(ctx.author.id,)).fetchone()
            if not wallet or wallet[0]<amount:return await ctx.send('You do not have enough VantaCoins.')
            c.execute('UPDATE players SET coins=coins-? WHERE user_id=?',(amount,ctx.author.id))
            points=max(1,amount//100)
            c.execute('UPDATE pv_guilds SET xp=xp+?,level=1+CAST((xp+?)/1000 AS INTEGER) WHERE guild_id=?',(points,points,row[0]))
            week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
            c.execute('INSERT INTO pv_guild_contributions(user_id,guild_id,week_key,points) VALUES(?,?,?,?) ON CONFLICT(user_id,guild_id,week_key) DO UPDATE SET points=points+excluded.points',(ctx.author.id,row[0],week,points))
        await ctx.send(f'🤝 You contributed **{amount:,} VantaCoins** and added **{points} guild XP**!')

    @guild.command(name='missions')
    async def guild_missions(self,ctx):
        with db() as c:member=c.execute('SELECT guild_id,role FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
        if not member:return await ctx.send('Join a guild first with `!guild join <name>`.')
        gid,role=member
        week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
        lines=[]
        with db() as c:
            for key,(label,target,reward) in self.GUILD_WEEKLY_MISSIONS.items():
                c.execute('INSERT OR IGNORE INTO pv_guild_missions(guild_id,week_key,mission_key,progress,claimed) VALUES(?,?,?,0,0)',(gid,week,key))
                progress,claimed=c.execute('SELECT progress,claimed FROM pv_guild_missions WHERE guild_id=? AND week_key=? AND mission_key=?',(gid,week,key)).fetchone()
                lines.append(f'**{label}** · `{key}`\nProgress: **{progress}/{target}** · Reward: **{reward:,} Guild XP** · {"Claimed ✅" if claimed else "Ready to claim" if progress>=target else "In progress"}')
        e=discord.Embed(title='🏰 Weekly Guild Missions',description='\n\n'.join(lines),color=discord.Color.blurple())
        e.set_footer(text='Resets every Monday at 00:00 IST. Guild Leader claims completed missions with !guild mission claim <key>.')
        await ctx.send(embed=e)

    @guild.group(name='mission',invoke_without_command=True)
    async def guild_mission(self,ctx):
        await ctx.send('Use `!guild missions` to view progress, then `!guild mission claim <explore|trainer|dungeon>` when a mission is complete. Only the Guild Leader can claim guild-wide rewards.')

    @guild_mission.command(name='claim')
    async def guild_mission_claim(self,ctx,mission_key:str):
        key=mission_key.lower().strip()
        if key not in self.GUILD_WEEKLY_MISSIONS:return await ctx.send('Choose `explore`, `trainer` or `dungeon`. Use `!guild missions` to view objectives.')
        week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
        label,target,reward=self.GUILD_WEEKLY_MISSIONS[key]
        with db() as c:
            c.execute('BEGIN IMMEDIATE')
            member=c.execute('SELECT guild_id,role FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
            if not member:c.rollback();return await ctx.send('Join a guild first.')
            gid,role=member
            if role!='leader':c.rollback();return await ctx.send('Only the Guild Leader can claim a guild-wide mission reward.')
            c.execute('INSERT OR IGNORE INTO pv_guild_missions(guild_id,week_key,mission_key,progress,claimed) VALUES(?,?,?,0,0)',(gid,week,key))
            progress,claimed=c.execute('SELECT progress,claimed FROM pv_guild_missions WHERE guild_id=? AND week_key=? AND mission_key=?',(gid,week,key)).fetchone()
            if claimed:c.rollback();return await ctx.send('That guild mission reward has already been claimed this week.')
            if progress<target:c.rollback();return await ctx.send(f'⏳ **{label}** is at **{progress}/{target}**. Keep working together!')
            c.execute('UPDATE pv_guild_missions SET claimed=1 WHERE guild_id=? AND week_key=? AND mission_key=?',(gid,week,key))
            c.execute('UPDATE pv_guilds SET xp=xp+?,level=1+CAST((xp+?)/1000 AS INTEGER) WHERE guild_id=?',(reward,reward,gid))
        await ctx.send(f'🏆 Your guild completed **{label}**! The guild received **{reward:,} Guild XP**.')

    @guild.group(name='boss',invoke_without_command=True)
    async def guild_boss(self,ctx):
        with db() as c:member=c.execute('SELECT guild_id FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
        if not member:return await ctx.send('Join a guild first. A guild must work together to challenge its weekly boss.')
        gid=member[0]
        week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_guild_boss_weekly(guild_id,week_key,progress,claimed) VALUES(?,?,0,0)',(gid,week))
            progress,claimed=c.execute('SELECT progress,claimed FROM pv_guild_boss_weekly WHERE guild_id=? AND week_key=?',(gid,week)).fetchone()
            winners=c.execute('SELECT user_id FROM pv_guild_boss_attempts WHERE guild_id=? AND week_key=? ORDER BY won_at',(gid,week)).fetchall()
            guild_name=c.execute('SELECT name FROM pv_guilds WHERE guild_id=?',(gid,)).fetchone()[0]
        winner_text=', '.join(f'<@{r[0]}>' for r in winners) or 'No victories yet'
        await ctx.send(embed=discord.Embed(title=f'🐉 {guild_name} · Weekly Guild Boss',description=f'**Guild victories:** {progress}/5\n**Reward:** 3,000 Guild XP when five different members win.\n**Contributors:** {winner_text}\n\nEach member can contribute one victory per week. Use `!guild boss challenge` to fight the boss. A loss does not consume your weekly victory.',color=discord.Color.dark_purple()))

    @guild_boss.command(name='challenge')
    async def guild_boss_challenge(self,ctx):
        with db() as c:member=c.execute('SELECT guild_id FROM pv_guild_members WHERE user_id=?',(ctx.author.id,)).fetchone()
        if not member:return await ctx.send('Join a guild before challenging its weekly boss.')
        gid=member[0]
        week=datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%G-W%V')
        with db() as c:
            c.execute('INSERT OR IGNORE INTO pv_guild_boss_weekly(guild_id,week_key,progress,claimed) VALUES(?,?,0,0)',(gid,week))
            if c.execute('SELECT 1 FROM pv_guild_boss_attempts WHERE guild_id=? AND week_key=? AND user_id=?',(gid,week,ctx.author.id)).fetchone():return await ctx.send('✅ You have already contributed a victory to your guild boss this week. Check `!guild boss` for the guild progress.')
            progress=c.execute('SELECT progress FROM pv_guild_boss_weekly WHERE guild_id=? AND week_key=?',(gid,week)).fetchone()[0]
        if progress>=5:return await ctx.send('🏆 Your guild has already defeated this week’s boss! Come back after the weekly reset.')
        lead=await owned_lead(ctx.author.id)
        level=max(15,min(300,(lead[4] if lead else 10)+10))
        async def won(inter):
            with db() as c:
                c.execute('BEGIN IMMEDIATE')
                c.execute('INSERT OR IGNORE INTO pv_guild_boss_attempts(guild_id,week_key,user_id,won_at) VALUES(?,?,?,?)',(gid,week,ctx.author.id,int(time.time())))
                if c.execute('SELECT changes()').fetchone()[0]:
                    c.execute('UPDATE pv_guild_boss_weekly SET progress=MIN(5,progress+1) WHERE guild_id=? AND week_key=?',(gid,week))
                progress_now,claimed=c.execute('SELECT progress,claimed FROM pv_guild_boss_weekly WHERE guild_id=? AND week_key=?',(gid,week)).fetchone()
                guild_reward=False
                if progress_now>=5 and not claimed:
                    c.execute('UPDATE pv_guild_boss_weekly SET claimed=1 WHERE guild_id=? AND week_key=?',(gid,week))
                    c.execute('UPDATE pv_guilds SET xp=xp+3000,level=1+CAST((xp+3000)/1000 AS INTEGER) WHERE guild_id=?',(gid,))
                    guild_reward=True
            add_progress(ctx.author.id,coins=2000,xp=0)
            trainer_level,_=self._grant_trainer_xp(ctx.author.id,200)
            if guild_reward:
                note='\n🏆 Your guild has defeated the weekly boss! **+3,000 Guild XP** awarded.'
            else:
                note=f'\nGuild boss progress: **{progress_now}/5** unique member victories.'
            await inter.followup.send(f'🐉 **Guild boss victory!** You earned **2,000 VantaCoins** and **200 Trainer XP** (Trainer Lv.{trainer_level}).{note}',ephemeral=False)
        return await self._start_rpg_battle(ctx,['dragonite','tyranitar','metagross'],level,'Guild Boss · Ancient Trio',won)

    @guild.command(name='leaderboard')
    async def guild_leaderboard(self,ctx):
        with db() as c:rows=c.execute('SELECT g.name,g.level,g.xp,COUNT(m.user_id) FROM pv_guilds g LEFT JOIN pv_guild_members m ON m.guild_id=g.guild_id GROUP BY g.guild_id ORDER BY g.level DESC,g.xp DESC LIMIT 10').fetchall()
        await ctx.send(embed=discord.Embed(title='🏆 Trainer Guild Rankings',description='\n'.join(f'**{i}. {n}** · Lv.{l} · {xp:,} XP · {members} members' for i,(n,l,xp,members) in enumerate(rows,1)) or 'No guilds yet.',color=discord.Color.gold()))


class FootballSageTournament(commands.Cog):
    """Developer-managed role/group tournament fixtures."""
    def __init__(self, bot):
        self.bot = bot
        with db() as c:
            c.executescript("""
            CREATE TABLE IF NOT EXISTS fs_tournament(
                id INTEGER PRIMARY KEY CHECK(id=1), title TEXT NOT NULL,
                team_count INTEGER NOT NULL, group_count INTEGER NOT NULL,
                created_by INTEGER NOT NULL, created_at INTEGER NOT NULL,
                drawn INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS fs_teams(
                role_id INTEGER PRIMARY KEY, guild_id INTEGER NOT NULL,
                role_name TEXT NOT NULL, stadium_channel_id INTEGER NOT NULL,
                group_name TEXT
            );
            CREATE TABLE IF NOT EXISTS fs_fixtures(
                id INTEGER PRIMARY KEY AUTOINCREMENT, round_no INTEGER NOT NULL,
                group_name TEXT NOT NULL, home_role_id INTEGER NOT NULL,
                away_role_id INTEGER NOT NULL, title TEXT NOT NULL,
                match_date TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'open',
                winner_role_id INTEGER, posted_message_id INTEGER,
                UNIQUE(round_no, group_name, home_role_id, away_role_id)
            );
            CREATE TABLE IF NOT EXISTS fs_game_channels(
                guild_id INTEGER NOT NULL, channel_id INTEGER NOT NULL,
                disabled_by INTEGER NOT NULL, disabled_at INTEGER NOT NULL,
                PRIMARY KEY(guild_id,channel_id)
            );
            """)
            c.execute("DROP TABLE IF EXISTS fs_bets")

    def is_dev(self, ctx):
        return bool(ctx.author and ctx.author.id in OWNER_IDS)

    async def dev_only(self, ctx):
        if not self.is_dev(ctx):
            await ctx.send('🔒 This tournament management command is restricted to configured bot developers.')
            return False
        return True

    @commands.group(name='tm', aliases=['tournament'], invoke_without_command=True)
    async def tournament(self, ctx):
        if not await self.dev_only(ctx): return
        await ctx.send('🏆 **Football Sage Tournament (developer commands)**\n`!tm create <title>` · `!tm team @Role #stadium` · `!draw` · `!fixtures <round> <fixture title>` · `!fixpost <round>` · `!fixschedule` · `!fixresult <fixture ID> @Winner` · `!tm table` · `!tm end`.')

    @tournament.command(name='create')
    async def tournament_create(self, ctx, *, title: str):
        if not await self.dev_only(ctx): return
        if not ctx.guild: return await ctx.send('Use this command in your tournament server.')
        await ctx.send('How many teams will participate? Reply with a whole number within 60 seconds.')
        def check(m): return m.author.id == ctx.author.id and m.channel.id == ctx.channel.id
        try:
            msg = await self.bot.wait_for('message', timeout=60, check=check)
            team_count = int(msg.content.strip())
            if not 2 <= team_count <= 64: raise ValueError
        except (asyncio.TimeoutError, ValueError):
            return await ctx.send('❌ Setup cancelled. Enter a number from 2 to 64 next time.')
        group_count = 1
        if team_count >= 4:
            await ctx.send(f'You have **{team_count} teams**. How many groups should they be divided into? Enter 1 for no groups, or a number that divides {team_count} evenly (for equal-sized groups).')
            try:
                msg = await self.bot.wait_for('message', timeout=60, check=check)
                group_count = int(msg.content.strip())
                if not 1 <= group_count <= min(16, team_count) or team_count % group_count:
                    raise ValueError
            except (asyncio.TimeoutError, ValueError):
                return await ctx.send('❌ Setup cancelled. Group count must divide the team count evenly.')
        with db() as c:
            c.execute('DELETE FROM fs_fixtures')
            c.execute('DELETE FROM fs_teams')
            c.execute('INSERT OR REPLACE INTO fs_tournament(id,title,team_count,group_count,created_by,created_at,drawn) VALUES(1,?,?,?,?,?,0)',
                      (title[:100], team_count, group_count, ctx.author.id, int(time.time())))
        await ctx.send(f'✅ Tournament **{discord.utils.escape_markdown(title[:100])}** created.\nTeams required: **{team_count}** · Groups: **{group_count}**\nRegister each team with `!tournament team @TeamRole #home-stadium-channel`. The role represents the team and its members.')

    @tournament.command(name='team')
    async def tournament_team(self, ctx, role: discord.Role, channel: discord.TextChannel):
        if not await self.dev_only(ctx): return
        if not ctx.guild or role.is_default or role.managed:
            return await ctx.send('❌ Select a normal, assignable team role in this server.')
        with db() as c:
            tour = c.execute('SELECT team_count,drawn FROM fs_tournament WHERE id=1').fetchone()
            if not tour: return await ctx.send('Create a tournament first with `!tournament create <title>`.')
            if tour[1]: return await ctx.send('❌ The draw has already happened. Create a new tournament to change registered teams.')
            c.execute('INSERT OR REPLACE INTO fs_teams(role_id,guild_id,role_name,stadium_channel_id,group_name) VALUES(?,?,?,?,NULL)',
                      (role.id, ctx.guild.id, role.name[:100], channel.id))
            count = c.execute('SELECT COUNT(*) FROM fs_teams').fetchone()[0]
            needed = tour[0]
        await ctx.send(f'✅ Registered **{role.name}** with home stadium {channel.mention}. Teams registered: **{count}/{needed}**.')

    @tournament.command(name='draw', aliases=['groups'])
    async def tournament_draw(self, ctx):
        if not await self.dev_only(ctx): return
        with db() as c:
            tour = c.execute('SELECT team_count,group_count,drawn FROM fs_tournament WHERE id=1').fetchone()
            if not tour: return await ctx.send('Create a tournament first.')
            expected, groups, drawn = tour
            teams = c.execute('SELECT role_id,role_name FROM fs_teams ORDER BY role_name COLLATE NOCASE').fetchall()
            if drawn: return await ctx.send('❌ Groups have already been drawn for this tournament.')
            if len(teams) != expected:
                return await ctx.send(f'❌ You registered **{len(teams)}/{expected}** teams. Register exactly {expected} before drawing.')
            random.shuffle(teams)
            per_group = expected // groups
            assignments = []
            for i, (role_id, role_name) in enumerate(teams):
                group = f'Group {chr(65 + i // per_group)}' if groups > 1 else 'League'
                c.execute('UPDATE fs_teams SET group_name=? WHERE role_id=?', (group, role_id))
                assignments.append((group, role_name))
            c.execute('UPDATE fs_tournament SET drawn=1 WHERE id=1')
        lines=[]
        for group in sorted({x[0] for x in assignments}):
            names=[name for g,name in assignments if g==group]
            lines.append(f'**{group}**\n' + '\n'.join(f'• {discord.utils.escape_markdown(n)}' for n in names))
        await ctx.send('🎲 **OFFICIAL GROUP DRAW**\n' + '\n\n'.join(lines) + '\n\nEvery group has the same number of teams. Use `!tournament fixtures <round> <title>` to publish a round.')

    @tournament.command(name='fixtures', aliases=['makefixtures'])
    async def tournament_fixtures(self, ctx, round_no: int, *, fixture_title: str):
        if not await self.dev_only(ctx): return
        if round_no < 1 or round_no > 64: return await ctx.send('Round must be between 1 and 64.')
        with db() as c:
            tour = c.execute('SELECT title,drawn FROM fs_tournament WHERE id=1').fetchone()
            if not tour or not tour[1]: return await ctx.send('Create the tournament, register all teams, and run `!tournament draw` first.')
            teams = c.execute('SELECT role_id,role_name,stadium_channel_id,group_name FROM fs_teams ORDER BY group_name,role_name').fetchall()
            existing = c.execute('SELECT COUNT(*) FROM fs_fixtures WHERE round_no=?', (round_no,)).fetchone()[0]
            if existing: return await ctx.send(f'❌ Round {round_no} fixtures already exist.')
            groups={}
            for row in teams: groups.setdefault(row[3], []).append(row)
            pairs=[]
            for group, entries in groups.items():
                entries=list(entries)
                # Circle-method round robin: each team plays at most once in a round.
                if len(entries) % 2: entries.append(None)
                n=len(entries)
                total_rounds=n-1
                if round_no > total_rounds: continue
                rotation=entries[:]
                for r in range(1, round_no):
                    rotation=[rotation[0], rotation[-1], *rotation[1:-1]]
                for i in range(n//2):
                    a,b=rotation[i],rotation[n-1-i]
                    if a is None or b is None: continue
                    # Alternate home advantage by round and pairing index.
                    home,away=(a,b) if (round_no+i)%2 else (b,a)
                    pairs.append((group,home,away))
            if not pairs:
                return await ctx.send('No fixtures exist for that round. Check the round number and group sizes.')
            today=datetime.now(ZoneInfo('Asia/Kolkata')).date().isoformat()
            # One round is scheduled per day; all fixtures in this round are the day's matches.
            match_date=(datetime.now(ZoneInfo('Asia/Kolkata')).date() + timedelta(days=round_no-1)).isoformat()
            for group,home,away in pairs:
                c.execute('INSERT INTO fs_fixtures(round_no,group_name,home_role_id,away_role_id,title,match_date) VALUES(?,?,?,?,?,?)',
                          (round_no,group,home[0],away[0],fixture_title[:100],match_date))
            fixture_rows=c.execute('SELECT id,group_name,home_role_id,away_role_id FROM fs_fixtures WHERE round_no=? ORDER BY group_name,id', (round_no,)).fetchall()
        sent=0; failed=[]
        role_map={r[0]:r for r in teams}
        for fid,group,home_id,away_id in fixture_rows:
            home=role_map[home_id]; away=role_map[away_id]
            channel=self.bot.get_channel(home[2])
            if channel is None:
                try: channel=await self.bot.fetch_channel(home[2])
                except (discord.HTTPException, discord.NotFound, discord.Forbidden): channel=None
            if channel is None:
                failed.append(str(fid)); continue
            embed=discord.Embed(title=f'🏆 {fixture_title[:100]}', description=(
                f'**{tour[0]} · Round {round_no} · {group}**\n\n'
                f'<@&{home_id}> **VS** <@&{away_id}>\n\n'
                f'🏟️ Home stadium: <#{home[2]}>\n📅 Match day: **{match_date}**\n🆔 Fixture ID: **{fid}**'), color=discord.Color.gold())
            try:
                msg=await channel.send(embed=embed, allowed_mentions=discord.AllowedMentions(roles=True, users=False, everyone=False))
                with db() as c: c.execute('UPDATE fs_fixtures SET posted_message_id=? WHERE id=?',(msg.id,fid))
                sent+=1
            except discord.HTTPException: failed.append(str(fid))
        await ctx.send(f'✅ Round **{round_no}** generated for **{match_date}**. Posted **{sent}/{len(fixture_rows)}** fixtures to the home stadium channels.' + (f'\n⚠️ Could not post fixture IDs: {", ".join(failed)}' if failed else ''))

    @tournament.command(name='schedule', aliases=['fixschedule'])
    async def tournament_schedule(self, ctx):
        if not await self.dev_only(ctx): return
        with db() as c:
            rows=c.execute('SELECT id,round_no,group_name,home_role_id,away_role_id,title,match_date,status FROM fs_fixtures ORDER BY round_no,group_name,id').fetchall()
            names={r[0]:r[1] for r in c.execute('SELECT role_id,role_name FROM fs_teams').fetchall()}
        if not rows: return await ctx.send('No fixtures have been generated yet.')
        lines=[f'**#{i} · Round {r} · {g} · {d}**\n{names.get(h, str(h))} vs {names.get(a, str(a))} — {title} · {status}' for i,r,g,h,a,title,d,status in rows[:25]]
        await ctx.send('📅 **Tournament Fixture Schedule**\n'+'\n\n'.join(lines))

    @tournament.command(name='result', aliases=['fixresult'])
    async def tournament_result(self, ctx, fixture_id: int, winner: discord.Role):
        if not await self.dev_only(ctx): return
        with db() as c:
            row=c.execute('SELECT home_role_id,away_role_id,status FROM fs_fixtures WHERE id=?',(fixture_id,)).fetchone()
            if not row: return await ctx.send('Unknown fixture ID.')
            if winner.id not in row[:2]: return await ctx.send('Winner must be one of the two teams in that fixture.')
            if row[2]=='completed': return await ctx.send('That fixture result has already been recorded.')
            c.execute('BEGIN IMMEDIATE')
            c.execute("UPDATE fs_fixtures SET status='completed',winner_role_id=? WHERE id=?",(winner.id,fixture_id))
        await ctx.send(f'🏁 Result recorded: **{winner.name}** won fixture **#{fixture_id}**.')

    @tournament.command(name='table', aliases=['standings'])
    async def tournament_table(self, ctx):
        if not await self.dev_only(ctx): return
        with db() as c:
            teams=c.execute('SELECT role_id,role_name,group_name FROM fs_teams').fetchall()
            results=c.execute("SELECT home_role_id,away_role_id,winner_role_id FROM fs_fixtures WHERE status='completed'").fetchall()
        if not teams: return await ctx.send('No teams registered.')
        stats={r[0]:[r[1],r[2],0,0,0] for r in teams}
        for home,away,winner in results:
            if home in stats and away in stats:
                stats[home][3]+=1; stats[away][3]+=1
                if winner==home: stats[home][2]+=1
                elif winner==away: stats[away][2]+=1
        lines=[]
        for group in sorted({v[1] for v in stats.values()}):
            lines.append(f'**{group}**')
            for role_id,v in sorted(((k,v) for k,v in stats.items() if v[1]==group),key=lambda x:(-x[1][2],x[1][0])):
                lines.append(f'<@&{role_id}> — {v[2]} wins · {v[3]} played')
        await ctx.send('🏆 **Tournament Standings**\n'+'\n'.join(lines), allowed_mentions=discord.AllowedMentions.none())

    @commands.command(name='gamechannel')
    async def gamechannel(self, ctx, action: str, channel: Optional[discord.TextChannel] = None):
        if not ctx.guild or not (ctx.author.guild_permissions.manage_guild or self.is_dev(ctx)):
            return await ctx.send('You need **Manage Server** permission to change game-channel restrictions.')
        action=action.lower()
        if action not in {'disable','enable','list'}:
            return await ctx.send('Usage: `!gamechannel disable #channel`, `!gamechannel enable #channel`, or `!gamechannel list`.')
        if action=='list':
            with db() as c: rows=c.execute('SELECT channel_id FROM fs_game_channels WHERE guild_id=?',(ctx.guild.id,)).fetchall()
            return await ctx.send('🔇 Disabled game channels: '+(', '.join(f'<#{r[0]}>' for r in rows) if rows else 'None'))
        channel=channel or ctx.channel
        with db() as c:
            if action=='disable':
                c.execute('INSERT OR REPLACE INTO fs_game_channels(guild_id,channel_id,disabled_by,disabled_at) VALUES(?,?,?,?)',(ctx.guild.id,channel.id,ctx.author.id,int(time.time())))
            else: c.execute('DELETE FROM fs_game_channels WHERE guild_id=? AND channel_id=?',(ctx.guild.id,channel.id))
        await ctx.send(f'🔇 Game commands are now silently blocked in {channel.mention}.' if action=='disable' else f'🔊 Game commands are enabled again in {channel.mention}.')

class Bot(commands.Bot):
    def __init__(self):
        intents = discord.Intents.default()
        intents.message_content = True
        intents.members = True  # Required for reliable member lists and join/leave events.
        super().__init__(command_prefix=PREFIX, intents=intents, help_command=None)
        self.add_check(self._check_command_blacklist)

    async def _check_command_blacklist(self, ctx):
        command = ctx.command
        if ctx.guild and command and command.cog_name in {'Game', 'MMORPG', 'ShowdownCompetitive'}:
            with db() as c:
                blocked = c.execute('SELECT 1 FROM fs_game_channels WHERE guild_id=? AND channel_id=?', (ctx.guild.id, ctx.channel.id)).fetchone()
            if blocked:
                try:
                    await ctx.message.delete()
                except discord.HTTPException:
                    pass
                return False  # Intentionally silent: no command output in restricted channels.
        if not ctx.guild or not command or ctx.author.id in OWNER_IDS:
            return True
        if command.name in {'blacklist', 'whitelist'} or command.cog_name != 'CarlStyleExtensions':
            return True
        command_name = command.qualified_name.lower()
        with db() as c:
            row = c.execute('SELECT 1 FROM cv_command_blacklist WHERE guild_id=? AND user_id=? AND command_name=?',
                            (ctx.guild.id, ctx.author.id, command_name)).fetchone()
        if row:
            await ctx.send(f'🚫 You are not allowed to use `!{command_name}` in this server.', allowed_mentions=discord.AllowedMentions.none())
            return False
        return True

    async def setup_hook(self):
        await self.add_cog(Game(self));await self.add_cog(CarlStyleExtensions(self));await self.add_cog(EventsMissions(self))
        await self.add_cog(MMORPG(self))
        await self.add_cog(ShowdownCompetitive(self))
        await self.add_cog(FootballSageTournament(self))
        self.add_view(TicketPanelView(self))
        self.add_view(TicketCloseView(self, 0))
        await load_pokemon_list();await self.tree.sync()
        self._pv_loop_monitor_task = asyncio.create_task(self._pv_monitor_event_loop())

    async def _pv_monitor_event_loop(self):
        loop = asyncio.get_running_loop()
        interval = 5.0
        expected = loop.time() + interval
        while not self.is_closed():
            await asyncio.sleep(interval)
            now = loop.time()
            lag = max(0.0, now - expected)
            if lag >= 1.0:
                print(f'[EVENT LOOP LAG] delayed_by={lag:.2f}s; likely blocking sync work or host CPU pressure')
            expected = now + interval

    async def on_command(self, ctx):
        ctx._pv_command_started = time.monotonic()
        if ctx.command and ctx.command.qualified_name.lower().startswith('pv'):
            print(f'[SHOWDOWN][COMMAND RECEIVED] !{ctx.command.qualified_name} author_id={ctx.author.id} guild_id={getattr(ctx.guild, "id", "DM")}')

    async def on_ready(self):
        print(f'Logged in as {self.user}')
        print(f'Loaded {len(POKEMON_LIST)} Pokémon species.')
        print(f'[DATABASE] Using persistent database path: {DB}')
        expected = ('role', 'dump', 'setautorole', 'ping')
        registered = {command.name for command in self.walk_commands()}
        missing = [name for name in expected if name not in registered]
        if missing:
            print(f'[COMMAND REGISTRATION ERROR] Missing commands: {", ".join(missing)}')
        else:
            print('[COMMAND CHECK] Registered: !role, !dump, !setautorole, !ping')

        # Showdown command registration diagnostics. This makes a missing cog or
        # command visible in the hosting console instead of silently failing.
        pv_group = self.get_command('pv')
        pv_challenge = self.get_command('pv challenge')
        if pv_group is None or pv_challenge is None:
            print('[SHOWDOWN][COMMAND REGISTRATION ERROR] !pv or !pv challenge is NOT registered.')
            print('[SHOWDOWN] Check that showdown_competitive.py is beside bot.py and imports successfully.')
        else:
            print('[SHOWDOWN][COMMAND CHECK] Registered: !pv, !pv formats, !pv challenge')
        try:
            from showdown_competitive import API_URL as _pv_api_url, API_KEY as _pv_api_key
            if _pv_api_url and _pv_api_key:
                print(f'[SHOWDOWN][CONFIG] Engine URL configured: {_pv_api_url}')
            else:
                print('[SHOWDOWN][CONFIG WARNING] SHOWDOWN_API_URL or SHOWDOWN_API_KEY is missing. Challenge messages can be created, but battles cannot start until the separate Showdown engine is configured.')
        except Exception as _pv_config_error:
            print(f'[SHOWDOWN][CONFIG ERROR] Could not inspect engine configuration: {_pv_config_error}')
    async def on_message(self, message):
        if message.author.bot:
            return
        # Banned users can still chat normally; PokéVanta-prefixed commands are blocked.
        if message.content.startswith(PREFIX) and message.author.id not in OWNER_IDS:
            # Cache bot-ban checks briefly so routine commands don't repeatedly open SQLite.
            cached = BOT_BAN_CACHE.get(message.author.id)
            now_mono = time.monotonic()
            if cached and now_mono - cached[0] < BOT_BAN_CACHE_TTL:
                ban_reason = cached[1]
            else:
                with db() as c:
                    ban_row = c.execute('SELECT reason FROM bot_bans WHERE user_id=?', (message.author.id,)).fetchone()
                ban_reason = ban_row[0] if ban_row else None
                BOT_BAN_CACHE[message.author.id] = (now_mono, ban_reason)
            if ban_reason:
                e = discord.Embed(title='🚫 You are banned from PokéVanta', description='You cannot use PokéVanta commands because your account has been banned from the bot.', color=discord.Color.red())
                e.add_field(name='Reason', value=discord.utils.escape_markdown(ban_reason)[:1024], inline=False)
                e.set_footer(text='Contact a PokéVanta developer if you believe this ban was issued by mistake.')
                try:
                    await message.reply(embed=e, mention_author=False)
                except discord.HTTPException:
                    pass
                return
        await self.process_commands(message)
    async def on_command_completion(self, ctx):
        """Log moderation actions to this server's !setlog channel; ignore routine commands."""
        started = getattr(ctx, '_pv_command_started', None)
        if started is not None:
            elapsed = time.monotonic() - started
            if elapsed >= 2.0:
                name = ctx.command.qualified_name if ctx.command else 'unknown'
                print(f'[SLOW COMMAND] command=!{name} duration={elapsed:.2f}s author_id={ctx.author.id}')
        if not ctx.guild or not getattr(ctx, 'command', None):
            return
        command_name = ctx.command.qualified_name.lower().split()[-1]
        moderation_commands = {
            'ban', 'unban', 'kick', 'mute', 'unmute', 'timeout', 'untimeout',
            'warn', 'warnings', 'clearwarnings', 'removewarn', 'clear', 'purge',
            'lock', 'unlock', 'slowmode', 'roleadd', 'roleall', 'roleremove', 'rolecreate',
            'roledelete', 'setnick', 'automodword', 'automodwords'
        }
        if command_name not in moderation_commands:
            return
        try:
            settings_cog = self.get_cog('CarlStyleExtensions')
            log_id = settings_cog.setting(ctx.guild.id, 'log_channel') if settings_cog else None
            log_channel = ctx.guild.get_channel(int(log_id)) if log_id else None
            if not log_channel:
                return
            details = (getattr(ctx.message, 'content', '') or f'/{command_name}')[:900]
            embed = discord.Embed(title=f'🛡️ Moderation Action · {command_name.title()}',
                                  description=f'**Moderator:** {ctx.author.mention} (`{ctx.author.id}`)\n**Command:** `{discord.utils.escape_markdown(details)}`',
                                  color=discord.Color.orange(), timestamp=discord.utils.utcnow())
            embed.add_field(name='Channel', value=getattr(ctx.channel, 'mention', str(ctx.channel)), inline=True)
            embed.set_footer(text=f'Server: {ctx.guild.name} • {ctx.guild.id}')
            await log_channel.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())
        except Exception as exc:
            print(f'[MODERATION LOG ERROR] guild={ctx.guild.id}: {type(exc).__name__}: {exc}')

    async def on_interaction(self, interaction):
        """Do not mirror every button/select click into logs; transaction handlers log outcomes."""
        return

    @commands.command(name='gamelogs', aliases=['glogs'])
    async def game_logs_command(self, ctx, category: str = 'all', limit: int = 20):
        """Developer-only view of Pokémon, trading, coins and command logs."""
        if ctx.author.id not in OWNER_IDS:
            return await ctx.send('❌ This command is restricted to the bot developers.')
        allowed = {'all', 'pokemon', 'trading', 'coins', 'commands'}
        category = category.lower()
        if category not in allowed:
            return await ctx.send('Use `!gamelogs [all|pokemon|trading|coins|commands] [limit]`.')
        limit = max(1, min(int(limit), 50))
        with db() as c:
            if category == 'all':
                rows = c.execute('SELECT created_at,category,user_id,guild_id,command,details FROM game_logs ORDER BY log_id DESC LIMIT ?', (limit,)).fetchall()
            else:
                rows = c.execute('SELECT created_at,category,user_id,guild_id,command,details FROM game_logs WHERE category=? ORDER BY log_id DESC LIMIT ?', (category, limit)).fetchall()
        if not rows:
            return await ctx.send('No game logs found for that filter yet.')
        lines = []
        for created, cat, uid, gid, command, details in rows:
            stamp = created.replace('T', ' ')[:19]
            safe = discord.utils.escape_markdown(details.replace('`', "'").replace('\n', ' '))
            lines.append(f'`{stamp} UTC` **{cat}** · <@{uid}> · `{command}` · `{safe[:180]}`')
        embed = discord.Embed(title=f'🔒 Developer Game Logs · {category.title()}', description='\n'.join(lines)[:4000], color=discord.Color.dark_grey())
        embed.set_footer(text='Visible only to configured developers. Logs contain command text and user/server IDs.')
        await ctx.send(embed=embed)

    async def on_command_error(self, ctx, error):
        # Handle expected command/input problems separately. Unexpected exceptions
        # are logged with their full traceback so they can be fixed accurately.
        if isinstance(error, commands.CommandNotFound):
            content = (getattr(ctx.message, 'content', '') or '').strip().lower()
            requested = ('!role', '!dump', '!setautorole', '!ping')
            if content == '!pv' or content.startswith('!pv '):
                try:
                    await ctx.send(
                        '❌ PokéVanta Showdown commands are not loaded. Check the hosting console for [SHOWDOWN][COMMAND REGISTRATION ERROR] and make sure `showdown_competitive.py` is uploaded beside `bot.py`.',
                        allowed_mentions=discord.AllowedMentions.none(),
                    )
                except discord.HTTPException:
                    pass
                return
            if any(content == name or content.startswith(name + ' ') for name in requested):
                try:
                    await ctx.send(
                        '❌ That command is not registered in the running bot. '
                        'Check that this updated Python file is the one being launched, then restart the bot.',
                        allowed_mentions=discord.AllowedMentions.none(),
                    )
                except discord.HTTPException:
                    pass
            return
        if isinstance(error, commands.CommandOnCooldown):
            try:
                await ctx.send(f'⏳ Try again in {error.retry_after:.1f} seconds.', allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException:
                pass
            return
        if isinstance(error, commands.CheckFailure):
            # Some cogs/checks already send their own explanation.
            return

        original = getattr(error, 'original', error)
        if isinstance(original, sqlite3.IntegrityError) and 'POKEMON_STORAGE_FULL' in str(original):
            try:
                with db() as c:
                    owned_count, storage_capacity = pokemon_storage_status(c, ctx.author.id)
                await ctx.send(pokemon_storage_full_message(owned_count, storage_capacity), allowed_mentions=discord.AllowedMentions.none())
            except Exception:
                await ctx.send('📦 Your Pokémon Storage is full. Upgrade it or make room before receiving another Pokémon.')
            return
        name = ctx.command.qualified_name if ctx.command else 'unknown'
        if name.lower().startswith('pv'):
            print(f'[SHOWDOWN][COMMAND ERROR] !{name}: {type(original).__name__}: {original}')
        if isinstance(original, commands.MissingRequiredArgument):
            # Use the command's registered signature rather than guessing a usage string.
            signature = getattr(ctx.command, 'signature', '') if ctx.command else ''
            usage = f'!{name} {signature}'.strip()
            try:
                await ctx.send(f'Usage: `{usage}`', allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException:
                pass
            return
        if isinstance(original, (commands.BadArgument, commands.BadUnionArgument, commands.MemberNotFound,
                                 commands.UserNotFound, commands.RoleNotFound, commands.ChannelNotFound,
                                 commands.EmojiNotFound, commands.MessageNotFound)):
            signature = getattr(ctx.command, 'signature', '') if ctx.command else ''
            usage = f'!{name} {signature}'.strip()
            try:
                await ctx.send(f'⚠️ I could not understand one of those arguments. Usage: `{usage}`',
                               allowed_mentions=discord.AllowedMentions.none())
            except discord.HTTPException:
                pass
            return

        import traceback
        _started = getattr(ctx, '_pv_command_started', None)
        _elapsed = f' | elapsed={time.monotonic() - _started:.2f}s' if _started is not None else ''
        print(f'\n[PokéVanta command error] command=!{name}{_elapsed} | author_id={getattr(ctx.author, "id", "unknown")} | guild_id={getattr(ctx.guild, "id", "DM")}')
        traceback.print_exception(type(original), original, original.__traceback__)
        try:
            if name.lower().startswith('pv'):
                await ctx.send(
                    '❌ PokéVanta Showdown encountered an error. The hosting console now contains the [SHOWDOWN][COMMAND ERROR] traceback. Please share that traceback to identify the exact failure.',
                    allowed_mentions=discord.AllowedMentions.none(),
                )
            else:
                await ctx.send('❌ This command failed unexpectedly. The full error has been printed in Termux. Please send the traceback to the bot maintainer.',
                               allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException as send_error:
            print(f'Could not send command-error notice (missing permissions or API failure): {send_error!r}')

async def main():
    global SESSION
    setup()
    if not TOKEN:raise RuntimeError('Set DISCORD_TOKEN first.')
    bot=Bot()
    try:await bot.start(TOKEN)
    finally:
        if SESSION:await SESSION.close()
if __name__=='__main__':asyncio.run(main())
