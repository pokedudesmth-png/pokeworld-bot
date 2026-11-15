"""PokéVanta Showdown: owned-Pokémon Random Battle and 1v1.

All battle calculations and turn resolution are performed by Pokémon Showdown's
BattleStream. This cog stores only competitive metadata in pv_showdown_* tables.
"""
import asyncio
import json
import os
import random
import re
import time
import sqlite3
import io

try:
    from PIL import Image, ImageDraw, ImageFont
except ImportError:
    Image = ImageDraw = ImageFont = None

if Image is None:
    print('[SHOWDOWN][GRAPHICS] Pillow is not installed. Battle graphics are disabled; add Pillow>=10.0.0 to the hosting requirements and reinstall dependencies.')
else:
    _RESAMPLE_NEAREST = getattr(getattr(Image, 'Resampling', Image), 'NEAREST', 0)
    _PALETTE_ADAPTIVE = getattr(getattr(Image, 'Palette', Image), 'ADAPTIVE', 1)
    _FLIP_LEFT_RIGHT = getattr(getattr(Image, 'Transpose', Image), 'FLIP_LEFT_RIGHT', 0)
from contextlib import contextmanager

import aiohttp
import discord
from discord.ext import commands

_DB_ENV_PATH = (os.getenv('POKEMON_DB_PATH') or '').strip()
_DB_DATA_DIR = (os.getenv('POKEMON_DATA_DIR') or '').strip()
if _DB_ENV_PATH:
    DB = os.path.abspath(os.path.expanduser(_DB_ENV_PATH))
elif _DB_DATA_DIR:
    DB = os.path.abspath(os.path.join(os.path.expanduser(_DB_DATA_DIR), 'pokemon_game.db'))
else:
    DB = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pokemon_game.db'))
API_URL = (os.getenv('SHOWDOWN_API_URL') or '').rstrip('/')
API_KEY = os.getenv('SHOWDOWN_API_KEY') or ''


@contextmanager
def _db():
    conn = sqlite3.connect(DB, timeout=8.0)
    conn.row_factory = sqlite3.Row
    try:
        conn.execute('PRAGMA busy_timeout=8000')
        conn.execute('PRAGMA foreign_keys=ON')
        yield conn
        if conn.in_transaction:
            conn.commit()
    except BaseException:
        if conn.in_transaction:
            conn.rollback()
        raise
    finally:
        conn.close()


def _norm(value):
    return re.sub(r'[^a-z0-9]', '', str(value or '').lower())


def _parse_request(private_messages):
    """Accept Showdown requests from direct objects or protocol-log wrappers."""
    if isinstance(private_messages, dict):
        # API versions may wrap the actual request one level deep.
        for key in ('request', 'data', 'payload'):
            nested = private_messages.get(key)
            if isinstance(nested, dict) and ('active' in nested or 'teamPreview' in nested or 'forceSwitch' in nested or 'wait' in nested):
                return nested
            if isinstance(nested, str):
                parsed = _parse_request(nested)
                if parsed:
                    return parsed
        if any(key in private_messages for key in ('active', 'teamPreview', 'forceSwitch', 'wait', 'side')):
            return private_messages
        return None
    if isinstance(private_messages, str):
        raw = private_messages.strip()
        if raw.startswith('{'):
            try:
                parsed = json.loads(raw)
                if isinstance(parsed, dict):
                    return _parse_request(parsed)
            except Exception:
                pass
        chunks = [private_messages]
    elif isinstance(private_messages, (list, tuple)):
        chunks = list(private_messages)
    else:
        return None
    for chunk in reversed(chunks):
        if isinstance(chunk, dict):
            parsed = _parse_request(chunk)
            if parsed:
                return parsed
            continue
        for line in reversed(str(chunk).splitlines()):
            if line.startswith('|request|'):
                try:
                    parsed = json.loads(line[len('|request|'):])
                    if isinstance(parsed, dict):
                        return parsed
                except Exception:
                    continue
    return None


def _protocol_lines(public_log):
    """Normalize Showdown publicLog variants into protocol lines."""
    if isinstance(public_log, dict):
        public_log = public_log.get('log') or public_log.get('publicLog') or public_log.get('lines') or []
    chunks = [public_log] if isinstance(public_log, str) else (public_log or [])
    lines = []
    for chunk in chunks:
        if isinstance(chunk, dict):
            chunk = chunk.get('log') or chunk.get('lines') or ''
        if isinstance(chunk, (list, tuple)):
            lines.extend(str(item) for item in chunk)
        else:
            lines.extend(str(chunk).splitlines())
    return [line.strip() for line in lines if str(line).strip()]


def _battle_turn_events(public_log, limit=14):
    """Build the latest-turn feed and calculate HP lost from Showdown's protocol log."""
    lines = _protocol_lines(public_log)
    turn_index = -1
    turn_number = None
    for i, line in enumerate(lines):
        parts = line.split('|')
        if len(parts) > 2 and parts[1].strip() == 'turn':
            turn_index, turn_number = i, parts[2].strip()

    # Seed each active Pokémon's current HP from switch/drag lines, then update
    # it as the official simulator publishes damage/heal events.
    hp_state = {}
    events = []
    for i, line in enumerate(lines):
        p = line.split('|')
        if len(p) < 3:
            continue
        tag, ident = p[1].strip(), p[2].strip()
        name = ident.split(': ', 1)[-1].strip()
        if tag in ('switch', 'drag') and len(p) > 4:
            hp_state[ident] = p[4].strip()
        elif tag in ('-damage', '-heal', '-sethp') and len(p) > 3:
            condition = p[3].strip()
            previous = hp_state.get(ident, '')
            old_match = re.search(r'(\d+(?:\.\d+)?)/(\d+(?:\.\d+)?)', previous)
            new_match = re.search(r'(\d+(?:\.\d+)?)/(\d+(?:\.\d+)?)', condition)
            if i >= turn_index:
                if tag == '-damage' and old_match and new_match and old_match.group(2) == new_match.group(2):
                    lost = max(0, float(old_match.group(1)) - float(new_match.group(1)))
                    amount = int(lost) if lost.is_integer() else round(lost, 1)
                    events.append(f'{name} took **{amount} damage**')
                elif tag == '-damage':
                    events.append(f'{name}: HP {condition}')
                elif tag == '-heal':
                    healed = max(0, float(new_match.group(1)) - float(old_match.group(1))) if old_match and new_match and old_match.group(2) == new_match.group(2) else None
                    events.append(f'{name} recovered {int(healed) if healed is not None else "HP"}')
            hp_state[ident] = condition
            continue

        if i < turn_index:
            continue
        try:
            if tag == 'move' and len(p) > 3:
                target = p[4].split(': ', 1)[-1].strip() if len(p) > 4 else ''
                events.append(f'{name} used {p[3]}' + (f' on {target}' if target else ''))
            elif tag == '-status' and len(p) > 3:
                events.append(f'{name}: {p[3].upper()}')
            elif tag == '-curestatus' and len(p) > 3:
                events.append(f'{name}: cured {p[3]}')
            elif tag in ('-boost', '-unboost') and len(p) > 4:
                events.append(f'{name}: {p[3]} {"up" if tag == "-boost" else "down"}')
            elif tag == 'faint':
                events.append(f'{name} fainted')
            elif tag == '-crit':
                events.append(f'Critical hit on {name}')
            elif tag == '-supereffective':
                events.append(f'Super effective against {name}')
            elif tag == '-resisted':
                events.append(f'Not very effective against {name}')
            elif tag == '-immune':
                events.append(f'{name} is immune')
            elif tag == '-miss':
                events.append(f'{name} missed')
            elif tag == '-fail':
                events.append(f'{name}: move failed')
            elif tag == 'cant' and len(p) > 3:
                events.append(f'{name} cannot move ({p[3]})')
            elif tag == '-terastallize' and len(p) > 3:
                events.append(f'{name} Terastallized into {p[3]}')
        except Exception:
            continue
    return (turn_number, events[-limit:])


def _format_log(public_log):
    """Discord battle feed: current turn only, including moves and battle effects."""
    turn, events = _battle_turn_events(public_log, limit=14)
    out = [f'**Turn {turn}**'] if turn else []
    for event in events:
        if ' used ' in event:
            out.append(f'⚔️ **{event}**')
        elif ': HP ' in event and '(healed)' in event:
            out.append(f'💚 {event}')
        elif ': HP ' in event:
            out.append(f'💥 {event}')
        elif any(x in event for x in (': BRN', ': PSN', ': PAR', ': SLP', ': FRZ', ': TOX')):
            out.append(f'🌀 {event}')
        elif 'fainted' in event:
            out.append(f'💫 {event}')
        elif 'Critical hit' in event:
            out.append(f'🎯 {event}')
        elif 'Super effective' in event:
            out.append(f'✨ {event}')
        elif 'Not very effective' in event:
            out.append(f'🛡️ {event}')
        else:
            out.append(f'• {event}')
    return '\n'.join(out)[-1000:] if out else 'Waiting for the current turn.'


class _MoveSelect(discord.ui.Select):
    def __init__(self, cog, battle_id, user_id, side, moves, can_tera=False):
        options = []
        for index, move in enumerate(moves[:4], 1):
            label = str(move.get('move') or f'Move {index}')[:100]
            detail = f"PP {move.get('pp', '?')}/{move.get('maxpp', '?')} · {move.get('type', 'Move')}"
            options.append(discord.SelectOption(label=label, value=f'move {index}', description=detail[:100]))
            if can_tera:
                options.append(discord.SelectOption(label=f'Terastallize · {label}'[:100], value=f'move {index} terastallize', description='Use this move and Terastallize'))
        super().__init__(placeholder='Choose your move', min_values=1, max_values=1, options=options[:25])
        self.cog, self.battle_id, self.user_id, self.side = cog, battle_id, user_id, side

    async def callback(self, interaction):
        if interaction.user.id != self.user_id:
            return await interaction.response.send_message('This move menu belongs to another trainer.', ephemeral=True)
        await interaction.response.defer(ephemeral=True)
        try:
            await self.cog._submit_choice(self.battle_id, self.user_id, self.side, self.values[0])
            await interaction.followup.send('Move submitted to Pokémon Showdown.', ephemeral=True)
        except Exception as exc:
            await interaction.followup.send(f'Could not submit move: {str(exc)[:700]}', ephemeral=True)


_MOVE_TYPE_EMOJI = {
    'normal': '⚪', 'fire': '🔥', 'water': '💧', 'electric': '⚡',
    'grass': '🍃', 'ice': '❄️', 'fighting': '🥊', 'poison': '☠️',
    'ground': '🟤', 'flying': '🪽', 'psychic': '🔮', 'bug': '🐛',
    'rock': '🪨', 'ghost': '👻', 'dragon': '🐉', 'dark': '🌑',
    'steel': '⚙️', 'fairy': '✨'
}


class _MoveButton(discord.ui.Button):
    def __init__(self, cog, battle_id, user_id, side, move_index, move, row=0):
        name = str(move.get('move') or f'Move {move_index}')
        move_type = str(move.get('type') or 'normal').lower()
        emoji = _MOVE_TYPE_EMOJI.get(move_type, '⚔️')
        unavailable = bool(move.get('disabled')) or int(move.get('pp') or 0) <= 0
        super().__init__(label=name[:80], style=discord.ButtonStyle.secondary if unavailable else discord.ButtonStyle.primary,
                         emoji=emoji, row=row, disabled=unavailable)
        self.cog, self.battle_id, self.user_id, self.side = cog, battle_id, user_id, side
        self.move_index = move_index

    async def callback(self, interaction):
        if interaction.user.id != self.user_id:
            return await interaction.response.send_message('This move menu belongs to another trainer.', ephemeral=True)
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            choice = f'move {self.move_index}'
            if getattr(self.view, 'tera_enabled', False):
                choice += ' terastallize'
            await self.cog._submit_choice(self.battle_id, self.user_id, self.side, choice)
            for item in self.view.children:
                item.disabled = True
            await interaction.edit_original_response(content='⚔️ Move submitted.', view=self.view)
        except Exception as exc:
            await interaction.followup.send(f'Could not submit move: {str(exc)[:500]}', ephemeral=True)


class _TeraToggle(discord.ui.Button):
    def __init__(self):
        super().__init__(label='Terastallize: OFF', style=discord.ButtonStyle.secondary, emoji='💎', row=2)

    async def callback(self, interaction):
        if interaction.user.id != self.view.user_id:
            return await interaction.response.send_message('This move menu belongs to another trainer.', ephemeral=True)
        self.view.tera_enabled = not self.view.tera_enabled
        self.label = 'Terastallize: ON' if self.view.tera_enabled else 'Terastallize: OFF'
        self.style = discord.ButtonStyle.success if self.view.tera_enabled else discord.ButtonStyle.secondary
        await interaction.response.edit_message(view=self.view)


class _MoveChoiceView(discord.ui.View):
    """Compact 2x2 Showdown move grid with an optional single Tera toggle."""
    def __init__(self, cog, battle_id, user_id, side, moves, can_tera=False, pokemon_name='Pokémon'):
        super().__init__(timeout=120)
        self.user_id = user_id
        self.tera_enabled = False
        for index, move in enumerate((moves or [])[:4], 1):
            self.add_item(_MoveButton(cog, battle_id, user_id, side, index, move, row=(index-1)//2))
        if can_tera:
            self.add_item(_TeraToggle())
        self.pokemon_name = pokemon_name


class _SwitchSelect(discord.ui.Select):
    def __init__(self, cog, battle_id, user_id, side, pokemon):
        options = []
        for index, mon in enumerate((pokemon or [])[:6], 1):
            details = str(mon.get('details') or mon.get('ident') or f'Pokémon {index}')
            condition = str(mon.get('condition') or '')
            if mon.get('active') or condition.lower().startswith('0 fnt'):
                continue
            options.append(discord.SelectOption(label=details[:100], value=f'switch {index}', description=condition[:100] or 'Switch to this Pokémon'))
        super().__init__(placeholder='Choose a Pokémon to switch in', min_values=1, max_values=1, options=options[:25])
        self.cog, self.battle_id, self.user_id, self.side = cog, battle_id, user_id, side

    async def callback(self, interaction):
        if interaction.user.id != self.user_id:
            return await interaction.response.send_message('This switch menu belongs to another trainer.', ephemeral=True)
        await interaction.response.defer(ephemeral=True)
        try:
            await self.cog._submit_choice(self.battle_id, self.user_id, self.side, self.values[0])
            await interaction.followup.send('Switch submitted to Pokémon Showdown.', ephemeral=True)
        except Exception as exc:
            await interaction.followup.send(f'Could not submit switch: {str(exc)[:700]}', ephemeral=True)


class _TeamPreviewSelect(discord.ui.Select):
    def __init__(self, cog, battle_id, user_id, side, pokemon):
        options = []
        for index, mon in enumerate((pokemon or [])[:6], 1):
            details = str(mon.get('details') or mon.get('ident') or f'Pokémon {index}')
            options.append(discord.SelectOption(label=details[:100], value=str(index), description='Choose this Pokémon as your lead'))
        super().__init__(placeholder='Choose your lead Pokémon', min_values=1, max_values=1, options=options)
        self.cog, self.battle_id, self.user_id, self.side = cog, battle_id, user_id, side

    async def callback(self, interaction):
        if interaction.user.id != self.user_id:
            return await interaction.response.send_message('This team-preview menu belongs to another trainer.', ephemeral=True)
        lead = int(self.values[0])
        order = [lead] + [n for n in range(1, len(self.options) + 1) if n != lead]
        await interaction.response.defer(ephemeral=True)
        try:
            await self.cog._submit_choice(self.battle_id, self.user_id, self.side, 'team ' + ''.join(map(str, order)))
            await interaction.followup.send('Team order submitted to Pokémon Showdown.', ephemeral=True)
        except Exception as exc:
            await interaction.followup.send(f'Could not submit team order: {str(exc)[:700]}', ephemeral=True)


class _SurrenderConfirmView(discord.ui.View):
    def __init__(self, cog, battle_id, user_id):
        super().__init__(timeout=30)
        self.cog, self.battle_id, self.user_id = cog, battle_id, user_id

    @discord.ui.button(label='Confirm surrender', style=discord.ButtonStyle.danger)
    async def confirm(self, interaction, button):
        if interaction.user.id != self.user_id:
            return await interaction.response.send_message('Only the trainer who opened this confirmation can surrender.', ephemeral=True)
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            await self.cog._surrender(self.battle_id, self.user_id)
            await interaction.followup.send('🏳️ You surrendered. The battle has ended.', ephemeral=True)
        except Exception as exc:
            await interaction.followup.send(f'Could not surrender: {str(exc)[:500]}', ephemeral=True)
        self.stop()

    @discord.ui.button(label='Keep battling', style=discord.ButtonStyle.secondary)
    async def cancel(self, interaction, button):
        if interaction.user.id != self.user_id:
            return await interaction.response.send_message('This confirmation belongs to another trainer.', ephemeral=True)
        await interaction.response.edit_message(content='⚔️ Keep battling!', view=None)
        self.stop()


class _BattleView(discord.ui.View):
    def __init__(self, cog, battle_id):
        super().__init__(timeout=6 * 60 * 60)
        self.cog, self.battle_id = cog, battle_id

    async def _choose(self, interaction, switching=False):
        record = self.cog._battle_record(self.battle_id)
        if not record:
            return await interaction.response.send_message('Battle record not found.', ephemeral=True)
        user_id = interaction.user.id
        if user_id not in (int(record['p1_user_id']), int(record['p2_user_id'])):
            return await interaction.response.send_message('You are not a player in this battle.', ephemeral=True)
        side = 'p1' if user_id == int(record['p1_user_id']) else 'p2'
        try:
            snapshot = await self.cog._request('GET', f"/v1/battles/{self.battle_id}?side={side}")
        except Exception as exc:
            return await interaction.response.send_message(f'Could not read battle state: {str(exc)[:700]}', ephemeral=True)
        if snapshot.get('finished'):
            await self.cog._finish_battle(self.battle_id, snapshot)
            return await interaction.response.send_message('This battle has already finished.', ephemeral=True)
        request = _parse_request(snapshot.get('request') or snapshot.get('privateMessages') or snapshot.get('privateLog'))
        if not request:
            keys = ', '.join(sorted(str(k) for k in snapshot.keys()))[:250]
            print(f'[SHOWDOWN][MOVES] No parseable request for {self.battle_id} ({side}); snapshot keys: {keys}')
            return await interaction.response.send_message('Showdown has not sent a readable move request yet. Please wait a moment and press Choose Move again. The bot logged the request format for diagnosis.', ephemeral=True)
        if request.get('wait'):
            return await interaction.response.send_message('Your move is already submitted. Wait for the opponent or the next turn.', ephemeral=True)
        view = discord.ui.View(timeout=120)
        if request.get('teamPreview'):
            picker = _TeamPreviewSelect(self.cog, self.battle_id, user_id, side, (request.get('side') or {}).get('pokemon') or [])
            if not picker.options:
                return await interaction.response.send_message('Showdown did not provide team-preview choices.', ephemeral=True)
            view.add_item(picker)
        elif switching or request.get('forceSwitch'):
            picker = _SwitchSelect(self.cog, self.battle_id, user_id, side, (request.get('side') or {}).get('pokemon') or [])
            if not picker.options:
                return await interaction.response.send_message('No available switch choices were provided by Showdown.', ephemeral=True)
            view.add_item(picker)
        else:
            active = request.get('active') or []
            if isinstance(active, dict):
                active = [active]
            moves = (active[0].get('moves') or []) if active and isinstance(active[0], dict) else []
            if not moves:
                rq_keys = ', '.join(sorted(str(k) for k in request.keys()))[:180]
                print(f'[SHOWDOWN][MOVES] Request has no active moves for {self.battle_id} ({side}); request keys: {rq_keys}; active={str(active)[:500]}')
                return await interaction.response.send_message('No move list was included in the latest Showdown request. If this is a forced switch or recharge turn, use Switch Pokémon; otherwise try again shortly. Check the bot log for [SHOWDOWN][MOVES].', ephemeral=True)
            side_pokemon = (request.get('side') or {}).get('pokemon') or []
            active_mon = next((mon for mon in side_pokemon if mon.get('active')), None)
            active_mon_name = str((active_mon or {}).get('details') or 'Active Pokémon').split(',', 1)[0]
            move_view = _MoveChoiceView(
                self.cog, self.battle_id, user_id, side, moves,
                bool(active[0].get('canTerastallize')), active_mon_name
            )
            return await interaction.response.send_message(
                f'**{active_mon_name[:60]} · Choose a move**', view=move_view, ephemeral=True
            )
        await interaction.response.send_message('Choose an action:', view=view, ephemeral=True)

    @discord.ui.button(label='Choose Move', style=discord.ButtonStyle.primary, emoji='⚔️')
    async def move_button(self, interaction, button):
        await self._choose(interaction, switching=False)

    @discord.ui.button(label='Switch Pokémon', style=discord.ButtonStyle.secondary, emoji='🔄')
    async def switch_button(self, interaction, button):
        await self._choose(interaction, switching=True)

    @discord.ui.button(label='Surrender', style=discord.ButtonStyle.danger, emoji='🏳️')
    async def surrender_button(self, interaction, button):
        record = self.cog._battle_record(self.battle_id)
        if not record or interaction.user.id not in (int(record['p1_user_id']), int(record['p2_user_id'])):
            return await interaction.response.send_message('You are not a player in this battle.', ephemeral=True)
        await interaction.response.send_message(
            'Are you sure you want to surrender? This will count as a defeat.',
            view=_SurrenderConfirmView(self.cog, self.battle_id, interaction.user.id),
            ephemeral=True
        )


class _ChallengePokemonSelect(discord.ui.Select):
    def __init__(self, view, pokemon):
        self.challenge_view = view
        options = []
        for mon in pokemon[:25]:
            shiny = '✨ ' if int(mon.get('shiny') or 0) else ''
            label = f"{shiny}{mon['name']} · Box #{mon['box_id']}"[:100]
            description = f"Level {mon.get('level') or 1} · Box ID {mon['box_id']}"[:100]
            options.append(discord.SelectOption(label=label, value=str(mon['box_id']), description=description))
        super().__init__(placeholder='Choose your Pokémon for this 1v1', min_values=1, max_values=1, options=options)

    async def callback(self, interaction):
        view = self.challenge_view
        if interaction.user.id != view.opponent_id:
            return await interaction.response.send_message('This Pokémon selection belongs to the challenged trainer.', ephemeral=True)
        with _db() as c:
            pending = c.execute('SELECT status FROM pv_showdown_challenges WHERE challenge_id=?', (view.challenge_id,)).fetchone()
        if not pending or pending['status'] != 'pending':
            return await interaction.response.send_message('This challenge is no longer pending.', ephemeral=True)
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            await view.cog._start_battle(view.challenge, int(self.values[0]))
            await view._mark_message(interaction, 'accepted')
            await interaction.followup.send('⚔️ Challenge accepted! Your Pokémon Showdown battle has started.', ephemeral=True)
        except Exception as exc:
            await interaction.followup.send(f'❌ Could not start the battle: {str(exc)[:900]}', ephemeral=True)


class _ChallengeView(discord.ui.View):
    def __init__(self, cog, challenge):
        super().__init__(timeout=15 * 60)
        self.cog = cog
        self.challenge = dict(challenge)
        self.challenge_id = int(challenge['challenge_id'])
        self.opponent_id = int(challenge['opponent_id'])
        self.challenge_message = None

    async def _valid_opponent(self, interaction):
        if interaction.user.id != self.opponent_id:
            await interaction.response.send_message('Only the invited trainer can respond to this challenge.', ephemeral=True)
            return False
        if interaction.guild_id != int(self.challenge['guild_id']):
            await interaction.response.send_message('This challenge belongs to a different server.', ephemeral=True)
            return False
        with _db() as c:
            row = c.execute('SELECT status FROM pv_showdown_challenges WHERE challenge_id=?', (self.challenge_id,)).fetchone()
        if not row or row['status'] != 'pending':
            await interaction.response.send_message('This challenge is no longer pending.', ephemeral=True)
            return False
        return True

    async def _mark_message(self, interaction, status):
        message = self.challenge_message or interaction.message
        if message:
            try:
                embed = message.embeds[0] if message.embeds else discord.Embed(title='PokéVanta Showdown Challenge')
                embed = embed.copy()
                embed.add_field(name='Challenge status', value='Accepted ⚔️' if status == 'accepted' else 'Declined', inline=False)
                await message.edit(embed=embed, view=None)
            except Exception as exc:
                print(f'[SHOWDOWN] Could not update challenge message {self.challenge_id}: {exc}')
        self.stop()

    @discord.ui.button(label='Accept', style=discord.ButtonStyle.success, emoji='⚔️')
    async def accept_button(self, interaction, button):
        if not await self._valid_opponent(interaction):
            return
        self.challenge_message = interaction.message
        if self.challenge['mode'] == '1v1':
            owned = self.cog._eligible(self.opponent_id)
            # Box IDs are unique per trainer; Discord select menus allow at most 25 entries.
            owned = [m for m in owned if m.get('box_id') is not None]
            if not owned:
                return await interaction.response.send_message('You do not have an eligible Pokémon for this 1v1.', ephemeral=True)
            picker_view = discord.ui.View(timeout=180)
            picker_view.add_item(_ChallengePokemonSelect(self, owned))
            return await interaction.response.send_message('Choose the Pokémon from your collection:', view=picker_view, ephemeral=True)

        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            await self.cog._start_battle(self.challenge)
            await self._mark_message(interaction, 'accepted')
            await interaction.followup.send('⚔️ Challenge accepted! Your Pokémon Showdown battle has started.', ephemeral=True)
        except Exception as exc:
            await interaction.followup.send(f'❌ Could not start the battle: {str(exc)[:900]}', ephemeral=True)

    @discord.ui.button(label='Decline', style=discord.ButtonStyle.danger, emoji='✖️')
    async def decline_button(self, interaction, button):
        if not await self._valid_opponent(interaction):
            return
        self.challenge_message = interaction.message
        with _db() as c:
            c.execute("UPDATE pv_showdown_challenges SET status='declined' WHERE challenge_id=? AND status='pending'", (self.challenge_id,))
        await interaction.response.send_message('Challenge declined.', ephemeral=True)
        await self._mark_message(interaction, 'declined')


def _active_battle_sides(public_log):
    active = {'p1': None, 'p2': None}
    hp = {'p1': '', 'p2': ''}
    for line in _protocol_lines(public_log):
        parts = line.split('|')
        if len(parts) < 3:
            continue
        tag = parts[1].strip()
        ident = parts[2]
        side = 'p1' if ident.startswith('p1') else 'p2' if ident.startswith('p2') else None
        if not side:
            continue
        if tag in ('switch', 'drag') and len(parts) > 3:
            details = parts[3].split(',', 1)[0].strip()
            active[side] = details or ident.split(':', 1)[-1].strip()
            hp[side] = parts[4].strip() if len(parts) > 4 else ''
        elif tag in ('-damage', '-heal', '-sethp') and len(parts) > 3:
            hp[side] = parts[3].strip()
        elif tag == 'faint':
            hp[side] = '0 fnt'
    return active, hp


def _battle_statuses(public_log):
    """Current active Pokémon major status, derived from Showdown protocol events."""
    statuses = {'p1': '', 'p2': ''}
    for line in _protocol_lines(public_log):
        parts = line.split('|')
        if len(parts) < 3:
            continue
        tag, ident = parts[1].strip(), parts[2]
        side = 'p1' if ident.startswith('p1') else 'p2' if ident.startswith('p2') else None
        if not side:
            continue
        if tag in ('switch', 'drag'):
            condition = parts[4].split() if len(parts) > 4 else []
            statuses[side] = condition[1].lower() if len(condition) > 1 else ''
        elif tag == '-status' and len(parts) > 3:
            statuses[side] = parts[3].strip().lower()
        elif tag in ('-curestatus', '-cureteam'):
            statuses[side] = ''
    return statuses


def _status_label(status):
    labels = {'brn': 'BRN', 'psn': 'PSN', 'tox': 'TOX',
              'par': 'PAR', 'slp': 'SLP', 'frz': 'FRZ'}
    return labels.get(str(status or '').lower(), str(status or '').upper())



def _sprite_url(species, back=False):
    """Return a lightweight static Showdown sprite URL (never an static battle image)."""
    slug = re.sub(r'[^a-z0-9]', '', str(species or '').lower())
    if not slug:
        return None
    folder = 'gen5-back' if back else 'gen5'
    return f'https://play.pokemonshowdown.com/sprites/{folder}/{slug}.png'


def _hp_fraction(condition):
    match = re.search(r'(\d+(?:\.\d+)?)/(\d+(?:\.\d+)?)', str(condition or ''))
    if not match:
        return (0.0, 'FAINTED') if 'fnt' in str(condition or '').lower() else (1.0, '')
    current, maximum = float(match.group(1)), float(match.group(2))
    return (max(0.0, min(1.0, current / maximum if maximum else 0.0)), f'{int(current)}/{int(maximum)}')


async def _download_sprite(session, species, back=False):
    """Fetch one static PNG sprite with strict response-size and timeout limits."""
    url = _sprite_url(species, back=back)
    if not url:
        return None
    try:
        async with session.get(url, timeout=aiohttp.ClientTimeout(total=5)) as response:
            if response.status != 200 or 'image' not in response.headers.get('Content-Type', ''):
                return None
            length = int(response.headers.get('Content-Length') or 0)
            if length > 1_500_000:
                return None
            data = await response.content.read(1_500_001)
            if len(data) > 1_500_000:
                return None
            return data
    except Exception as exc:
        print(f'[SHOWDOWN][GRAPHICS] Sprite fetch failed for {species}: {exc}')
        return None


def _render_showdown_image(p1_sprite, p2_sprite, p1_name, p2_name,
                           p1_hp, p2_hp, p1_user, p2_user, turn,
                           statuses=None, events=None):
    """Compose one polished, lightweight static battle card (no frame animation)."""
    from PIL import Image, ImageDraw, ImageFont, ImageFile
    ImageFile.LOAD_TRUNCATED_IMAGES = True
    import math

    W, H = 900, 590
    statuses = statuses or {'p1': '', 'p2': ''}
    events = events or []
    im = Image.new('RGB', (W, H), (18, 30, 43))
    d = ImageDraw.Draw(im, 'RGBA')

    # Smooth stadium sky built from horizontal bands (no per-pixel loops).
    top = (25, 48, 72)
    bottom = (77, 112, 112)
    for y in range(0, 330, 3):
        t = y / 330
        c = tuple(int(top[i] * (1-t) + bottom[i] * t) for i in range(3))
        d.rectangle((0, y, W, y+3), fill=(*c, 255))
    d.rectangle((0, 330, W, H), fill=(24, 67, 60, 255))
    # Distant arena silhouette and soft stadium lights.
    d.polygon([(0, 275), (120, 210), (245, 270), (390, 205), (540, 265),
               (710, 205), (900, 260), (900, 360), (0, 360)], fill=(38, 77, 78, 170))
    for x in (80, 820):
        d.ellipse((x-90, 70, x+90, 250), fill=(180, 218, 221, 12))
    # Platforms.
    d.ellipse((35, 315, 420, 450), fill=(11, 34, 43, 190), outline=(123, 178, 163, 180), width=3)
    d.ellipse((500, 255, 870, 370), fill=(11, 34, 43, 175), outline=(123, 178, 163, 170), width=3)

    def get_font(size, bold=False):
        paths = (
            ['/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf',
             '/usr/share/fonts/truetype/liberation2/LiberationSans-Bold.ttf']
            if bold else
            ['/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf',
             '/usr/share/fonts/truetype/liberation2/LiberationSans-Regular.ttf']
        )
        for path in paths:
            try:
                return ImageFont.truetype(path, size)
            except Exception:
                continue
        return ImageFont.load_default()

    f_title = get_font(19, True)
    f_name = get_font(20, True)
    f_small = get_font(13, True)
    f_hp = get_font(12, True)

    def hud(x, y, width, trainer, species, condition, accent, status):
        # Compact opaque HUD cards with a readable two-line hierarchy.
        d.rounded_rectangle((x, y, x+width, y+104), radius=15,
                            fill=(8, 19, 31, 226), outline=(166, 199, 205, 150), width=2)
        d.rounded_rectangle((x+1, y+1, x+7, y+103), radius=3, fill=accent)
        d.text((x+18, y+12), str(trainer)[:24], font=f_small, fill=(172, 199, 210, 255))
        d.text((x+18, y+34), str(species or 'Waiting for Pokémon')[:24],
               font=f_name, fill=(250, 252, 255, 255))
        if status:
            label = _status_label(status)
            status_colors = {'brn': (174, 76, 48, 245), 'psn': (126, 83, 170, 245),
                             'tox': (126, 83, 170, 245), 'par': (169, 135, 42, 245),
                             'slp': (76, 104, 145, 245), 'frz': (64, 137, 174, 245)}
            badge_width = min(82, max(48, int(len(label) * 8.2)))
            d.rounded_rectangle((x+width-badge_width-14, y+52, x+width-14, y+69), radius=7,
                                fill=status_colors.get(str(status).lower(), (115, 52, 62, 245)),
                                outline=(230, 220, 220, 150))
            d.text((x+width-badge_width-8, y+54), label, font=f_hp, fill=(255, 255, 255, 255))
        frac, hp_text = _hp_fraction(condition)
        bx1, by1, bx2, by2 = x+18, y+73, x+width-18, y+84
        d.rounded_rectangle((bx1, by1, bx2, by2), radius=6, fill=(53, 67, 76, 255))
        bar = (69, 205, 125, 255) if frac > .5 else (239, 183, 70, 255) if frac > .2 else (226, 83, 82, 255)
        if frac > 0:
            d.rounded_rectangle((bx1, by1, bx1+max(2, int((bx2-bx1)*frac)), by2),
                                radius=6, fill=bar)
        d.text((x+width-86, y+87), hp_text or '—', font=f_hp, fill=(219, 232, 237, 255))

    hud(34, 28, 365, p2_user, p2_name, p2_hp, (224, 83, 98, 255), statuses.get('p2', ''))
    hud(501, 374, 365, p1_user, p1_name, p1_hp, (76, 166, 232, 255), statuses.get('p1', ''))

    # Crop transparent margins first, then enlarge the visible Pokémon itself.
    # This avoids sprites looking tiny or clipped when source canvases contain padding.
    def paste_sprite(data, max_box, anchor, flip=False):
        if not data:
            return
        sprite = None
        try:
            with Image.open(io.BytesIO(data)) as source:
                source.seek(0)
                sprite = source.convert('RGBA')
            alpha = sprite.getchannel('A')
            bbox = alpha.getbbox()
            alpha.close()
            if bbox:
                cropped = sprite.crop(bbox)
                sprite.close()
                sprite = cropped
            if flip:
                flipped = sprite.transpose(_FLIP_LEFT_RIGHT)
                sprite.close()
                sprite = flipped
            resample = _RESAMPLE_NEAREST
            scale = min(max_box[0] / max(1, sprite.width), max_box[1] / max(1, sprite.height))
            target = (max(1, int(sprite.width * scale)), max(1, int(sprite.height * scale)))
            if target != sprite.size:
                enlarged = sprite.resize(target, resample=resample)
                sprite.close()
                sprite = enlarged
            x = int(anchor[0] - sprite.width / 2)
            y = int(anchor[1] - sprite.height)
            # Clamp to the battle canvas so tall/wide sprites are never cut by edges.
            x = max(8, min(W - sprite.width - 8, x))
            y = max(8, min(H - sprite.height - 8, y))
            im.paste(sprite, (x, y), sprite)
        except Exception as exc:
            print(f'[SHOWDOWN][GRAPHICS] Could not composite sprite: {type(exc).__name__}: {exc}')
        finally:
            if sprite is not None:
                try: sprite.close()
                except Exception: pass

    # Keep the two silhouettes fully above their platforms and away from HUD cards.
    # P1 uses the angled rear sprite; P2 uses the angled front sprite.
    paste_sprite(p2_sprite, (340, 255), (690, 300), False)
    paste_sprite(p1_sprite, (355, 230), (270, 390), False)

    # Compact live battle feed: move, damage, healing and status events from this turn.
    d.rounded_rectangle((22, 486, 878, 574), radius=14, fill=(7, 18, 29, 225),
                        outline=(105, 166, 169, 170), width=2)
    d.text((42, 496), 'BATTLE FEED', font=f_small, fill=(112, 213, 202, 255))
    feed_font = get_font(15, True)
    for i, event in enumerate((events or [])[-3:]):
        clean = str(event).replace('**', '').replace('`', '')
        if len(clean) > 104:
            clean = clean[:101] + '...'
        d.text((42, 516 + i*18), clean, font=feed_font, fill=(238, 245, 248, 255))

    # Turn badge and restrained branding.
    d.rounded_rectangle((405, 20, 495, 54), radius=12, fill=(7, 17, 28, 215),
                        outline=(145, 190, 196, 130), width=1)
    d.text((425, 28), f'TURN {turn or "—"}', font=f_small, fill=(245, 250, 255, 255))
    d.rectangle((0, 0, W, 5), fill=(75, 190, 183, 255))
    return im


def _make_battle_image(sprite1_bytes, sprite2_bytes, p1_name, p2_name, hp, users, turn, statuses=None, events=None):
    """Return a single optimized PNG; peak memory stays bounded to one canvas."""
    from PIL import Image
    out = io.BytesIO()
    image = _render_showdown_image(
        sprite1_bytes, sprite2_bytes, p1_name, p2_name,
        hp.get('p1', ''), hp.get('p2', ''), users[0], users[1], turn, statuses, events
    )
    try:
        image.save(out, format='PNG', optimize=True, compress_level=6)
    finally:
        image.close()
    out.seek(0)
    return discord.File(out, filename='pokevanta-battle.png')


class ShowdownCompetitive(commands.Cog):
    """Two Showdown modes: owned-collection Random Battle and owned-Pokémon 1v1."""
    def __init__(self, bot):
        self.bot = bot
        self._choice_locks = {}
        self._start_lock = asyncio.Lock()
        with _db() as c:
            c.execute('''CREATE TABLE IF NOT EXISTS pv_showdown_challenges (
                challenge_id INTEGER PRIMARY KEY AUTOINCREMENT, guild_id INTEGER NOT NULL,
                channel_id INTEGER NOT NULL, challenger_id INTEGER NOT NULL, opponent_id INTEGER NOT NULL,
                mode TEXT NOT NULL, challenger_instance_id INTEGER, status TEXT NOT NULL DEFAULT 'pending',
                created_at INTEGER NOT NULL)''')
            c.execute('''CREATE TABLE IF NOT EXISTS pv_showdown_battles (
                battle_id TEXT PRIMARY KEY, guild_id INTEGER, channel_id INTEGER NOT NULL DEFAULT 0,
                p1_user_id INTEGER NOT NULL, p2_user_id INTEGER NOT NULL, mode TEXT NOT NULL DEFAULT 'random',
                format_id TEXT NOT NULL, p1_instance_ids_json TEXT NOT NULL DEFAULT '[]', p2_instance_ids_json TEXT NOT NULL DEFAULT '[]',
                status TEXT NOT NULL, created_at INTEGER NOT NULL, ended_at INTEGER, result TEXT)''')
            # Upgrade tables created by the earlier team-import stage without touching user/game data.
            challenge_cols = {r[1] for r in c.execute('PRAGMA table_info(pv_showdown_challenges)').fetchall()}
            if 'mode' not in challenge_cols: c.execute("ALTER TABLE pv_showdown_challenges ADD COLUMN mode TEXT NOT NULL DEFAULT 'random'")
            if 'challenger_instance_id' not in challenge_cols: c.execute('ALTER TABLE pv_showdown_challenges ADD COLUMN challenger_instance_id INTEGER')
            # Older challenge tables may not have stored the originating channel.
            # New challenges need this field so the battle can be posted back to
            # the channel where the invitation was created.
            if 'channel_id' not in challenge_cols:
                c.execute('ALTER TABLE pv_showdown_challenges ADD COLUMN channel_id INTEGER NOT NULL DEFAULT 0')
            battle_cols = {r[1] for r in c.execute('PRAGMA table_info(pv_showdown_battles)').fetchall()}
            for col, ddl in (('channel_id', 'INTEGER NOT NULL DEFAULT 0'), ('mode', "TEXT NOT NULL DEFAULT 'random'"),
                             ('p1_instance_ids_json', "TEXT NOT NULL DEFAULT '[]'"), ('p2_instance_ids_json', "TEXT NOT NULL DEFAULT '[]'"),
                             ('message_id', 'INTEGER'), ('p1_name', "TEXT NOT NULL DEFAULT ''"),
                             ('p2_name', "TEXT NOT NULL DEFAULT ''"), ('winner_user_id', 'INTEGER')):
                if col not in battle_cols: c.execute(f'ALTER TABLE pv_showdown_battles ADD COLUMN {col} {ddl}')

    async def cog_load(self):
        # Confirms that this exact module was imported and the cog was added.
        print(f'[SHOWDOWN][COG LOADED] module={__file__}', flush=True)
        print(
            f'[SHOWDOWN][COG COMMANDS] pv={self.bot.get_command("pv") is not None} '
            f'challenge={self.bot.get_command("pv challenge") is not None}',
            flush=True,
        )

    async def _request(self, method, path, payload=None):
        if not API_URL or not API_KEY:
            raise RuntimeError('Showdown API is not configured. Set SHOWDOWN_API_URL and SHOWDOWN_API_KEY in the Python hosting environment.')
        headers = {'Authorization': f'Bearer {API_KEY}'}
        timeout = aiohttp.ClientTimeout(total=30)
        async with aiohttp.ClientSession(timeout=timeout, headers=headers) as session:
            async with session.request(method, API_URL + path, json=payload) as response:
                try:
                    data = await response.json(content_type=None)
                except Exception:
                    data = {'error': f'Engine returned HTTP {response.status} with an unreadable response.'}
                if response.status >= 400:
                    raise RuntimeError(data.get('details') or data.get('error') or f'Engine request failed ({response.status}).')
                return data

    def _eligible(self, user_id):
        with _db() as c:
            rows = c.execute('''SELECT instance_id,box_id,dex_id,name,level,shiny,radiant,unclaimed
                FROM pokemon WHERE user_id=? AND COALESCE(radiant,0)=0 AND COALESCE(unclaimed,0)=0
                ORDER BY instance_id''', (int(user_id),)).fetchall()
        return [dict(r) for r in rows if r['name'] and r['dex_id']]

    def _get_box_pokemon(self, user_id, box_id):
        with _db() as c:
            row = c.execute('''SELECT instance_id,box_id,dex_id,name,level,shiny,radiant,unclaimed
                FROM pokemon WHERE user_id=? AND box_id=? AND COALESCE(radiant,0)=0 AND COALESCE(unclaimed,0)=0''',
                (int(user_id), int(box_id))).fetchone()
        return dict(row) if row else None

    def _battle_record(self, battle_id):
        with _db() as c:
            row = c.execute('SELECT * FROM pv_showdown_battles WHERE battle_id=?', (battle_id,)).fetchone()
        return dict(row) if row else None

    def _active_battle_conflict(self, channel_id=None, user_ids=()):
        conditions, params = [], []
        if channel_id is not None:
            conditions.append('channel_id=?')
            params.append(int(channel_id))
        for uid in user_ids:
            conditions.append('(p1_user_id=? OR p2_user_id=?)')
            params.extend([int(uid), int(uid)])
        if not conditions:
            return None
        with _db() as c:
            row = c.execute(
                "SELECT battle_id,channel_id,p1_user_id,p2_user_id FROM pv_showdown_battles "
                "WHERE status='active' AND (" + ' OR '.join(conditions) + ') LIMIT 1', tuple(params)
            ).fetchone()
        return dict(row) if row else None

    async def _start_battle(self, challenge, opponent_choice=None):
        channel_id = int(challenge.get('channel_id') or 0)
        players = (int(challenge['challenger_id']), int(challenge['opponent_id']))
        async with self._start_lock:
            channel_conflict = self._active_battle_conflict(channel_id=channel_id)
            if channel_conflict:
                raise RuntimeError('This channel already has an active Pokémon Showdown match. Finish it before starting another here.')
            player_conflict = self._active_battle_conflict(user_ids=players)
            if player_conflict:
                raise RuntimeError('One of these trainers is already playing an active Pokémon Showdown match.')
            return await self._start_battle_locked(challenge, opponent_choice)

    async def _start_battle_locked(self, challenge, opponent_choice=None):
        # Challenge views pass a compact in-memory dictionary. Resolve channel_id
        # from the persisted challenge row when it was not copied into that dict.
        if not challenge.get('channel_id'):
            with _db() as c:
                saved = c.execute(
                    'SELECT channel_id FROM pv_showdown_challenges WHERE challenge_id=?',
                    (int(challenge['challenge_id']),)
                ).fetchone()
            if saved and saved['channel_id']:
                challenge['channel_id'] = int(saved['channel_id'])
        if not challenge.get('channel_id'):
            raise RuntimeError(
                'This challenge has no saved channel ID. Create a new challenge after updating the bot.'
            )
        p1 = int(challenge['challenger_id'])
        p2 = int(challenge['opponent_id'])
        mode = challenge['mode']
        if not int(challenge.get('channel_id') or 0):
            raise RuntimeError('This is an older pending challenge without a saved channel. Create a new challenge and accept that one.')
        if mode == 'random':
            chosen = []
            selected_rows = []
            for uid in (p1, p2):
                owned = self._eligible(uid)
                # Showdown Species Clause: select six different species, with each
                # selected species represented by one currently-owned instance.
                unique = {}
                for row in owned:
                    unique.setdefault(int(row['dex_id']), []).append(row)
                # If a trainer owns multiple copies (including shiny copies),
                # choose a random owned instance for each distinct species.
                pool = [random.choice(copies) for copies in unique.values()]
                if len(pool) < 6:
                    raise RuntimeError(f'<@{uid}> needs at least six different eligible Pokémon species for Random Battle. Radiant and unclaimed Pokémon do not count.')
                picks = random.sample(pool, 6)
                team = await self._request('POST', '/v1/teams/random', {'species': [r['name'] for r in picks]})
                selected_names = [_norm(x) for x in team.get('species', [])]
                by_name = {_norm(r['name']): r for r in picks}
                mapped = [by_name[n] for n in selected_names if n in by_name]
                if len(mapped) != 6:
                    raise RuntimeError('Showdown could not build six valid random sets from the selected collection. Add more eligible Pokémon and try again.')
                chosen.append(team['packedTeam'])
                selected_rows.append(mapped)
            format_id = 'gen9customgame'
        else:
            first = self._get_box_pokemon(p1, challenge['challenger_instance_id'])
            second = self._get_box_pokemon(p2, opponent_choice)
            if not first or not second:
                raise RuntimeError('One of the selected Pokémon is no longer eligible or is no longer owned by its trainer.')
            a = await self._request('POST', '/v1/teams/single', {'species': first['name']})
            b = await self._request('POST', '/v1/teams/single', {'species': second['name']})
            chosen = [a['packedTeam'], b['packedTeam']]
            selected_rows = [[first], [second]]
            format_id = 'gen9customgame'
        p1_name = str(self.bot.get_user(p1) or f'Trainer {p1}')[:24]
        p2_name = str(self.bot.get_user(p2) or f'Trainer {p2}')[:24]
        started = await self._request('POST', '/v1/battles', {
            'format': format_id,
            'mode': mode,
            'p1': {'name': p1_name, 'team': chosen[0]},
            'p2': {'name': p2_name, 'team': chosen[1]},
        })
        battle_id = started['id']
        with _db() as c:
            c.execute('''INSERT INTO pv_showdown_battles(battle_id,guild_id,channel_id,p1_user_id,p2_user_id,mode,format_id,
                p1_instance_ids_json,p2_instance_ids_json,status,created_at,p1_name,p2_name)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)''', (battle_id, challenge['guild_id'], challenge['channel_id'], p1, p2,
                mode, format_id, json.dumps([r['instance_id'] for r in selected_rows[0]]),
                json.dumps([r['instance_id'] for r in selected_rows[1]]), 'active', int(time.time()), p1_name, p2_name))
            c.execute('UPDATE pv_showdown_challenges SET status=? WHERE challenge_id=?', ('accepted', challenge['challenge_id']))
        # Showdown emits each player's first request asynchronously. Do not
        # assume both requests exist immediately after the /battles response.
        # Wait until BOTH sides have a live request; Showdown itself decides
        # move order later from priority, Speed, Trick Room, ties, etc.
        initial = {'p1': None, 'p2': None}
        last_snapshots = {}
        for _ in range(100):  # up to ~10 seconds
            for side in ('p1', 'p2'):
                if initial[side] is not None:
                    continue
                try:
                    state = await self._request('GET', f'/v1/battles/{battle_id}?side={side}')
                    last_snapshots[side] = state
                    req = _parse_request(state.get('request') or state.get('privateMessages'))
                    if state.get('finished'):
                        raise RuntimeError(state.get('error') or 'Showdown ended the battle during startup.')
                    if req and not req.get('wait'):
                        initial[side] = req
                except RuntimeError:
                    raise
                except Exception:
                    # The reader may not have consumed the first sideupdate yet.
                    pass
            if all(initial.values()):
                break
            await asyncio.sleep(0.1)
        if not all(initial.values()):
            details = []
            for side in ('p1', 'p2'):
                state = last_snapshots.get(side) or {}
                req = _parse_request(state.get('request') or state.get('privateMessages'))
                details.append(f'{side}: ' + ('request received' if req else 'waiting for Showdown request'))
            with _db() as c:
                c.execute("UPDATE pv_showdown_battles SET status='finished',ended_at=?,result=? WHERE battle_id=? AND status='active'",
                          (int(time.time()), 'Battle startup failed: initial requests missing', battle_id))
            raise RuntimeError('Showdown did not send the initial requests to both trainers in time (' + '; '.join(details) + '). Please retry. The simulator controls move order by Pokémon Speed and move priority.')

        channel = self.bot.get_channel(int(challenge['channel_id']))
        if channel:
            snapshot = last_snapshots.get('p1') or await self._request('GET', f'/v1/battles/{battle_id}?side=p1')
            record = self._battle_record(battle_id)
            embed = self._battle_embed(record, snapshot)
            art = await self._battle_art(record, snapshot)
            if art:
                embed.set_image(url='attachment://pokevanta-battle.png')
            message = await channel.send(embed=embed, file=art, view=_BattleView(self, battle_id)) if art else await channel.send(embed=embed, view=_BattleView(self, battle_id))
            with _db() as c:
                c.execute('UPDATE pv_showdown_battles SET message_id=? WHERE battle_id=?', (message.id, battle_id))

    @commands.group(name='pv', invoke_without_command=True)
    async def pv(self, ctx):
        print(f'[SHOWDOWN][PV CALLBACK] invoked_by={ctx.author.id} guild={getattr(ctx.guild, "id", "DM")}', flush=True)
        e = discord.Embed(title='PokéVanta Showdown', color=discord.Color.blurple(), description=(
            '**Available formats**\n`!pv formats`\n\n'
            '**Challenge a trainer**\n`!pv challenge @user random`\n'
            '`!pv challenge @user 1v1 <your Pokémon box ID>`\n\n'
            '**Respond to a challenge**\nUse the **Accept** or **Decline** buttons on the invitation. For 1v1, Accept opens a private Pokémon picker.\n`!pv cancel [challenge ID]` cancels a pending challenge.\n`!pv forfeit` surrenders an active battle.\n`!pv history [@user]` shows recent completed matches.\n`!pv resetmatch @user` (bot owner; moderators can confirm-reset matches inactive for 6+ hours).\n\n'
            'Random Battle selects six different eligible species from each trainer’s own collection. '
            '1v1 uses one Pokémon selected by each trainer. Normal and shiny Pokémon are allowed; Radiant and unclaimed Pokémon are excluded.'
        ))
        await ctx.send(embed=e)

    @pv.command(name='formats')
    async def formats_command(self, ctx):
        e = discord.Embed(title='PokéVanta Showdown Formats', color=discord.Color.blurple())
        e.add_field(name='🎲 Random Battle', value='Six Pokémon randomly selected from each player’s eligible collection. Each team uses Pokémon from across Generations 1–9.', inline=False)
        e.add_field(name='⚔️ 1v1', value='Each player selects one Pokémon from their own collection. Standard Gen 9 Showdown battle mechanics.', inline=False)
        await ctx.send(embed=e)

    @pv.command(name='challenge')
    async def challenge(self, ctx, opponent: discord.Member, mode: str, pokemon_box_id: int = None):
        if opponent.bot or opponent.id == ctx.author.id:
            return await ctx.send('Choose another human trainer to challenge.')
        mode = mode.lower().strip()
        if mode not in ('random', '1v1', '1vone', 'onevone'):
            return await ctx.send('Choose `random` or `1v1`.')
        mode = 'random' if mode == 'random' else '1v1'
        conflict = self._active_battle_conflict(user_ids=(ctx.author.id, opponent.id))
        if conflict:
            return await ctx.send('❌ One of these trainers is already in an active Pokémon Showdown match.')
        conflict = self._active_battle_conflict(channel_id=ctx.channel.id)
        if conflict:
            return await ctx.send('❌ This channel already has an active Pokémon Showdown match. Finish it before creating another here.')
        chosen = None
        if mode == '1v1':
            if pokemon_box_id is None:
                return await ctx.send('For 1v1, include your Pokémon box ID: `!pv challenge @user 1v1 <box ID>`.')
            chosen = self._get_box_pokemon(ctx.author.id, pokemon_box_id)
            if not chosen:
                return await ctx.send('That box ID is not an eligible Pokémon in your collection. Radiant and unclaimed Pokémon cannot be used.')
        with _db() as c:
            cols = {r[1] for r in c.execute('PRAGMA table_info(pv_showdown_challenges)').fetchall()}
            values = {
                'guild_id': ctx.guild.id if ctx.guild else 0, 'channel_id': ctx.channel.id,
                'challenger_id': ctx.author.id, 'opponent_id': opponent.id, 'mode': mode,
                'challenger_instance_id': chosen['instance_id'] if chosen else None,
                'status': 'pending', 'created_at': int(time.time()),
            }
            # Stage-1 databases had required team-slot columns. Populate them for
            # compatibility while the new modes no longer use imported team slots.
            if 'format_id' in cols: values['format_id'] = mode
            if 'challenger_slot' in cols: values['challenger_slot'] = 0
            if 'opponent_slot' in cols: values['opponent_slot'] = 0
            insert_cols = [name for name in values if name in cols]
            placeholders = ','.join('?' for _ in insert_cols)
            cur = c.execute(f"INSERT INTO pv_showdown_challenges({','.join(insert_cols)}) VALUES({placeholders})",
                            tuple(values[name] for name in insert_cols))
            challenge_id = cur.lastrowid
        mode_text = 'Random Battle · six owned Pokémon each' if mode == 'random' else f"1v1 · your selected Pokémon: **{chosen['name']}**"
        challenge = {
            'challenge_id': challenge_id,
            'guild_id': ctx.guild.id if ctx.guild else 0,
            'challenger_id': ctx.author.id,
            'opponent_id': opponent.id,
            'mode': mode,
            'channel_id': ctx.channel.id,
        }
        embed = discord.Embed(title='PokéVanta Showdown Challenge', color=discord.Color.blurple(), description=(
            f'{ctx.author.mention} challenged {opponent.mention}.\n**Mode:** {mode_text}\n\n'
            'Only the invited trainer can accept or decline using the buttons below.'
        ))
        embed.set_footer(text=f'Challenge ID: {challenge_id} · Expires in 15 minutes')
        await ctx.send(embed=embed, view=_ChallengeView(self, challenge))

    @pv.command(name='accept')
    async def accept(self, ctx, challenge_id: int, pokemon_box_id: int = None):
        with _db() as c:
            row = c.execute('SELECT * FROM pv_showdown_challenges WHERE challenge_id=? AND status=?', (challenge_id, 'pending')).fetchone()
        if not row:
            return await ctx.send('That challenge is not pending or has expired.')
        challenge = dict(row)
        if int(challenge['opponent_id']) != ctx.author.id:
            return await ctx.send('Only the challenged trainer can accept this challenge.')
        if int(challenge['guild_id']) != (ctx.guild.id if ctx.guild else 0):
            return await ctx.send('This challenge belongs to a different server.')
        if challenge['mode'] == '1v1':
            if pokemon_box_id is None:
                return await ctx.send(f'Choose your Pokémon: `!pv accept {challenge_id} <your Pokémon box ID>`.')
            selected = self._get_box_pokemon(ctx.author.id, pokemon_box_id)
            if not selected:
                return await ctx.send('That box ID is not an eligible Pokémon in your collection. Radiant and unclaimed Pokémon cannot be used.')
        try:
            await self._start_battle(challenge, pokemon_box_id)
        except Exception as exc:
            await ctx.send(f'❌ Could not start the battle: {str(exc)[:1200]}')
            return
        await ctx.send('⚔️ Challenge accepted! Your Pokémon Showdown battle has started.')

    @pv.command(name='decline')
    async def decline(self, ctx, challenge_id: int):
        with _db() as c:
            row = c.execute('SELECT opponent_id,status FROM pv_showdown_challenges WHERE challenge_id=?', (challenge_id,)).fetchone()
            if not row or int(row['opponent_id']) != ctx.author.id or row['status'] != 'pending':
                return await ctx.send('That pending challenge does not belong to you.')
            c.execute('UPDATE pv_showdown_challenges SET status=? WHERE challenge_id=?', ('declined', challenge_id))
        await ctx.send('Challenge declined.')

    @pv.command(name='cancel', aliases=['cancelchallenge', 'cancel-challenge'])
    async def cancel_challenge(self, ctx, challenge_id: int = None):
        """Cancel a pending challenge you sent or received: !pv cancel [challenge ID]."""
        with _db() as c:
            if challenge_id is None:
                row = c.execute('''SELECT challenge_id,challenger_id,opponent_id FROM pv_showdown_challenges
                    WHERE status='pending' AND guild_id=? AND (challenger_id=? OR opponent_id=?)
                    ORDER BY created_at DESC LIMIT 1''',
                    (ctx.guild.id if ctx.guild else 0, ctx.author.id, ctx.author.id)).fetchone()
            else:
                row = c.execute('''SELECT challenge_id,challenger_id,opponent_id FROM pv_showdown_challenges
                    WHERE challenge_id=? AND status='pending' AND guild_id=?
                    AND (challenger_id=? OR opponent_id=?)''',
                    (challenge_id, ctx.guild.id if ctx.guild else 0, ctx.author.id, ctx.author.id)).fetchone()
            if not row:
                return await ctx.send('You do not have a pending challenge to cancel. If a battle has already started, use `!pv forfeit` to surrender.')
            c.execute("UPDATE pv_showdown_challenges SET status='cancelled' WHERE challenge_id=? AND status='pending'",
                      (int(row['challenge_id']),))
        await ctx.send(f"🛑 Challenge **#{row['challenge_id']}** cancelled. The invitation can no longer be accepted.")

    @pv.command(name='history', aliases=['matchhistory', 'matches'])
    async def match_history(self, ctx, member: discord.Member = None, limit: int = 10):
        """Show a trainer's recent completed Showdown matches in this server."""
        if ctx.guild is None:
            return await ctx.send('Use this command inside your server.')
        target = member or ctx.author
        limit = max(1, min(int(limit), 15))
        with _db() as c:
            rows = c.execute('''SELECT battle_id,p1_user_id,p2_user_id,p1_name,p2_name,mode,
                status,created_at,ended_at,result,winner_user_id
                FROM pv_showdown_battles
                WHERE guild_id=? AND status='finished'
                  AND COALESCE(result,'') != 'Administratively cleared as a stale match'
                  AND (p1_user_id=? OR p2_user_id=?)
                ORDER BY COALESCE(ended_at,created_at) DESC LIMIT ?''',
                (ctx.guild.id, target.id, target.id, limit)).fetchall()
        if not rows:
            return await ctx.send(f'📜 No completed PokéVanta matches found for {target.mention} yet.')
        embed = discord.Embed(title=f'📜 Match History · {target.display_name}',
                              color=discord.Color.blurple(),
                              description=f'Latest {len(rows)} completed match(es) in this server.')
        wins = losses = draws = 0
        for row in rows:
            is_p1 = int(row['p1_user_id']) == target.id
            opponent_id = int(row['p2_user_id'] if is_p1 else row['p1_user_id'])
            opponent_name = row['p2_name'] if is_p1 else row['p1_name']
            opponent = ctx.guild.get_member(opponent_id)
            opponent_label = opponent.mention if opponent else (opponent_name or f'User {opponent_id}')
            winner_id = row['winner_user_id']
            if winner_id is not None:
                if int(winner_id) == target.id:
                    outcome = '🏆 **VICTORY**'; wins += 1
                else:
                    outcome = '💔 **DEFEAT**'; losses += 1
            elif 'tie' in str(row['result'] or '').lower():
                outcome = '🤝 **DRAW**'; draws += 1
            else:
                outcome = '⚪ **COMPLETED** · winner not available'
            mode_label = 'Random Battle' if row['mode'] == 'random' else '1v1' if row['mode'] == '1v1' else str(row['mode']).upper()
            ended = int(row['ended_at'] or row['created_at'])
            embed.add_field(name=f'{outcome} · {mode_label}',
                            value=f'Opponent: {opponent_label}\nEnded: <t:{ended}:R> · ID `{str(row["battle_id"])[:8]}`',
                            inline=False)
        embed.set_footer(text=f'Record in displayed matches: {wins}W · {losses}L · {draws}D')
        await ctx.send(embed=embed)

    @pv.command(name='resetmatch', aliases=['clearstuck', 'unstuck'])
    @commands.guild_only()
    async def reset_stuck_match(self, ctx, member: discord.Member = None):
        """Bot owner can force-clear; moderators can confirm-clear only 6h+ stale records."""
        target = member or ctx.author
        is_owner = await self.bot.is_owner(ctx.author)
        is_moderator = ctx.author.guild_permissions.manage_guild
        if not is_owner and not is_moderator:
            return await ctx.send('❌ You need **Manage Server** permission to request a stale-match reset. Only the bot owner can force-reset an active match.')

        now = int(time.time())
        stale_before = now - (6 * 60 * 60)
        with _db() as c:
            if is_owner:
                active_rows = c.execute(
                    "SELECT battle_id,created_at FROM pv_showdown_battles WHERE guild_id=? AND status='active' AND (p1_user_id=? OR p2_user_id=?)",
                    (ctx.guild.id, target.id, target.id)
                ).fetchall()
            else:
                active_rows = c.execute(
                    "SELECT battle_id,created_at FROM pv_showdown_battles WHERE guild_id=? AND status='active' AND created_at<=? AND (p1_user_id=? OR p2_user_id=?)",
                    (ctx.guild.id, stale_before, target.id, target.id)
                ).fetchall()

        if not active_rows:
            if is_owner:
                with _db() as c:
                    c.execute("UPDATE pv_showdown_challenges SET status='cancelled' WHERE guild_id=? AND status='pending' AND (challenger_id=? OR opponent_id=?)",
                              (ctx.guild.id, target.id, target.id))
                return await ctx.send(f'No active battle record was found for {target.mention}. Any pending challenges for them were cancelled.')
            with _db() as c:
                all_active = c.execute(
                    "SELECT created_at FROM pv_showdown_battles WHERE guild_id=? AND status='active' AND (p1_user_id=? OR p2_user_id=?)",
                    (ctx.guild.id, target.id, target.id)
                ).fetchall()
            if all_active:
                return await ctx.send(f'🛡️ {target.mention} has an active match record, but it is **less than 6 hours old**. Moderators cannot reset it. Ask the bot owner if it is genuinely stuck.')
            return await ctx.send(f'No active match lock was found for {target.mention}.')

        if not is_owner:
            oldest = min(int(row['created_at']) for row in active_rows)
            age_hours = (now - oldest) / 3600
            prompt = await ctx.send(
                f'⚠️ **Stale-match reset confirmation**\n'
                f'Found {len(active_rows)} active record(s) for {target.mention}, all at least 6 hours old (oldest: {age_hours:.1f} hours).\n'
                f'This only clears the database matchmaking lock; it does **not** stop a live Showdown battle.\n'
                f'Type `CONFIRM` within 30 seconds to proceed. Any other response or timeout cancels.'
            )
            def check(message):
                return message.author.id == ctx.author.id and message.channel.id == ctx.channel.id
            try:
                reply = await self.bot.wait_for('message', timeout=30.0, check=check)
            except asyncio.TimeoutError:
                return await ctx.send('⌛ Reset cancelled; no match records were changed.')
            if reply.content.strip().upper() != 'CONFIRM':
                return await ctx.send('Reset cancelled; no match records were changed.')

        battle_ids = [str(row['battle_id']) for row in active_rows]
        with _db() as c:
            marks = ','.join('?' for _ in battle_ids)
            if is_owner:
                c.execute(
                    f"UPDATE pv_showdown_battles SET status='finished',ended_at=?,result=? WHERE guild_id=? AND battle_id IN ({marks}) AND status='active'",
                    (now, 'Administratively cleared as a stale match', ctx.guild.id, *battle_ids)
                )
                c.execute("UPDATE pv_showdown_challenges SET status='cancelled' WHERE guild_id=? AND status='pending' AND (challenger_id=? OR opponent_id=?)",
                          (ctx.guild.id, target.id, target.id))
            else:
                c.execute(
                    f"UPDATE pv_showdown_battles SET status='finished',ended_at=?,result=? WHERE guild_id=? AND battle_id IN ({marks}) AND status='active' AND created_at<=?",
                    (now, 'Administratively cleared as a stale match', ctx.guild.id, *battle_ids, stale_before)
                )
        if is_owner:
            await ctx.send(f'🧹 Bot-owner reset: cleared **{len(battle_ids)}** active battle record(s) for {target.mention} and cancelled their pending challenges. This does not stop a live Node/Showdown battle.')
        else:
            await ctx.send(f'🧹 Confirmed stale reset: cleared **{len(battle_ids)}** battle record(s) for {target.mention}. Pending challenges and Pokémon/inventory were not changed.')

    @pv.command(name='forfeit', aliases=['surrender'])
    async def forfeit(self, ctx):
        """Forfeit your currently active battle."""
        battle = self._active_battle_conflict(user_ids=(ctx.author.id,))
        if not battle:
            return await ctx.send('You are not in an active Pokémon Showdown battle.')
        try:
            await self._surrender(str(battle['battle_id']), ctx.author.id)
        except Exception as exc:
            return await ctx.send(f'❌ Could not end the battle: {str(exc)[:700]}')
        await ctx.send('🏳️ You forfeited the battle. The result has been recorded.')

    async def _submit_choice(self, battle_id, user_id, side, choice):
        record = self._battle_record(battle_id)
        if not record or record['status'] != 'active':
            raise RuntimeError('This battle is no longer active.')
        expected = int(record['p1_user_id']) if side == 'p1' else int(record['p2_user_id'])
        if int(user_id) != expected:
            raise RuntimeError('You cannot submit a choice for the other trainer.')
        lock = self._choice_locks.setdefault((battle_id, side), asyncio.Lock())
        async with lock:
            # Re-check the live Showdown request inside the lock so opening two
            # private menus cannot submit two actions for the same turn.
            current = await self._request('GET', f'/v1/battles/{battle_id}?side={side}')
            if current.get('finished'):
                await self._finish_battle(battle_id, current)
                raise RuntimeError('This battle has already finished.')
            current_request = _parse_request(current.get('request') or current.get('privateMessages') or current.get('privateLog'))
            if not current_request or current_request.get('wait'):
                raise RuntimeError('It is not your turn, or your previous choice has already been submitted.')
            await self._request('POST', f'/v1/battles/{battle_id}/choice', {'side': side, 'choice': choice})
            # Showdown resolves choices asynchronously. Poll for its next request
            # instead of reading the stream before the reader has processed it.
            snapshot = None
            for _ in range(20):
                await asyncio.sleep(0.12)
                snapshot = await self._request('GET', f'/v1/battles/{battle_id}?side={side}')
                next_request = _parse_request(snapshot.get('request') or snapshot.get('privateMessages'))
                if snapshot.get('finished') or (next_request and not next_request.get('wait')):
                    break
        if snapshot and snapshot.get('finished'):
            await self._finish_battle(battle_id, snapshot)
        await self._refresh_battle_message(record, snapshot or current)

    async def _surrender(self, battle_id, user_id):
        record = self._battle_record(battle_id)
        if not record or record['status'] != 'active':
            raise RuntimeError('This battle is no longer active.')
        side = 'p1' if int(record['p1_user_id']) == int(user_id) else 'p2' if int(record['p2_user_id']) == int(user_id) else None
        if not side:
            raise RuntimeError('You are not a player in this battle.')

        # Send the forfeit once. The simulator may need a moment to process the
        # command and publish the shared |win| line to both player snapshots.
        accepted = await self._request('POST', f'/v1/battles/{battle_id}/forfeit', {'side': side})
        snapshot = accepted if isinstance(accepted, dict) else None
        winner_seen = False
        for attempt in range(80):  # up to 12 seconds; avoid false failures on hosted latency
            if attempt:
                await asyncio.sleep(0.15)
            states = await asyncio.gather(
                self._request('GET', f'/v1/battles/{battle_id}?side=p1'),
                self._request('GET', f'/v1/battles/{battle_id}?side=p2'),
                return_exceptions=True,
            )
            valid = [state for state in states if isinstance(state, dict)]
            # Prefer a finished snapshot, otherwise retain the snapshot with the
            # newest/shared public log. Some API deployments expose finished on
            # only one side's response.
            finished_state = next((state for state in valid if state.get('finished')), None)
            if finished_state:
                snapshot = finished_state
                break
            for state in valid:
                log = state.get('publicLog') or []
                if log:
                    snapshot = state
                if any('|win|' in str(chunk) or '|tie|' in str(chunk) for chunk in log):
                    winner_seen = True
                    snapshot = state
            if winner_seen:
                break
        if not snapshot or not (snapshot.get('finished') or winner_seen):
            detail = accepted.get('message') or accepted.get('status') or accepted.get('error') if isinstance(accepted, dict) else None
            raise RuntimeError('The Showdown server accepted the surrender request but has not published the match result yet.' + (f' Server response: {str(detail)[:250]}' if detail else ' Check that the Showdown engine supports its /forfeit endpoint.'))

        # If the engine has published the winner log but omitted its boolean
        # finished flag, normalize it for the existing finish/update pipeline.
        snapshot['finished'] = True
        await self._finish_battle(battle_id, snapshot)
        await self._refresh_battle_message(record, snapshot)

    async def _refresh_battle_message(self, record, snapshot):
        channel = self.bot.get_channel(int(record['channel_id']))
        if not channel or not record.get('message_id'):
            return
        try:
            message = await channel.fetch_message(int(record['message_id']))
            # Public logs are shared; either side snapshot carries the same log.
            # Refresh both side requests to avoid stale per-player turn state.
            if not snapshot.get('finished'):
                p1_state, p2_state = await asyncio.gather(
                    self._request('GET', f'/v1/battles/{record["battle_id"]}?side=p1'),
                    self._request('GET', f'/v1/battles/{record["battle_id"]}?side=p2')
                )
                snapshot = p1_state if p1_state.get('publicLog') else snapshot
                snapshot['privateMessagesBySide'] = {
                    'p1': p1_state.get('request'), 'p2': p2_state.get('request')
                }
            embed = self._battle_embed(record, snapshot)
            art = await self._battle_art(record, snapshot)
            if art:
                embed.set_image(url='attachment://pokevanta-battle.png')
                await message.edit(embed=embed, attachments=[art], view=None if snapshot.get('finished') else _BattleView(self, record['battle_id']))
            else:
                await message.edit(embed=embed, view=None if snapshot.get('finished') else _BattleView(self, record['battle_id']))
        except Exception as exc:
            print(f'[SHOWDOWN] Could not update battle message {record["battle_id"]}: {exc}')

    async def _battle_art(self, record, snapshot):
        if Image is None:
            print('[SHOWDOWN][GRAPHICS] Cannot render battle image: Pillow is missing. Install Pillow>=10.0.0 in bot-hosting.net dependencies.')
            return None
        active, hp = _active_battle_sides(snapshot.get('publicLog'))
        p1_name, p2_name = active.get('p1'), active.get('p2')
        if not p1_name and not p2_name:
            print(f'[SHOWDOWN][GRAPHICS] No active Pokémon found in public battle log for {record.get("battle_id")}.')
            return None
        try:
            async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=7), headers={'User-Agent': 'PokéVanta Showdown/1.0'}) as session:
                p1_data, p2_data = await asyncio.gather(
                    _download_sprite(session, p1_name, back=True) if p1_name else asyncio.sleep(0, result=None),
                    _download_sprite(session, p2_name, back=False) if p2_name else asyncio.sleep(0, result=None)
                )
            if not p1_data and not p2_data:
                print(f'[SHOWDOWN][GRAPHICS] Sprite downloads failed for active Pokémon: {p1_name!r} vs {p2_name!r}.')
                return None
            p1_user = self.bot.get_user(int(record['p1_user_id']))
            p2_user = self.bot.get_user(int(record['p2_user_id']))
            users = (str(p1_user) if p1_user else 'Player 1', str(p2_user) if p2_user else 'Player 2')
            turn = 0
            public_log = snapshot.get('publicLog') or []
            if isinstance(public_log, dict):
                public_log = public_log.get('log') or public_log.get('publicLog') or []
            if isinstance(public_log, str):
                public_log = [public_log]
            for chunk in public_log:
                for line in str(chunk).splitlines():
                    parts=line.split('|')
                    if len(parts)>2 and parts[1]=='turn':
                        try: turn=int(parts[2])
                        except ValueError: pass
            statuses = _battle_statuses(snapshot.get('publicLog'))
            _, feed_events = _battle_turn_events(snapshot.get('publicLog'), limit=3)
            return _make_battle_image(p1_data,p2_data,p1_name,p2_name,hp,users,turn,statuses,feed_events)
        except Exception as exc:
            print(f'[SHOWDOWN] Battle artwork render failed: {exc}')
            return None

    def _battle_embed(self, record, snapshot):
        mode_name = 'Random Battle · 6 Pokémon each' if record['mode'] == 'random' else '1v1 · one Pokémon each'
        finished = bool(snapshot.get('finished'))
        active, hp = _active_battle_sides(snapshot.get('publicLog'))
        statuses = _battle_statuses(snapshot.get('publicLog'))
        title = '🏆 PokéVanta Showdown · Battle Complete' if finished else '⚔️ PokéVanta Showdown'
        embed = discord.Embed(title=title, color=discord.Color.green() if finished else discord.Color.dark_teal())
        embed.description = f'**{mode_name}** · ' + ('Battle complete' if finished else 'Live battle')
        recent_log = _format_log(snapshot.get('publicLog'))[-850:]
        embed.add_field(name='Live turn · moves & effects', value=recent_log[:1024], inline=False)
        # Showdown's animated battle sprites make the shared Discord battle card
        # visual instead of a wall of text. One sprite is shown on each side.
        p1_name, p2_name = active.get('p1'), active.get('p2')
        p1_user = self.bot.get_user(int(record['p1_user_id']))
        p2_user = self.bot.get_user(int(record['p2_user_id']))
        p1_label = str(p1_user) if p1_user else f'Trainer {record["p1_user_id"]}'
        p2_label = str(p2_user) if p2_user else f'Trainer {record["p2_user_id"]}'
        if p1_name:
            p1_status = f' · **{_status_label(statuses.get("p1"))}**' if statuses.get('p1') else ''
            embed.add_field(name=f'🔵 {p1_label} · {p1_name}', value=f'HP: `{hp.get("p1") or "—"}`{p1_status}', inline=True)
        if p2_name:
            p2_status = f' · **{_status_label(statuses.get("p2"))}**' if statuses.get('p2') else ''
            embed.add_field(name=f'🔴 {p2_label} · {p2_name}', value=f'HP: `{hp.get("p2") or "—"}`{p2_status}', inline=True)
        if finished:
            result = str(snapshot.get('result') or 'Battle ended')
            winner = None
            for chunk in snapshot.get('publicLog') or []:
                for line in str(chunk).splitlines():
                    parts = line.split('|')
                    if len(parts) > 2 and parts[1] == 'win':
                        winner = parts[2]
            if winner:
                result = f'🏆 **{winner} wins!**'
            embed.add_field(name='🏁 Final result', value=result[:1000], inline=False)
            embed.set_footer(text=f'Battle ID: {record["battle_id"]} · Match concluded')
        else:
            embed.set_footer(text=f'Battle ID: {record["battle_id"]} · Choose Move, Switch Pokémon, or Surrender.')
        return embed

    async def _finish_battle(self, battle_id, snapshot):
        result = str(snapshot.get('result') or '')
        record = self._battle_record(battle_id)
        if not record or record['status'] != 'active':
            return
        winner_name = None
        for chunk in snapshot.get('publicLog') or []:
            for line in str(chunk).splitlines():
                parts = line.split('|')
                if len(parts) > 2 and parts[1] == 'win':
                    winner_name = parts[2]
        # Resolve the winner against the exact Showdown names stored at match start.
        winner_id = None
        if winner_name:
            if _norm(winner_name) in {_norm(record.get('p1_name')), _norm(record['p1_user_id'])}:
                winner_id = int(record['p1_user_id'])
            elif _norm(winner_name) in {_norm(record.get('p2_name')), _norm(record['p2_user_id'])}:
                winner_id = int(record['p2_user_id'])
            else:
                for uid in (int(record['p1_user_id']), int(record['p2_user_id'])):
                    member = self.bot.get_user(uid)
                    if member and _norm(str(member)) == _norm(winner_name):
                        winner_id = uid
                        break
        with _db() as c:
            changed = c.execute(
                "UPDATE pv_showdown_battles SET status='finished',ended_at=?,result=?,winner_user_id=? WHERE battle_id=? AND status='active'",
                (int(time.time()), result[:1000], winner_id, battle_id)
            ).rowcount
        if not changed:
            return
        # Give each trainer a private, unambiguous Victory/Defeat result.
        for uid in (int(record['p1_user_id']), int(record['p2_user_id'])):
            try:
                user = self.bot.get_user(uid) or await self.bot.fetch_user(uid)
                won = winner_id == uid
                heading = '🏆 VICTORY!' if won else '💔 DEFEAT'
                await user.send(f'{heading}\nYour PokéVanta Showdown match has ended.\n{winner_name + " won." if winner_name else "The match ended."}')
            except Exception:
                pass


async def setup(bot):
    await bot.add_cog(ShowdownCompetitive(bot))
