# ba_meta require api 9
# bsm-plugin: bsm_shop 1.2.0 
"""BSM Shop: BSM items (zone styles and colours, skins, effects) for BSM euros, the daily reward, and TRY
(5 minutes on the BSM Try server, nothing is charged).

Settings > Advanced > Plugins > BSM Shop > Settings, or the game's store button. Buying in the game uses BSM € only;
real-money payments stay on bs.bsm.best.

GENERATED FILE: built by tools/build.py from common/ + plugins/. Edit the sources, not this file.
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import secrets
import shutil
import stat
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
import uuid
from dataclasses import dataclass, field
from typing import Any, Callable

import _babase
import babase
import bascenev1 as bs
import bauiv1 as bui
from bauiv1lib.confirm import ConfirmWindow


# ==================================================================================================
# common/meta.py: Constants shared by all BSM plugins. Pure Python: no game imports.
# ==================================================================================================
# The BSM site. Every network call of every BSM plugin goes to this origin only.
SITE = 'https://bs.bsm.best'

# Site's Ed25519 public key (32 bytes, hex): the same key the old "BSM Mod" trusted.
BSM_PUBKEY_HEX = '599fa2bc2d04cffa6bd8c64fd93064d5edaeeb960bd3b7b39b36e02554f4e892'

# Shared folder of all BSM plugins, under the game's config directory.
SHARED_DIRNAME = 'bsm'

# The old monolithic plugin ("BSM Mod"): its data folder, module and plugin class path.
OLD_DIRNAME = 'bsm_plugin'
OLD_MODULE = 'bsm_plugin'
OLD_CLASS_PATH = 'bsm_plugin.BsmPlugin'

# Per-plugin signed version / update endpoint:  <SITE>/api/plugin/version/?id=<plugin id>
VERSION_API_PATH = '/api/plugin/version/'
# BSM account link (plugin token), same endpoints the old plugin used.
TOKEN_API_PATH = '/api/plugin/token/'
AUTOLINK_API_PATH = '/api/plugin/auto-link/'
REVOKE_API_PATH = '/api/plugin/revoke/'
ME_API_PATH = '/api/plugin/me/'

# BSM game servers. The live list comes from <SITE>/api/plugin/servers/ (public); these are only the fallback
# used when the site cannot be reached.
BSM_GAME_HOST = '57.131.133.19'
BSM_TRY_SERVER = (BSM_GAME_HOST, 43227)        # BSM Try: try shop items, nothing is charged
BSM_SERVERS_FALLBACK = (
    # mode, title, host, port
    ('3v3', 'BSM | Soccer 3v3', BSM_GAME_HOST, 43221),
    ('4v4', 'BSM | Soccer 4v4', BSM_GAME_HOST, 43211),
    ('volleyball', 'BSM | Volleyball', BSM_GAME_HOST, 43231),
    ('basketball', 'BSM | Basketball', BSM_GAME_HOST, 43229),
    ('try', 'BSM | Try', BSM_GAME_HOST, 43227),
    ('br_43221', 'BSM | Futbol 3v3 (Suda)', '216.238.118.183', 43221),
)
SERVERS_API_PATH = '/api/plugin/servers/'
# Live rooms the site list does not name yet: shown anyway, until the site names them (then the site's word counts).
BSM_EXTRA_MODES = ('volleyball', 'basketball')
# The server's own lines meant for plugins only ("BSM: " + U+2063 + "BSM..."): never shown to the player.
PLUGIN_LINE_PREFIX = 'BSM: \u2063BSM'

# The seven plugins of the family (id -> display name).
BSM_FAMILY = {
    'bsm_switcher': 'BSM Switcher',
    'bsm_resources': 'BSM Resources',
    'bsm_shop': 'BSM Shop',
    'bsm_chat': 'BSM Chat',
    'bsm_servers': 'BSM Servers',
    'bsm_replays': 'BSM Replays',
    'bsm_plugins': 'BSM Plugins',
}

# Windows restart helper (run hidden by common.game.restart_game): waits until the game process has exited,
# then starts the same exe with the same arguments. Everything comes in through environment variables, so
# nothing is ever pasted into the command text. Kept here (pure) so the unit tests can run it.
RESTART_PS = ('Wait-Process -Id ([int]$env:BSM_RESTART_PID) -Timeout 40 -ErrorAction SilentlyContinue; '
              'Start-Sleep -Milliseconds 700; '
              'if ($env:BSM_RESTART_ARGS) { Start-Process -FilePath $env:BSM_RESTART_EXE '
              '-ArgumentList $env:BSM_RESTART_ARGS -WorkingDirectory $env:BSM_RESTART_CWD } '
              'else { Start-Process -FilePath $env:BSM_RESTART_EXE -WorkingDirectory $env:BSM_RESTART_CWD }')


def parse_version(value) -> tuple:
    """'1.4.6' -> (1, 4, 6). Anything without digits -> ()."""
    return tuple(int(x) for x in re.findall(r'\d+', str(value))[:4])


def version_newer(candidate, current) -> bool:
    """True when candidate is a strictly newer version than current."""
    a, b = parse_version(candidate), parse_version(current)
    if not a:
        return False
    n = max(len(a), len(b))
    return a + (0,) * (n - len(a)) > b + (0,) * (n - len(b))


# ==================================================================================================
# common/ed25519.py: Ed25519 signature check, pure Python (RFC 8032, verify only). The game ships no crypto library.
# ==================================================================================================
_EP = 2 ** 255 - 19
_EL = 2 ** 252 + 27742317777372353535851937790883648493
_ED = -121665 * pow(121666, _EP - 2, _EP) % _EP
_EI = pow(2, (_EP - 1) // 4, _EP)


def _e_add(p1, p2):
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = (y1 - x1) * (y2 - x2) % _EP
    b = (y1 + x1) * (y2 + x2) % _EP
    c = t1 * 2 * _ED * t2 % _EP
    d = z1 * 2 * z2 % _EP
    e, f, g, h = b - a, d - c, d + c, b + a
    return e * f % _EP, g * h % _EP, f * g % _EP, e * h % _EP


def _e_mul(k: int, pt):
    q = (0, 1, 1, 0)
    while k > 0:
        if k & 1:
            q = _e_add(q, pt)
        pt = _e_add(pt, pt)
        k >>= 1
    return q


def _e_decode(b: bytes):
    y = int.from_bytes(b, 'little')
    sign = y >> 255
    y &= (1 << 255) - 1
    if y >= _EP:
        return None
    x2 = (y * y - 1) * pow(_ED * y * y + 1, _EP - 2, _EP) % _EP
    if x2 == 0:
        if sign:
            return None
        x = 0
    else:
        x = pow(x2, (_EP + 3) // 8, _EP)
        if (x * x - x2) % _EP:
            x = x * _EI % _EP
        if (x * x - x2) % _EP:
            return None
        if (x & 1) != sign:
            x = _EP - x
    return x, y, 1, x * y % _EP


_EG = _e_decode(bytes.fromhex('5866666666666666666666666666666666666666666666666666666666666666'))


def ed25519_verify(pub: bytes, msg: bytes, sig: bytes) -> bool:
    """True when sig is a valid Ed25519 signature of msg under the 32-byte public key pub."""
    if len(pub) != 32 or len(sig) != 64:
        return False
    a, r = _e_decode(pub), _e_decode(sig[:32])
    if a is None or r is None:
        return False
    s_ = int.from_bytes(sig[32:], 'little')
    if s_ >= _EL:
        return False
    h = int.from_bytes(hashlib.sha512(sig[:32] + pub + msg).digest(), 'little') % _EL
    lhs = _e_mul(s_, _EG)
    rhs = _e_add(r, _e_mul(h, a))
    return (lhs[0] * rhs[2] - rhs[0] * lhs[2]) % _EP == 0 and (lhs[1] * rhs[2] - rhs[1] * lhs[2]) % _EP == 0


def verify_b64(pubkey_hex: str, msg: bytes, sig_b64: str) -> bool:
    """ed25519_verify with a hex public key and a base64 signature. False on any malformed input."""
    if not pubkey_hex:
        return False
    try:
        pub = bytes.fromhex(pubkey_hex)
        sig = base64.b64decode(str(sig_b64 or ''), validate=True)
    except Exception:
        return False
    return ed25519_verify(pub, msg, sig)


# ==================================================================================================
# common/storage.py: Files on disk: atomic writes, JSON helpers, and the protected store for secrets. Pure Python: no game imports.
# ==================================================================================================
_MAGIC_DPAPI = b'BSM1D\n'
_MAGIC_PRIVATE = b'BSM1P\n'
_DPAPI_ENTROPY = b'BSM plugins secret store v1'

# reasons a SecretStore can be 'none' (English UI strings; translated in i18n)
REASON_NO_DPAPI = 'Windows encryption (DPAPI) is not available on this PC.'
REASON_SHARED_STORAGE = 'The game keeps its settings on shared storage on this device, where other apps could read them.'
REASON_UNKNOWN_LOCATION = 'The game folder on this device could not be confirmed as private.'
REASON_PERMISSIONS = 'The storage folder on this device cannot be made private.'
REASON_PLATFORM = 'This feature works on Windows and Android only.'


def ensure_dir(path: str) -> bool:
    try:
        os.makedirs(path, exist_ok=True)
        return True
    except OSError:
        return False


def atomic_write_bytes(path: str, data: bytes, private: bool = False) -> None:
    """Write through a temp file + os.replace, so a crash never leaves a half-written file."""
    ensure_dir(os.path.dirname(path))
    tmp = path + '.tmp'
    if private:
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        try:
            with os.fdopen(fd, 'wb') as f:
                f.write(data)
        except Exception:
            try:
                os.remove(tmp)
            except OSError:
                pass
            raise
    else:
        with open(tmp, 'wb') as f:
            f.write(data)
    os.replace(tmp, path)


def read_json(path: str, default=None):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def write_json(path: str, obj) -> bool:
    try:
        atomic_write_bytes(path, json.dumps(obj, ensure_ascii=False, indent=1).encode('utf-8'))
        return True
    except OSError:
        return False


def remove_file(path: str) -> bool:
    try:
        os.remove(path)
        return True
    except OSError:
        return False


# ----------------------------------------------------------------------------------- Windows DPAPI
_DPAPI_API: dict = {}


def _dpapi_api() -> dict:
    """ctypes pieces for DPAPI, made once and kept (the game warns about objects that pile up as garbage)."""
    if not _DPAPI_API:
        import ctypes
        from ctypes import wintypes

        class DataBlob(ctypes.Structure):
            _fields_ = [('cbData', wintypes.DWORD), ('pbData', ctypes.POINTER(ctypes.c_char))]

        kernel32 = ctypes.windll.kernel32
        kernel32.LocalFree.argtypes = [ctypes.c_void_p]
        _DPAPI_API.update(ctypes=ctypes, blob=DataBlob, crypt32=ctypes.windll.crypt32, kernel32=kernel32)
    return _DPAPI_API


def dpapi(data: bytes, protect: bool, entropy: bytes | None = None) -> bytes | None:
    """CryptProtectData / CryptUnprotectData for the current Windows user. None when it fails or off Windows."""
    if os.name != 'nt':
        return None
    try:
        api = _dpapi_api()
        ctypes, blob_type = api['ctypes'], api['blob']
        char_p = ctypes.POINTER(ctypes.c_char)
        inb = blob_type(len(data), ctypes.cast(ctypes.c_char_p(data), char_p))
        ent_ref = None
        if entropy:
            ent = blob_type(len(entropy), ctypes.cast(ctypes.c_char_p(entropy), char_p))
            ent_ref = ctypes.byref(ent)
        out = blob_type()
        fn = api['crypt32'].CryptProtectData if protect else api['crypt32'].CryptUnprotectData
        if not fn(ctypes.byref(inb), None, ent_ref, None, None, 0x1, ctypes.byref(out)):   # 0x1 = no UI
            return None
        try:
            return ctypes.string_at(out.pbData, out.cbData)
        finally:
            api['kernel32'].LocalFree(ctypes.cast(out.pbData, ctypes.c_void_p))
    except Exception:
        return None


def dpapi_available() -> bool:
    blob = dpapi(b'probe', True, _DPAPI_ENTROPY)
    return blob is not None and dpapi(blob, False, _DPAPI_ENTROPY) == b'probe'


# ----------------------------------------------------------------------------------- Android private storage
_ANDROID_PRIVATE_PREFIXES = ('/data/data/', '/data/user/', '/data/user_de/')
_ANDROID_SHARED_PREFIXES = ('/storage/', '/sdcard', '/mnt/', '/external_sd', '/emmc')
_ANDROID_SHARED_PARTS = ('/Android/data/', '/Android/media/', '/Android/obb/')


def android_private_verdict(path: str, external_roots=()) -> tuple[bool, str]:
    """(ok, reason) for keeping secrets under `path` on Android.

    ok only when the real path is inside the app's private data area (/data/data/<pkg>/... or
    /data/user/<n>/<pkg>/...). Anything on shared / external storage, or anywhere unknown, is refused.
    """
    try:
        # Symlinks matter on Android (/sdcard -> /storage/emulated/0, /data/data -> /data/user/0). On
        # Windows this function is only reached by the unit tests, where realpath would add a drive letter.
        real = path if os.name == 'nt' else os.path.realpath(path)
    except OSError:
        return False, REASON_UNKNOWN_LOCATION
    norm = real.replace('\\', '/')
    if not norm.endswith('/'):
        norm += '/'
    for root in external_roots or ():
        if not root:
            continue
        r = str(root).replace('\\', '/').rstrip('/') + '/'
        if norm.startswith(r):
            return False, REASON_SHARED_STORAGE
    if norm.startswith(_ANDROID_SHARED_PREFIXES) or any(p in norm for p in _ANDROID_SHARED_PARTS):
        return False, REASON_SHARED_STORAGE
    if not norm.startswith(_ANDROID_PRIVATE_PREFIXES):
        return False, REASON_UNKNOWN_LOCATION
    return True, ''


def _owner_only(path: str) -> bool:
    """True when group / others have no access to path (POSIX)."""
    try:
        return stat.S_IMODE(os.stat(path).st_mode) & 0o077 == 0
    except OSError:
        return False


class SecretStore:
    """Decides whether secrets may be stored on this device, and reads / writes them.

    kind: 'dpapi' (Windows), 'private' (Android private storage) or 'none' (nothing is ever stored).
    reason: why kind is 'none' (one of the REASON_* strings), '' otherwise.
    """

    def __init__(self, platform: str, base_dir: str, external_roots=(), dpapi_ok: bool | None = None):
        self.platform = platform
        self.base_dir = base_dir
        self.external_roots = tuple(external_roots or ())
        self.kind = 'none'
        self.reason = REASON_PLATFORM
        if platform == 'windows':
            ok = dpapi_available() if dpapi_ok is None else dpapi_ok
            self.kind, self.reason = ('dpapi', '') if ok else ('none', REASON_NO_DPAPI)
        elif platform == 'android':
            ok, why = android_private_verdict(base_dir, self.external_roots)
            self.kind, self.reason = ('private', '') if ok else ('none', why)

    @property
    def available(self) -> bool:
        return self.kind != 'none'

    def _private_dir_ready(self, directory: str) -> bool:
        """Android: (re)check the folder is private and owner-only right before touching a secret in it."""
        ok, why = android_private_verdict(directory, self.external_roots)
        if not ok:
            self.kind, self.reason = 'none', why
            return False
        try:
            os.makedirs(directory, mode=0o700, exist_ok=True)
            os.chmod(directory, 0o700)
        except OSError:
            pass
        if not _owner_only(directory):
            self.kind, self.reason = 'none', REASON_PERMISSIONS
            return False
        return True

    def save(self, path: str, data: bytes) -> bool:
        """Store data protected. False (and nothing written) when that is not possible."""
        if self.kind == 'dpapi':
            blob = dpapi(data, True, _DPAPI_ENTROPY)
            if blob is None:
                return False
            try:
                atomic_write_bytes(path, _MAGIC_DPAPI + blob)
                return True
            except OSError:
                return False
        if self.kind == 'private':
            if not self._private_dir_ready(os.path.dirname(path)):
                return False
            try:
                atomic_write_bytes(path, _MAGIC_PRIVATE + data, private=True)
                os.chmod(path, 0o600)
            except OSError:
                return False
            if not _owner_only(path):
                remove_file(path)
                self.kind, self.reason = 'none', REASON_PERMISSIONS
                return False
            return True
        return False

    def load(self, path: str) -> bytes | None:
        """The stored data, or None (missing, unreadable, wrong kind for this device, or tampered)."""
        if self.kind == 'none':
            return None
        try:
            with open(path, 'rb') as f:
                raw = f.read()
        except OSError:
            return None
        if self.kind == 'dpapi' and raw.startswith(_MAGIC_DPAPI):
            return dpapi(raw[len(_MAGIC_DPAPI):], False, _DPAPI_ENTROPY)
        if self.kind == 'private' and raw.startswith(_MAGIC_PRIVATE):
            if not self._private_dir_ready(os.path.dirname(path)):
                return None
            return raw[len(_MAGIC_PRIVATE):]
        return None

    def load_json(self, path: str):
        raw = self.load(path)
        if raw is None:
            return None
        try:
            return json.loads(raw.decode('utf-8'))
        except ValueError:
            return None

    def save_json(self, path: str, obj) -> bool:
        return self.save(path, json.dumps(obj, ensure_ascii=False).encode('utf-8'))

    def load_old_dpapi(self, path: str) -> bytes | None:
        """A raw DPAPI blob written by the old BSM Mod (no header, no entropy). Windows only."""
        if self.kind != 'dpapi':
            return None
        try:
            with open(path, 'rb') as f:
                raw = f.read()
        except OSError:
            return None
        if not raw or raw.startswith((_MAGIC_DPAPI, _MAGIC_PRIVATE)):
            return None
        return dpapi(raw, False, None)


# ==================================================================================================
# common/shared.py: State shared by all BSM plugins: one folder under the game's config directory. Pure Python: no game imports.
# ==================================================================================================
class BsmPaths:
    """All paths of the shared BSM folder (and of the old plugin's folder, for migration)."""

    def __init__(self, config_dir: str):
        self.config_dir = os.path.abspath(config_dir)
        self.base = os.path.join(self.config_dir, SHARED_DIRNAME)
        self.old = os.path.join(self.config_dir, OLD_DIRNAME)
        self.shared_json = os.path.join(self.base, 'shared.json')
        self.link_file = os.path.join(self.base, 'link.bin')
        self.old_token_file = os.path.join(self.old, 'token.bin')
        self.old_accounts_file = os.path.join(self.old, 'accounts.bin')
        self.old_ui_file = os.path.join(self.old, 'ui.json')

    def plugin_dir(self, plugin_id: str) -> str:
        """Folder of one plugin: 'bsm_switcher' -> <base>/switcher."""
        name = plugin_id[4:] if plugin_id.startswith('bsm_') else plugin_id
        return os.path.join(self.base, name)


class SharedState:
    """Small JSON dict in shared.json. Every write re-reads the file first, because each BSM plugin is a
    separate single file with its own copy of this class."""

    def __init__(self, path: str):
        self.path = path

    def all(self) -> dict:
        d = read_json(self.path, {})
        return d if isinstance(d, dict) else {}

    def get(self, key: str, default=None):
        return self.all().get(key, default)

    def set(self, key: str, value) -> None:
        d = self.all()
        if value is None:
            d.pop(key, None)
        else:
            d[key] = value
        ensure_dir(os.path.dirname(self.path))
        write_json(self.path, d)


class LinkStore:
    """The one BSM account link used by all BSM plugins: a plugin token per game account.

    Tokens are secrets: kept through SecretStore only, never logged, sent only to the BSM site in the
    X-BSM-Plugin header (see net.site_request). When SecretStore cannot protect them on this device they
    live in memory for this game run only.
    """

    LEGACY_KEY = '_legacy'

    def __init__(self, paths: BsmPaths, secret: SecretStore):
        self._paths = paths
        self._secret = secret
        self._cache: dict | None = None
        self._stamp = None

    def _file_stamp(self):
        try:
            st = os.stat(self._paths.link_file)
            return st.st_mtime_ns, st.st_size
        except OSError:
            return None

    def tokens(self) -> dict:
        stamp = self._file_stamp()
        if self._cache is not None and (stamp == self._stamp or not self._secret.available):
            return self._cache
        d = self._secret.load_json(self._paths.link_file)
        self._cache = {str(k): str(v) for k, v in d.items() if v} if isinstance(d, dict) else {}
        self._stamp = stamp
        return self._cache

    def _write(self, d: dict) -> bool:
        self._cache = dict(d)
        if not self._secret.available:
            return False                    # memory only on this device
        if not d:
            try:
                os.remove(self._paths.link_file)
            except OSError:
                pass
            self._stamp = None
            return True
        ok = self._secret.save_json(self._paths.link_file, d)
        self._stamp = self._file_stamp()
        return ok

    def token_for(self, account_key: str) -> str | None:
        """The plugin token of this game account ('' = signed out -> None)."""
        d = self.tokens()
        if not account_key:
            return None
        if account_key in d:
            return d[account_key]
        if self.LEGACY_KEY in d:            # a single link made before links were per account
            d = dict(d)
            d[account_key] = d.pop(self.LEGACY_KEY)
            self._write(d)
            return d[account_key]
        return None

    def set_token(self, account_key: str, token: str | None) -> bool:
        if not account_key:
            return False
        d = dict(self.tokens())
        if token:
            d[account_key] = str(token)
        else:
            d.pop(account_key, None)
        return self._write(d)

    def linked_keys(self) -> set:
        """Account keys that have a link (no secrets)."""
        return {k for k in self.tokens() if k != self.LEGACY_KEY}

    def import_old(self) -> int:
        """Copy the old BSM Mod link (bsm_plugin/token.bin, Windows DPAPI) when we have none yet.
        Returns how many links were imported. The old file is left untouched."""
        if not self._secret.available or self.tokens():
            return 0
        raw = self._secret.load_old_dpapi(self._paths.old_token_file)
        if not raw:
            return 0
        try:
            txt = raw.decode('utf-8')
        except UnicodeDecodeError:
            return 0
        d: dict = {}
        if txt.startswith('{'):
            try:
                d = {str(k): str(v) for k, v in json.loads(txt).items() if v}
            except ValueError:
                d = {}
        elif txt.strip():
            d = {self.LEGACY_KEY: txt.strip()}
        if not d:
            return 0
        return len(d) if self._write(d) else 0


def migrate_from_bsm_mod(paths: BsmPaths, secret: SecretStore, state: SharedState) -> dict:
    """One-time carry-over of shared things from the old BSM Mod folder. Safe to call from every plugin at
    every start: it does its work once (flag in shared.json). Returns a summary without any secrets."""
    done = state.get('migrated_from_bsm_mod')
    if isinstance(done, dict):
        return done
    summary = {'at': int(time.time()), 'old_folder': os.path.isdir(paths.old), 'links': 0}
    if summary['old_folder']:
        ensure_dir(paths.base)
        summary['links'] = LinkStore(paths, secret).import_old()
    state.set('migrated_from_bsm_mod', summary)
    return summary


# ==================================================================================================
# common/i18n.py: UI language of the BSM plugins: follows the game language. Pure Python: no game imports.
# ==================================================================================================
LANG_ORDER = ('ru', 'tr', 'ar', 'es')
STRINGS: dict[str, tuple] = {}

_language_source: list[Callable[[], str]] = [lambda: 'English']


def set_language_source(fn: Callable[[], str]) -> None:
    """The game glue passes a call that returns the game's current language name."""
    _language_source[0] = fn


def lang_code(game_language: str | None = None) -> str:
    """Game language name ('Russian', 'SpanishLatinAmerica', ...) -> 'ru' | 'tr' | 'ar' | 'es' | 'en'."""
    if game_language is None:
        try:
            game_language = _language_source[0]()
        except Exception:
            game_language = 'English'
    name = str(game_language or '').lower()
    for prefix, code in (('russian', 'ru'), ('turkish', 'tr'), ('arabic', 'ar'), ('spanish', 'es')):
        if name.startswith(prefix):
            return code
    return 'en'


def tr(text: str, lang: str | None = None) -> str:
    """text in the UI language (English when there is no translation)."""
    code = lang or lang_code()
    if code == 'en':
        return text
    row = STRINGS.get(text)
    if not row:
        return text
    try:
        return row[LANG_ORDER.index(code)] or text
    except (ValueError, IndexError):
        return text


def localized(value, lang: str | None = None) -> str:
    """A server-side text: either a plain string or {'en': ..., 'ru': ...}. English fallback."""
    if isinstance(value, dict):
        code = lang or lang_code()
        got = value.get(code) or value.get('en')
        if got is None and value:
            got = next(iter(value.values()))
        return str(got or '')
    return '' if value is None else str(value)


def size_text(num_bytes: int, lang: str | None = None) -> str:
    """'54 KB' / '3.4 MB' (units translated)."""
    n = max(0, int(num_bytes or 0))
    if n >= 1024 * 1024:
        return '%.1f %s' % (n / 1048576.0, tr('MB', lang))
    return '%d %s' % (max(1, round(n / 1024.0)) if n else 0, tr('KB', lang))


STRINGS.update({
    'MB': ('МБ', 'MB', 'م.ب', 'MB'),
    'KB': ('КБ', 'KB', 'ك.ب', 'KB'),
})


# ==================================================================================================
# common/net.py: HTTP for the BSM plugins: BSM site only, size-capped, no redirects off the site. Pure Python: no game imports.
# ==================================================================================================
class NetError(Exception):
    """A request failed. code: 'host' | 'redirect' | 'too_big' | 'json' | 'network' | 'http_<status>'.

    For an HTTP error the site's JSON answer (if any) is kept in .body, so callers can read the site's own
    reason, e.g. {"ok": false, "error": "not_enough"}. .reason is that "error" string or ''."""

    def __init__(self, code: str, body: dict | None = None):
        super().__init__(code)
        self.code = code
        self.body = body if isinstance(body, dict) else None

    @property
    def reason(self) -> str:
        return str((self.body or {}).get('error') or '')

    @property
    def status(self) -> int:
        return int(self.code[5:]) if self.code.startswith('http_') else 0


def site_url(site: str, url_or_path: str) -> str:
    """Absolute URL on the site. Raises NetError('host') for anything that is not under <site>/."""
    url = str(url_or_path or '')
    if url.startswith('/') and not url.startswith('//'):
        url = site.rstrip('/') + url
    if not url.startswith(site.rstrip('/') + '/'):
        raise NetError('host')
    return url


class _StayOnSite(urllib.request.HTTPRedirectHandler):
    """Refuse redirects that leave the site (they would carry our headers to another host)."""

    def __init__(self, site: str):
        self._prefix = site.rstrip('/') + '/'

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not str(newurl).startswith(self._prefix):
            raise NetError('redirect')
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _error_body(exc) -> dict | None:
    """The small JSON body of an HTTP error answer, or None. Never more than 64 KB is read."""
    try:
        raw = exc.read(65536)
        out = json.loads(raw.decode('utf-8'))
        return out if isinstance(out, dict) else None
    except Exception:
        return None


def _open(site: str, req: urllib.request.Request, timeout: float, context):
    handlers: list = [_StayOnSite(site)]
    if context is not None:
        handlers.append(urllib.request.HTTPSHandler(context=context))
    opener = urllib.request.build_opener(*handlers)
    try:
        resp = opener.open(req, timeout=timeout)
    except NetError:
        raise
    except urllib.error.HTTPError as exc:
        raise NetError('http_%d' % exc.code, _error_body(exc)) from None
    except Exception:
        raise NetError('network') from None
    finally:
        for h in opener.handlers:       # opener <-> handlers is a loop the game's memory check would complain about
            h.parent = None
    if not str(resp.geturl()).startswith(site.rstrip('/') + '/'):
        resp.close()
        raise NetError('redirect')
    return resp


def http_get(site: str, url_or_path: str, max_bytes: int, timeout: float = 20.0, context=None,
             user_agent: str = 'BSM-Plugins') -> bytes:
    """GET a file from the site. Raises NetError; never returns more than max_bytes."""
    url = site_url(site, url_or_path)
    req = urllib.request.Request(url, headers={'User-Agent': user_agent})
    with _open(site, req, timeout, context) as resp:
        try:
            data = resp.read(max_bytes + 1)
        except Exception:
            raise NetError('network') from None
    if len(data) > max_bytes:
        raise NetError('too_big')
    return data


def http_json(site: str, url_or_path: str, body: dict | None = None, token: str | None = None,
              timeout: float = 8.0, context=None, user_agent: str = 'BSM-Plugins',
              max_bytes: int = 2 * 1024 * 1024) -> dict:
    """GET (or POST json) -> dict. The plugin token, when given, is sent to the site only (X-BSM-Plugin)."""
    url = site_url(site, url_or_path)
    headers = {'User-Agent': user_agent}
    raw = None
    if body is not None:
        headers['Content-Type'] = 'application/json'
        raw = json.dumps(body).encode('utf-8')
    if token:
        headers['X-BSM-Plugin'] = token
    req = urllib.request.Request(url, data=raw, headers=headers, method='POST' if raw is not None else 'GET')
    with _open(site, req, timeout, context) as resp:
        try:
            data = resp.read(max_bytes + 1)
        except Exception:
            raise NetError('network') from None
    if len(data) > max_bytes:
        raise NetError('too_big')
    try:
        out = json.loads(data.decode('utf-8'))
    except ValueError:
        raise NetError('json') from None
    if not isinstance(out, dict):
        raise NetError('json')
    return out


def http_upload(site: str, path: str, data: bytes, token: str | None, headers: dict | None = None,
                timeout: float = 60.0, context=None, user_agent: str = 'BSM-Plugins',
                max_bytes: int = 256 * 1024) -> dict:
    """POST raw bytes (application/octet-stream) to the site -> its JSON answer. Same rules as http_json."""
    url = site_url(site, path)
    head = {'User-Agent': user_agent, 'Content-Type': 'application/octet-stream'}
    for k, v in (headers or {}).items():
        head[str(k)] = str(v)
    if token:
        head['X-BSM-Plugin'] = token
    req = urllib.request.Request(url, data=bytes(data), headers=head, method='POST')
    with _open(site, req, timeout, context) as resp:
        try:
            raw = resp.read(max_bytes + 1)
        except Exception:
            raise NetError('network') from None
    if len(raw) > max_bytes:
        raise NetError('too_big')
    try:
        out = json.loads(raw.decode('utf-8'))
    except ValueError:
        raise NetError('json') from None
    if not isinstance(out, dict):
        raise NetError('json')
    return out


# The one place outside the BSM site a BSM plugin may talk to: Google's public translate endpoint, used by
# BSM Chat only when the player taps "Translate" on a line and the BSM site has no translation service yet.
# Only that one line's text and the target language are sent; nothing identifies the player.
TRANSLATE_FALLBACK = 'https://translate.googleapis.com'


def translate_fallback(text: str, lang: str, timeout: float = 6.0, context=None) -> tuple[str, str] | None:
    """(translation, detected language) or None. Fixed host, GET only, no cookies, no account data."""
    import urllib.parse
    query = urllib.parse.urlencode({'client': 'gtx', 'sl': 'auto', 'tl': lang, 'dt': 't', 'q': text[:500]})
    url = TRANSLATE_FALLBACK + '/translate_a/single?' + query
    req = urllib.request.Request(url, headers={'User-Agent': 'Mozilla/5.0'})
    try:
        resp = _open(TRANSLATE_FALLBACK, req, timeout, context)
        with resp:
            raw = resp.read(256 * 1024)
        data = json.loads(raw.decode('utf-8'))
        return parse_google_translation(data)
    except Exception:
        return None


def parse_google_translation(data) -> tuple[str, str] | None:
    """The answer of translate_a/single (nested lists) -> (text, source language) or None."""
    try:
        out = ''.join(str(seg[0]) for seg in data[0] if seg and seg[0])
        src = str(data[2] or '') if len(data) > 2 else ''
    except (TypeError, IndexError, KeyError):
        return None
    return (out, src) if out.strip() else None


# ==================================================================================================
# common/signed.py: Signed documents from the BSM site, and signed plugin releases (self-update). Pure Python: no game imports.
# ==================================================================================================
KIND_RELEASE = 'bsm-plugin-release'
KIND_PACKS = 'bsm-packs'
MAX_PLUGIN_BYTES = 2 * 1024 * 1024


class SignedError(Exception):
    """A signed document was refused. reason is a short English phrase (safe to show)."""

    def __init__(self, reason: str):
        super().__init__(reason)
        self.reason = reason


def open_signed(resp, kind: str, pubkey_hex: str) -> dict:
    """Verify and parse a {"signed", "sig"} answer. Returns the inner document. Raises SignedError."""
    if not isinstance(resp, dict) or not isinstance(resp.get('signed'), str) or not resp.get('sig'):
        raise SignedError('not a signed answer')
    if not pubkey_hex:
        raise SignedError('no signing key')
    text = resp['signed']
    if not verify_b64(pubkey_hex, text.encode('utf-8'), str(resp['sig'])):
        raise SignedError('signature mismatch')
    try:
        doc = json.loads(text)
    except ValueError:
        raise SignedError('bad document') from None
    if not isinstance(doc, dict) or doc.get('kind') != kind:
        raise SignedError('wrong kind of document')
    return doc


def check_release(resp, plugin_id: str, current_version: str, pubkey_hex: str) -> dict | None:
    """Look at an answer of /api/plugin/version/?id=<plugin_id>.

    Returns the verified release {'id', 'version', 'sha256', 'size', 'url', 'notes'} when it is a newer
    release of THIS plugin, None when there is nothing newer. Raises SignedError for anything that is not
    a properly signed release of this plugin (for example the old endpoint that describes BSM Mod)."""
    doc = open_signed(resp, KIND_RELEASE, pubkey_hex)
    if doc.get('id') != plugin_id:
        raise SignedError('release of another plugin')
    version = str(doc.get('version') or '')
    sha = str(doc.get('sha256') or '').lower()
    try:
        size = int(doc.get('size'))
    except (TypeError, ValueError):
        raise SignedError('bad release') from None
    url = str(doc.get('url') or '')
    if not version or len(sha) != 64 or size <= 0 or size > MAX_PLUGIN_BYTES or not url:
        raise SignedError('bad release')
    if not version_newer(version, current_version):
        return None
    return {'id': plugin_id, 'version': version, 'sha256': sha, 'size': size, 'url': url,
            'notes': doc.get('notes')}


def install_release(data: bytes, release: dict, path: str) -> str:
    """Check a downloaded plugin file against its verified release, then replace the plugin file.

    Size and sha256 come from the SIGNED release, so the file is exactly what BSM published. It must also
    look like this plugin (api header + plugin id marker) and compile. The old file is kept as <path>.prev.
    The downloaded code is never run here. Returns 'ok' or the reason it was refused."""
    if len(data) != int(release.get('size', -1)) or len(data) > MAX_PLUGIN_BYTES:
        return 'size mismatch'
    if hashlib.sha256(data).hexdigest() != str(release.get('sha256') or '').lower():
        return 'sha256 mismatch'
    head = data[:400]
    if not head.startswith(b'# ba_meta require api '):
        return 'not a plugin file'
    marker = ('# bsm-plugin: %s ' % release.get('id')).encode('ascii', 'replace')
    if marker not in data[:2000]:
        return 'another plugin'
    try:
        compile(data, os.path.basename(path), 'exec')      # syntax check only; nothing is executed
    except (SyntaxError, ValueError):
        return 'does not compile'
    tmp = path + '.new'
    try:
        with open(tmp, 'wb') as f:
            f.write(data)
        if os.path.exists(path):
            shutil.copyfile(path, path + '.prev')
        os.replace(tmp, path)
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass
        return 'cannot write the plugin file'
    return 'ok'


# ==================================================================================================
# common/family.py: The other BSM plugins: which ones are missing, and when to say so. Pure Python: no game imports.
# ==================================================================================================
# One line about each plugin (translated where it is shown).
FAMILY_ABOUT = {
    'bsm_servers': 'BSM rooms, recent servers and your own server groups',
    'bsm_chat': 'A better chat: private messages, reply, copy, translate',
    'bsm_resources': 'Stadium, ball, grass and City in the BSM look',
    'bsm_replays': 'Replays: seek, speed, pause, free camera',
    'bsm_switcher': 'Several accounts, switch with one tap',
    'bsm_shop': 'BSM items and the daily reward',
    'bsm_plugins': 'A larger, clearer plugin list: ticks, settings and links',
}


def family_present(folder: str, running) -> set:
    """The BSM plugins on this device. running: ids that run now (they may live in another folder)."""
    return {p for p in BSM_FAMILY if p in set(running) or os.path.isfile(os.path.join(folder, p + '.py'))}


def family_listed(present: set, fresh) -> list:
    """What the list shows: the missing ones, and those installed a moment ago (they still need the restart)."""
    return [p for p in FAMILY_ABOUT if p not in present or p in set(fresh)]


def family_hintable(present: set, seen) -> list:
    """What a hint may speak about: missing and never had on this device."""
    known = set(seen if isinstance(seen, (list, tuple)) else ())
    return [p for p in FAMILY_ABOUT if p not in present and p not in known]


# ==================================================================================================
# common/game.py: Glue between the BSM foundation and the game (BombSquad 1.7.62, api 9). Imports the game modules.
# ==================================================================================================
# The game's own message colours.
COLOR_OK = (0.0, 1.0, 0.0)
COLOR_INFO = (1.0, 1.0, 1.0)
COLOR_WARN = (1.0, 0.5, 0.0)
COLOR_ERROR = (1.0, 0.0, 0.0)

_SITE = [SITE]        # one-element list: the dev test rig can point it at a local mock server


def site() -> str:
    return _SITE[0]


def platform_name() -> str:
    """'windows' | 'android' | 'linux' | 'mac' | 'ios' | 'other'."""
    try:
        name = str(getattr(babase.app.env.platform, 'name', babase.app.env.platform)).lower()
    except Exception:
        return 'other'
    for key in ('windows', 'android', 'linux', 'mac', 'ios'):
        if key in name:
            return key
    return 'other'


def _android_external_roots() -> tuple:
    roots = []
    try:
        fn = getattr(_babase, 'android_get_external_files_dir', None)
        if fn is not None:
            val = fn()
            if val:
                roots.append(str(val))
    except Exception:
        pass
    return tuple(roots)


def say(text: str, kind: str = 'info') -> None:
    """A screen message in the game's own style ('ok' green, 'warn' orange, 'error' red + error sound)."""
    color = {'ok': COLOR_OK, 'warn': COLOR_WARN, 'error': COLOR_ERROR}.get(kind, COLOR_INFO)
    try:
        bui.screenmessage(text, color=color)
        if kind == 'error':
            bui.getsound('error').play()
    except Exception:
        pass


def logic_call(call: Callable[[], Any]) -> None:
    """Run call on the game's logic thread (safe from any thread)."""
    babase.pushcall(call, from_other_thread=True)


def run_bg(work: Callable[[], Any], done: Callable[[Any], Any] | None = None) -> None:
    """work() in a background thread; done(result or the Exception) back on the logic thread."""
    def runner() -> None:
        try:
            res = work()
        except Exception as exc:        # handed to done(); nothing is printed
            res = exc
        if done is not None:
            logic_call(lambda: done(res))

    threading.Thread(target=runner, daemon=True).start()


def registry() -> dict:
    """One dict shared by every BSM plugin file loaded in this game run (each file has its own copy of
    this code, so module globals are not shared)."""
    holder = sys.modules.get('_bsm_shared_registry')
    if holder is None:
        import types
        holder = types.ModuleType('_bsm_shared_registry')
        holder.data = {}        # type: ignore[attr-defined]
        sys.modules['_bsm_shared_registry'] = holder
    return holder.data          # type: ignore[attr-defined]


def monolith_active() -> bool:
    """True when the old all-in-one BSM Mod is enabled and loaded: the new plugins then stay passive."""
    try:
        specs = babase.app.plugins.plugin_specs
        for class_path, spec in specs.items():
            if class_path == OLD_CLASS_PATH or class_path.endswith('.BsmPlugin'):
                if spec.enabled and spec.plugin is not None:
                    return True
    except Exception:
        pass
    return False


def account_tag() -> str | None:
    """Tag (name) of the signed-in V2 account, or None."""
    try:
        p = babase.app.plus.accounts.primary
        if p is None:
            return None
        with p:
            return str(p.tag)
    except Exception:
        return None


def account_key() -> str:
    """Stable key of the signed-in account (its id, else its tag); '' when signed out."""
    try:
        p = babase.app.plus.accounts.primary
        if p is None:
            return ''
        with p:
            return str(getattr(p, 'accountid', None) or p.tag)
    except Exception:
        return ''


def host_info():
    """Info about the server we are connected to, or None."""
    try:
        return bs.get_connection_to_host_info_2()
    except Exception:
        return None


def join_server(host: str, port: int) -> None:
    try:
        if host_info() is not None:
            bs.disconnect_from_host()
            babase.apptimer(0.6, lambda: bs.connect_to_party(host, port))
            return
    except Exception:
        pass
    bs.connect_to_party(host, port)


def bsm_hosts() -> set:
    """Addresses of the BSM game servers (fallback list + whatever the live list added this run)."""
    hosts = {h for _m, _t, h, _p in BSM_SERVERS_FALLBACK}
    hosts.update(registry().get('bsm_hosts', ()))
    return hosts


def on_bsm_server() -> bool:
    """True while connected to a BSM room."""
    info = host_info()
    if info is None:
        return False
    return str(info.address or '') in bsm_hosts()


def in_main_menu() -> bool:
    """True while the main menu is the running session (no game, no replay, no server)."""
    try:
        from bascenev1lib.mainmenu import MainMenuSession
        return host_info() is None and isinstance(bs.get_foreground_host_session(), MainMenuSession)
    except Exception:
        return False


def calm_moment() -> bool:
    """True in the main menu or in this device's own lobby (choosing characters): never in a match, a replay or on a
    server."""
    try:
        from bascenev1lib.activity.multiteamjoin import MultiTeamJoinActivity
        from bascenev1lib.mainmenu import MainMenuSession
        if host_info() is not None:
            return False
        return isinstance(bs.get_foreground_host_session(), MainMenuSession) or \
            isinstance(bs.get_foreground_host_activity(), (bs.JoinActivity, MultiTeamJoinActivity))
    except Exception:
        return False


def signed_in() -> bool:
    try:
        return babase.app.plus.accounts.primary is not None
    except Exception:
        return False


def send_chat(text: str) -> bool:
    """Send one line to the chat of the server we are on. False when not connected."""
    if host_info() is None and bs.get_foreground_host_session() is None:
        return False
    try:
        bs.chatmessage(str(text)[:300])
        return True
    except Exception:
        return False


def popup_scale() -> float:
    """Scale the game uses for its small popup menus at the current UI size."""
    uiscale = bui.app.ui_v1.uiscale
    return 2.3 if uiscale is bui.UIScale.SMALL else 1.65 if uiscale is bui.UIScale.MEDIUM else 1.23


def in_main_menu() -> bool:
    try:
        return bool(bui.in_main_menu())
    except Exception:
        return False


# ----------------------------------------------------------------------------------- quit / restart
_GAME_EXE: list = []


def game_exe() -> str | None:
    """Path of the running game executable (Windows desktop builds only). Looked up once."""
    if _GAME_EXE:
        return _GAME_EXE[0]
    exe = None
    if os.name == 'nt':
        try:
            import ctypes
            buf = ctypes.create_unicode_buffer(2048)
            ctypes.windll.kernel32.GetModuleFileNameW(None, buf, 2048)
            if buf.value.lower().endswith('.exe') and os.path.exists(buf.value):
                exe = buf.value
        except Exception:
            exe = None
    _GAME_EXE.append(exe)
    return exe


def _command_line_args() -> list[str]:
    """Arguments the game was started with (without the exe), so a restart keeps e.g. --config-dir."""
    try:
        import ctypes
        from ctypes import wintypes
        ctypes.windll.kernel32.GetCommandLineW.restype = wintypes.LPCWSTR
        ctypes.windll.shell32.CommandLineToArgvW.restype = ctypes.POINTER(wintypes.LPWSTR)
        ctypes.windll.shell32.CommandLineToArgvW.argtypes = [wintypes.LPCWSTR, ctypes.POINTER(ctypes.c_int)]
        argc = ctypes.c_int(0)
        argv = ctypes.windll.shell32.CommandLineToArgvW(ctypes.windll.kernel32.GetCommandLineW(),
                                                        ctypes.byref(argc))
        return [argv[i] for i in range(1, argc.value)]
    except Exception:
        return []


def can_restart() -> bool:
    """True when the game can be reopened by itself after quitting (Windows)."""
    return game_exe() is not None


def restart_game() -> bool:
    """Quit and reopen the game (Windows): a hidden helper waits for this process to exit, then starts the
    same exe with the same arguments. False when that is not possible here (the caller then just quits)."""
    exe = game_exe()
    if not exe:
        return False
    try:
        env = dict(os.environ)
        env['BSM_RESTART_PID'] = str(os.getpid())
        env['BSM_RESTART_EXE'] = exe
        env['BSM_RESTART_CWD'] = os.getcwd()
        env['BSM_RESTART_ARGS'] = subprocess.list2cmdline(_command_line_args())
        subprocess.Popen(['powershell', '-NoProfile', '-WindowStyle', 'Hidden', '-Command', RESTART_PS], env=env,
                         creationflags=0x00000200 | 0x08000000, close_fds=True)   # new group, no window
    except Exception:
        return False
    babase.apptimer(0.8, quit_game)
    return True


def quit_game() -> None:
    """The game's own quit call (a real exit, so files are reloaded on the next start)."""
    try:
        babase.quit(confirm=False, quit_type=babase.QuitType.HARD)
    except Exception:
        babase.quit()


# ----------------------------------------------------------------------------------- per-plugin context
class BsmContext:
    """Everything a BSM plugin needs from the shared foundation. One per plugin file, made in on_app_running."""

    current: Any = None         # the one of this plugin file

    def __init__(self, plugin_id: str, version: str, plugin_file: str):
        BsmContext.current = self
        self.plugin_id = plugin_id
        self.name = BSM_FAMILY.get(plugin_id, plugin_id)
        self.version = version
        self.plugin_file = os.path.abspath(plugin_file)
        self.platform = platform_name()
        self.paths = BsmPaths(babase.app.env.config_directory)
        ensure_dir(self.paths.base)
        self.dir = self.paths.plugin_dir(plugin_id)
        ensure_dir(self.dir)
        self.secret = SecretStore(self.platform, self.paths.base, external_roots=_android_external_roots())
        self.state = SharedState(self.paths.shared_json)
        self.links = LinkStore(self.paths, self.secret)
        self.passive = monolith_active()
        self.update: dict | None = None             # verified newer release, when one is known
        self.update_installed: str | None = None    # version installed in this run (restart pending)
        set_language_source(lambda: babase.app.lang.language)
        try:
            migrate_from_bsm_mod(self.paths, self.secret, self.state)
        except Exception:
            pass
        registry().setdefault('plugins', {})[plugin_id] = version

    # ---- coexistence with the old BSM Mod
    def coexistence_notice(self) -> None:
        """Tell the player once (ever) that the new plugins stay off while BSM Mod is enabled."""
        if not self.passive:
            if self.state.get('monolith_notice_shown'):
                self.state.set('monolith_notice_shown', None)
            return
        if self.state.get('monolith_notice_shown') or registry().get('monolith_notice_run'):
            return
        registry()['monolith_notice_run'] = True
        self.state.set('monolith_notice_shown', int(time.time()))
        babase.apptimer(6.0, lambda: say(tr('BSM Mod is on, so the separate BSM plugins stay off. '
                                            'Turn BSM Mod off in Settings > Plugins to use them.'), 'warn'))

    # ---- BSM account link
    def link_token(self) -> str | None:
        return self.links.token_for(account_key())

    def ssl_context(self):
        try:
            return babase.app.net.sslcontext
        except Exception:
            return None

    def user_agent(self) -> str:
        return 'BSM-%s/%s' % (self.name.replace('BSM ', ''), self.version)

    def site_json(self, path: str, done: Callable[[Any], Any], body: dict | None = None,
                  auth: bool = False) -> None:
        """GET / POST json on the BSM site in the background; done(dict | NetError) on the logic thread."""
        token = self.link_token() if auth else None
        base, ctx, agent = site(), self.ssl_context(), self.user_agent()
        run_bg(lambda: http_json(base, path, body=body, token=token, context=ctx, user_agent=agent), done)

    def site_upload(self, path: str, data: bytes, headers: dict, done: Callable[[Any], Any]) -> None:
        """POST raw bytes to the site with the link token, in the background; done(dict | NetError)."""
        token = self.link_token()
        base, ctx, agent = site(), self.ssl_context(), self.user_agent()
        run_bg(lambda: http_upload(base, path, data, token, headers=headers, context=ctx, user_agent=agent),
               done)

    def site_get(self, url_or_path: str, max_bytes: int, timeout: float = 30.0) -> bytes:
        """Blocking download from the BSM site (call from a background thread)."""
        return http_get(site(), url_or_path, max_bytes, timeout=timeout, context=self.ssl_context(),
                        user_agent=self.user_agent())


STRINGS.update({
    'BSM Mod is on, so the separate BSM plugins stay off. Turn BSM Mod off in Settings > Plugins to use them.': (
        'BSM Mod включён, поэтому отдельные плагины BSM не работают. Выключите BSM Mod в Настройки > Плагины, '
        'чтобы пользоваться ими.',
        'BSM Mod açık olduğu için ayrı BSM eklentileri kapalı kalır. Kullanmak için Ayarlar > Eklentiler '
        'bölümünden BSM Mod\'u kapatın.',
        'BSM Mod مفعّل، لذلك تبقى إضافات BSM المنفصلة متوقفة. أوقف BSM Mod من الإعدادات > الإضافات لاستخدامها.',
        'BSM Mod está activado, así que los plugins BSM separados quedan apagados. Desactiva BSM Mod en '
        'Ajustes > Plugins para usarlos.'),
})


# ==================================================================================================
# common/link.py: Linking the game account with bs.bsm.best in one tap. Imports the game modules.
# ==================================================================================================
LINK_JOIN_SECONDS = 45.0        # to get into the room
LINK_WORD_SECONDS = 14.0        # to get an answer for one word, then a new word (the room may still be checking who we are)
LINK_WORDS = 3


def link_busy() -> bool:
    return bool(registry().get('link_flow'))


def on_link_change(plugin_id: str, call: Callable[[], Any]) -> None:
    """call() when linking starts and when it ends (well or not)."""
    registry().setdefault('link_listeners', {})[plugin_id] = call


def _link_changed() -> None:
    for call in list(registry().get('link_listeners', {}).values()):
        try:
            call()
        except Exception:
            pass


def _on_link_host() -> bool:
    info = host_info()
    return info is not None and str(info.address or '') == BSM_GAME_HOST


class LinkFlow:
    def __init__(self, ctx: BsmContext, key: str):
        self.ctx = ctx
        self.key = key
        self.word = ''
        self.words = 0
        self.word_until = 0.0
        self.join_until = time.time() + LINK_JOIN_SECONDS
        self.ready = 0              # seconds in the room
        self.busy = False
        self.timer: Any = babase.AppTimer(1.0, self.tick, repeat=True)

    def finish(self, text: str, kind: str) -> None:
        self.timer = None
        registry().pop('link_flow', None)
        say(text, kind)
        _link_changed()

    def tick(self) -> None:
        now = time.time()
        if self.timer is None:
            return
        if account_key() != self.key:
            self.finish(tr('The game account was changed, so nothing was linked.'), 'warn')
            return
        if not _on_link_host():
            self.ready = 0
            if now > self.join_until:
                self.finish(tr('Could not get on the BSM server. Try again later.'), 'error')
            return
        self.ready += 1
        if self.ready < 4 or self.busy:
            return
        if not self.word or now > self.word_until:
            if self.words >= LINK_WORDS:
                self.finish(tr('Linking did not work. Try again in a minute.'), 'error')
                return
            self.words += 1
            self.word = secrets.token_urlsafe(18)
            self.word_until = now + LINK_WORD_SECONDS
            send_chat('/plugin auto ' + self.word)
            return
        if self.ready % 2 == 0:
            self.busy = True
            self.ctx.site_json(AUTOLINK_API_PATH, self.got, body={'nonce': self.word})

    def got(self, res: Any) -> None:
        self.busy = False
        if self.timer is None:
            return
        if isinstance(res, dict) and res.get('ok') and res.get('token'):
            stored = self.ctx.links.set_token(self.key, str(res['token']))
            self.finish(tr('BSM account linked.') if stored else
                        tr('BSM account linked until you close the game (it cannot be saved on this device).'), 'ok')
        elif isinstance(res, NetError) and res.status not in (None, 0, 400):
            self.finish(tr('Linking did not work. Try again in a minute.'), 'error')


def start_link(ctx: BsmContext) -> None:
    """The player pressed Link."""
    key = account_key()
    if not key:
        say(tr('Sign in to a game account first.'), 'error')
        return
    if ctx.passive or link_busy():
        return
    registry()['link_flow'] = LinkFlow(ctx, key)
    if _on_link_host():
        say(tr('Linking...'))
    else:
        say(tr('Joining BSM Try to link your account...'))
        join_server(*BSM_TRY_SERVER)
    _link_changed()


STRINGS.update({
    'Linking...': ('Привязываем...', 'Bağlanıyor...', 'جارٍ الربط...', 'Vinculando...'),
    'Joining BSM Try to link your account...': (
        'Заходим на BSM Try, чтобы привязать аккаунт...', 'Hesabı bağlamak için BSM Try sunucusuna giriliyor...',
        'جارٍ الدخول إلى BSM Try لربط حسابك...', 'Entrando en BSM Try para vincular tu cuenta...'),
    'The game account was changed, so nothing was linked.': (
        'Игровой аккаунт сменился, поэтому ничего не привязано.', 'Oyun hesabı değişti, bu yüzden bağlanmadı.',
        'تغيّر حساب اللعبة، لذلك لم يتم الربط.', 'La cuenta del juego cambió, así que no se vinculó nada.'),
    'Could not get on the BSM server. Try again later.': (
        'Не получилось зайти на сервер BSM. Попробуйте позже.', 'BSM sunucusuna girilemedi. Sonra tekrar deneyin.',
        'تعذّر الدخول إلى سيرفر BSM. حاول لاحقًا.', 'No se pudo entrar al servidor BSM. Inténtalo más tarde.'),
    'Linking did not work. Try again in a minute.': (
        'Привязать не получилось. Попробуйте через минуту.', 'Bağlama olmadı. Bir dakika sonra tekrar deneyin.',
        'لم ينجح الربط. حاول بعد دقيقة.', 'No se pudo vincular. Inténtalo en un minuto.'),
    'BSM account linked.': ('Аккаунт BSM привязан.', 'BSM hesabı bağlandı.', 'تم ربط حساب BSM.', 'Cuenta BSM vinculada.'),
})


# ==================================================================================================
# common/ui.py: UI shared by the BSM plugins. Rule of the house: look and feel exactly like the game itself.
# ==================================================================================================
# Stock colours used by the game's own windows.
COLOR_ROW_ON = (0.0, 1.0, 0.0)          # enabled / good (plugin list green)
COLOR_ROW_DIM = (0.6, 0.6, 0.6)         # secondary text (stock grey)
COLOR_ROW_TEXT = (0.8, 0.8, 0.8)        # normal list text
COLOR_ROW_WARN = (1.0, 0.5, 0.0)        # needs attention (stock "must restart" orange)
COLOR_BTN_GO = (0.55, 0.73, 0.25)       # the game's green action buttons
COLOR_BTN_SECOND = (0.6, 0.53, 0.63)    # the game's secondary buttons (purple-grey) ...
COLOR_BTN_SECOND_TEXT = (0.75, 0.7, 0.8)    # ... and their label colour


def _scale_pick(small: float, medium: float, large: float) -> float:
    uiscale = bui.app.ui_v1.uiscale
    return small if uiscale is bui.UIScale.SMALL else medium if uiscale is bui.UIScale.MEDIUM else large


def text_width(text: str) -> float:
    """Width of a line at scale 1. 1.8 also warns about signs from the system font (the euro sign, Arabic): asked to stay quiet."""
    try:
        return bui.get_string_width(text, suppress_warning=True, suppress_logic_thread_warning=True)
    except TypeError:               # 1.7 has no such option
        return bui.get_string_width(text, suppress_warning=True)


def wrap_text(text: str, width: float, scale: float = 1.0) -> list[str]:
    """Break text into lines no wider than width (at the given text scale). Keeps explicit newlines."""
    out: list[str] = []
    for para in str(text).split('\n'):
        cur = ''
        for word in para.split(' '):
            cand = (cur + ' ' + word).strip()
            if cur and text_width(cand) * scale > width:
                out.append(cur)
                cur = word
            else:
                cur = cand
        out.append(cur)
    return out


def ask(text: str, action: Callable[[], Any] | None, ok_text: str | None = None, cancel_text: str | None = None,
        cancel_selected: bool = False, origin: bui.Widget | None = None, width: float = 460.0,
        text_scale: float = 0.9, cancel_button: bool = True) -> ConfirmWindow:
    """The game's own yes / no dialog, with the text wrapped to fit."""
    lines = wrap_text(text, width * 0.86, text_scale)
    height = max(100.0, len(lines) * 30.0 * text_scale + 40.0)
    return ConfirmWindow(text='\n'.join(lines), action=action, width=width, height=height,
                         cancel_button=cancel_button, cancel_is_selected=cancel_selected,
                         text_scale=text_scale, ok_text=ok_text, cancel_text=cancel_text,
                         origin_widget=origin if origin else None)


def offer_restart(message: str, origin: bui.Widget | None = None) -> None:
    """After a change that needs a fresh start: restart by itself where the game can (Windows), otherwise
    offer the game's own quit and say to open it again."""
    if can_restart():
        ask(message + '\n' + tr('Restart the game now?'), restart_game, ok_text=tr('Restart'),
            cancel_text=tr('Later'), origin=origin)
    else:
        ask(message + '\n' + tr('Close the game now? Open it again to see the changes.'), quit_game,
            ok_text=tr('Close the game'), cancel_text=tr('Later'), origin=origin)


class NoticeWindow:
    """A stock-style dialog for something the player must read before agreeing: a title, a few short
    paragraphs, Cancel (the default) and one action button. Built like the game's ConfirmWindow."""

    def __init__(self, title: str, paragraphs: list, action: Callable[[], Any], ok_text: str,
                 origin: bui.Widget | None = None, width: float = 580.0, cancel_text: str | None = None,
                 ok_selected: bool = False):
        self._action = action
        self._id_prefix = bui.app.ui_v1.new_id_prefix('bsmnotice')
        scale = 0.72
        line_h = 21.0
        blocks = [(wrap_text(text, width - 80, scale), color) for text, color in paragraphs]
        height = 74.0 + sum(len(lines) * line_h + 11.0 for lines, _c in blocks) + 84.0
        if origin:
            self._transition_out = 'out_scale'
            scale_origin = origin.get_screen_space_center()
            transition = 'in_scale'
        else:
            self._transition_out = 'out_right'
            scale_origin = None
            transition = 'in_right'
        self.root_widget = bui.containerwidget(
            size=(width, height), transition=transition, toolbar_visibility='menu_minimal_no_back',
            parent=bui.get_special_widget('overlay_stack'), scale=_scale_pick(1.9, 1.5, 1.0),
            scale_origin_stack_offset=scale_origin, darken_behind=True)
        bui.textwidget(parent=self.root_widget, position=(width * 0.5, height - 44), size=(0, 0),
                       h_align='center', v_align='center', text=title, color=bui.app.ui_v1.title_color,
                       maxwidth=width * 0.85)
        v = height - 84.0
        for lines, color in blocks:
            for line in lines:
                bui.textwidget(parent=self.root_widget, position=(width * 0.5, v), size=(0, 0),
                               h_align='center', v_align='center', text=line, scale=scale,
                               color=color if color is not None else bui.app.ui_v1.infotextcolor,
                               maxwidth=width - 60)
                v -= line_h
            v -= 11.0
        cancel = bui.buttonwidget(parent=self.root_widget, id=f'{self._id_prefix}|cancel', autoselect=True,
                                  position=(20, 20), size=(150, 50),
                                  label=cancel_text if cancel_text else bui.Lstr(resource='cancelText'),
                                  on_activate_call=self._cancel)
        okb = bui.buttonwidget(parent=self.root_widget, id=f'{self._id_prefix}|ok', autoselect=True,
                               position=(width - 215, 20), size=(195, 50), label=ok_text,
                               on_activate_call=self._ok)
        bui.containerwidget(edit=self.root_widget, cancel_button=cancel, start_button=okb,
                            selected_child=okb if ok_selected else cancel)

    def _cancel(self) -> None:
        if self.root_widget:
            bui.containerwidget(edit=self.root_widget, transition=self._transition_out)

    def _ok(self) -> None:
        if not self.root_widget:
            return
        bui.containerwidget(edit=self.root_widget, transition=self._transition_out)
        self._action()


class TextPromptWindow:
    """A small stock-style dialog with one text field (rename, enter a code)."""

    def __init__(self, title: str, message: str, on_ok: Callable[[str], Any], initial: str = '',
                 max_chars: int = 32, ok_text: str | None = None, origin: bui.Widget | None = None):
        self._on_ok = on_ok
        self._id_prefix = bui.app.ui_v1.new_id_prefix('bsmprompt')
        width = 480.0
        lines = wrap_text(message, width * 0.86, 0.8) if message else []
        height = 215.0 + len(lines) * 22.0
        if origin:
            self._transition_out = 'out_scale'
            scale_origin = origin.get_screen_space_center()
            transition = 'in_scale'
        else:
            self._transition_out = 'out_right'
            scale_origin = None
            transition = 'in_right'
        self.root_widget = bui.containerwidget(
            size=(width, height), transition=transition, toolbar_visibility='menu_minimal_no_back',
            parent=bui.get_special_widget('overlay_stack'), scale=_scale_pick(1.9, 1.5, 1.0),
            scale_origin_stack_offset=scale_origin, darken_behind=True)
        bui.textwidget(parent=self.root_widget, position=(width * 0.5, height - 42), size=(0, 0),
                       h_align='center', v_align='center', text=title, color=bui.app.ui_v1.title_color,
                       maxwidth=width * 0.8)
        v = height - 78
        for line in lines:
            bui.textwidget(parent=self.root_widget, position=(width * 0.5, v), size=(0, 0), h_align='center',
                           v_align='center', text=line, scale=0.8, color=(0.7, 0.7, 0.7, 1.0),
                           maxwidth=width * 0.9)
            v -= 22
        self._field = bui.textwidget(
            parent=self.root_widget, id=f'{self._id_prefix}|field', position=(40, 88), size=(width - 80, 46),
            text=initial, h_align='left', v_align='center', max_chars=max_chars, color=(0.9, 0.9, 0.9, 1.0),
            description=title, editable=True, autoselect=True, padding=4, on_return_press_call=self._ok)
        cancel = bui.buttonwidget(parent=self.root_widget, id=f'{self._id_prefix}|cancel', autoselect=True,
                                  position=(20, 20), size=(150, 50), label=bui.Lstr(resource='cancelText'),
                                  on_activate_call=self._cancel)
        okb = bui.buttonwidget(parent=self.root_widget, id=f'{self._id_prefix}|ok', autoselect=True,
                               position=(width - 170, 20), size=(150, 50),
                               label=ok_text if ok_text else bui.Lstr(resource='okText'),
                               on_activate_call=self._ok)
        bui.containerwidget(edit=self.root_widget, cancel_button=cancel, start_button=okb,
                            selected_child=self._field)

    def _cancel(self) -> None:
        if self.root_widget:
            bui.containerwidget(edit=self.root_widget, transition=self._transition_out)

    def _ok(self) -> None:
        if not self.root_widget:
            return
        text = str(bui.textwidget(query=self._field) or '').strip()
        bui.containerwidget(edit=self.root_widget, transition=self._transition_out)
        self._on_ok(text)


class _PopupDelegate:
    """Delegate object for the game's PopupMenuWindow (it calls these two methods)."""

    def __init__(self, on_pick: Callable[[str], Any]):
        self._on_pick = on_pick
        self.popup: Any = None
        self.watch: Any = None

    def popup_menu_selected_choice(self, popup_window: Any, choice: str) -> None:
        del popup_window
        self._on_pick(choice)

    def popup_menu_closing(self, popup_window: Any) -> None:
        del popup_window
        self.watch = None
        _OPEN_POPUPS[:] = [d for d in _OPEN_POPUPS if d is not self]


_OPEN_POPUPS: list = []      # keeps the delegates alive while their popup is up


def popup_menu(origin: Any, items: list, on_pick: Callable[[str], Any], current: str | None = None,
               width: float = 260.0, disabled: list | None = None, owner: Any = None) -> None:
    """The game's own small popup menu. items = [(key, label)]; on_pick(key). origin: a widget or a screen
    position (x, y). owner: the window's root widget; the menu closes together with it."""
    from bauiv1lib.popup import PopupMenuWindow
    if not items:
        return
    if isinstance(origin, tuple):
        pos = origin
    else:
        try:
            pos = origin.get_screen_space_center()
        except Exception:
            pos = (0.0, 0.0)
    delegate = _PopupDelegate(on_pick)
    _OPEN_POPUPS.append(delegate)
    keys = [k for k, _l in items]
    delegate.popup = PopupMenuWindow(
        position=pos, choices=keys, choices_display=[bui.Lstr(value=str(lab)) for _k, lab in items],
        current_choice=current if current in keys else keys[0], delegate=delegate, width=width,
        scale=popup_scale() * (0.8 if owner is not None and bui.app.ui_v1.uiscale is not bui.UIScale.SMALL else 1.0),
        choices_disabled=list(disabled or []))
    if owner is not None:
        def check() -> None:
            if not owner or owner.transitioning_out:
                delegate.watch = None
                delegate.popup.on_popup_cancel()
        delegate.watch = bui.AppTimer(0.05, check, repeat=True)


class FormWindow:
    """A stock-style dialog with a few labelled text fields (e.g. a server: name, address, port, group)."""

    def __init__(self, title: str, fields: list, on_ok: Callable[[dict], Any], ok_text: str | None = None,
                 origin: bui.Widget | None = None, note: str = ''):
        self._on_ok = on_ok
        self._id_prefix = bui.app.ui_v1.new_id_prefix('bsmform')
        width = 540.0
        note_lines = wrap_text(note, width * 0.86, 0.7) if note else []
        height = 150.0 + len(fields) * 58.0 + len(note_lines) * 20.0
        if origin:
            self._transition_out = 'out_scale'
            scale_origin = origin.get_screen_space_center()
            transition = 'in_scale'
        else:
            self._transition_out = 'out_right'
            scale_origin = None
            transition = 'in_right'
        self.root_widget = bui.containerwidget(
            size=(width, height), transition=transition, toolbar_visibility='menu_minimal_no_back',
            parent=bui.get_special_widget('overlay_stack'), scale=_scale_pick(1.8, 1.4, 1.0),
            scale_origin_stack_offset=scale_origin, darken_behind=True)
        bui.textwidget(parent=self.root_widget, position=(width * 0.5, height - 40), size=(0, 0),
                       h_align='center', v_align='center', text=title, color=bui.app.ui_v1.title_color,
                       maxwidth=width * 0.8)
        v = height - 70.0
        for line in note_lines:
            bui.textwidget(parent=self.root_widget, position=(width * 0.5, v), size=(0, 0), h_align='center',
                           v_align='center', text=line, scale=0.7, color=bui.app.ui_v1.infotextcolor,
                           maxwidth=width * 0.9)
            v -= 20.0
        self._fields: dict = {}
        first = None
        for key, label, initial, max_chars in fields:
            v -= 58.0
            bui.textwidget(parent=self.root_widget, position=(150, v + 23), size=(0, 0), h_align='right',
                           v_align='center', text=label, scale=0.75, color=bui.app.ui_v1.infotextcolor,
                           maxwidth=125)
            fld = bui.textwidget(
                parent=self.root_widget, id=f'{self._id_prefix}|{key}', position=(162, v), size=(width - 200, 46),
                text=str(initial or ''), h_align='left', v_align='center', max_chars=max_chars,
                color=(0.9, 0.9, 0.9, 1.0), description=label, editable=True, autoselect=True, padding=4)
            self._fields[key] = fld
            if first is None:
                first = fld
        cancel = bui.buttonwidget(parent=self.root_widget, id=f'{self._id_prefix}|cancel', autoselect=True,
                                  position=(20, 20), size=(150, 50), label=bui.Lstr(resource='cancelText'),
                                  on_activate_call=self._cancel)
        okb = bui.buttonwidget(parent=self.root_widget, id=f'{self._id_prefix}|ok', autoselect=True,
                               position=(width - 170, 20), size=(150, 50),
                               label=ok_text if ok_text else bui.Lstr(resource='okText'),
                               on_activate_call=self._ok)
        for fld in self._fields.values():
            bui.textwidget(edit=fld, on_return_press_call=okb.activate)
        bui.containerwidget(edit=self.root_widget, cancel_button=cancel, start_button=okb,
                            selected_child=first if first is not None else okb)

    def _cancel(self) -> None:
        if self.root_widget:
            bui.containerwidget(edit=self.root_widget, transition=self._transition_out)

    def _ok(self) -> None:
        if not self.root_widget:
            return
        values = {k: str(bui.textwidget(query=w) or '').strip() for k, w in self._fields.items()}
        if self._on_ok(values) is False:        # the caller refused the values: keep the dialog open
            return
        bui.containerwidget(edit=self.root_widget, transition=self._transition_out)


class BsmWindow(bui.MainWindow):
    """Base of every BSM plugin window: the same frame, sizes and navigation as the game's Plugins window.

    Subclasses give TITLE and rows(): a list of (height, build) pairs laid out top to bottom inside the
    scroll area; build(y) creates the row's widgets with their bottom edge at y. refresh() rebuilds.
    """

    TITLE = 'BSM'

    def __init__(self, transition: str | None = 'in_right', origin_widget: bui.Widget | None = None):
        uiscale = bui.app.ui_v1.uiscale
        small = uiscale is bui.UIScale.SMALL
        self._width = 1200.0 if small else 670.0
        self._height = 900.0 if small else 450.0 if uiscale is bui.UIScale.MEDIUM else 520.0
        # Same maths as the game's Plugins window: fill the screen at small ui scale.
        screensize = bui.get_virtual_screen_size()
        scale = _scale_pick(1.7, 1.4, 1.0)
        target_width = min(self._width - 80, screensize[0] / scale)
        target_height = min(self._height - 80, screensize[1] / scale)
        yoffs = 0.5 * self._height + 0.5 * target_height + 20.0
        self._scroll_width = target_width
        self._scroll_height = target_height - 40
        self._scroll_bottom = yoffs - 64 - self._scroll_height
        self._sub_width = self._scroll_width
        self._alive = True

        super().__init__(
            root_widget=bui.containerwidget(
                size=(self._width, self._height),
                toolbar_visibility='menu_minimal' if small else 'menu_full',
                scale=scale),
            transition=transition,
            origin_widget=origin_widget,
            refresh_on_screen_size_changes=small)

        if small:
            bui.containerwidget(edit=self._root_widget, on_cancel_call=self.main_window_back)
            self._back_button = None
        else:
            self._back_button = bui.buttonwidget(
                parent=self._root_widget, id=self.wid('back'), position=(53, yoffs - 49), size=(60, 60),
                scale=0.8, autoselect=True, label=bui.charstr(bui.SpecialChar.BACK), button_type='backSmall',
                on_activate_call=self.main_window_back)
            bui.containerwidget(edit=self._root_widget, cancel_button=self._back_button)

        self._title_text = bui.textwidget(
            parent=self._root_widget, position=(self._width * 0.5, yoffs - (42 if small else 30)),
            size=(0, 0), text=tr(self.TITLE), color=bui.app.ui_v1.title_color, maxwidth=340,
            h_align='center', v_align='center')

        self._link_button: Any = None
        self._link_pos = (self._width * 0.5 + self._scroll_width * 0.5 - (215 if small else 122), yoffs - (60 if small else 49))
        self._scrollwidget = bui.scrollwidget(
            parent=self._root_widget, id=self.wid('scroll'), size=(self._scroll_width, self._scroll_height),
            position=(self._width * 0.5 - self._scroll_width * 0.5, self._scroll_bottom),
            simple_culling_v=20.0, highlight=False, selection_loops_to_parent=True, claims_left_right=True,
            border_opacity=0.4)
        bui.widget(edit=self._scrollwidget, right_widget=self._scrollwidget)
        self._subcontainer = bui.containerwidget(
            parent=self._scrollwidget, id=self.wid('subc'), size=(self._sub_width, self._scroll_height),
            background=False, selection_loops_to_parent=True)
        bui.containerwidget(edit=self._root_widget, selected_child=self._scrollwidget)
        self.refresh()

    # ---- MainWindow plumbing (same as the stock windows)
    def get_main_window_state(self) -> bui.MainWindowState:
        cls = type(self)
        return bui.BasicMainWindowState(
            create_call=lambda transition, origin_widget: cls(transition=transition,
                                                              origin_widget=origin_widget))

    def main_window_should_preserve_selection(self) -> bool:
        return True

    def on_main_window_close(self) -> None:
        self._alive = False

    def wid(self, name: str) -> str:
        """Globally unique widget id (the game wants ids on selectable widgets)."""
        return f'{self.main_window_id_prefix}|{name}'

    def alive(self) -> bool:
        return bool(self._alive and self._root_widget and not self._root_widget.transitioning_out)

    # ---- content
    def rows(self) -> list:
        return []

    def refresh(self) -> None:
        """Rebuild the scroll content from rows()."""
        if not self._root_widget:
            return
        for child in self._subcontainer.get_children():
            child.delete()
        self._paint_link_button()
        rows = self.rows()
        total = sum(h for h, _b in rows) + 16.0
        bui.containerwidget(edit=self._subcontainer, size=(self._sub_width, total))
        y = total - 8.0
        first = True
        for height, build in rows:
            y -= height
            before = set(self._subcontainer.get_children()) if first else None
            if build is not None:
                build(y)
            if first and before is not None and self._back_button is not None:
                for child in self._subcontainer.get_children():
                    if child not in before and child.selectable:
                        bui.widget(edit=child, up_widget=self._back_button, left_widget=self._back_button)
                        first = False
                        break

    def _paint_link_button(self) -> None:
        """'Link account' at the top right of every BSM window, as long as this game account is not linked."""
        ctx = BsmContext.current
        want = ctx is not None and not ctx.passive and not ctx.link_token()
        if want and not self._link_button:
            self._link_button = btn = bui.buttonwidget(
                parent=self._root_widget, id=self.wid('linktop'), position=self._link_pos, size=(120, 40),
                autoselect=True, label=tr('Link account'), text_scale=0.75, color=COLOR_BTN_GO)
            bui.buttonwidget(edit=btn, on_activate_call=lambda: open_link_window(ctx, btn))
        elif not want and self._link_button:
            self._link_button.delete()
            self._link_button = None

    # ---- stock-style row builders: each returns (height, build)
    def row_space(self, height: float = 10.0):
        return height, None

    def row_heading(self, text: str):
        def build(y: float) -> None:
            bui.textwidget(parent=self._subcontainer, position=(self._sub_width * 0.5, y + 16), size=(0, 0),
                           h_align='center', v_align='center', text=text, scale=0.9,
                           color=bui.app.ui_v1.heading_color, maxwidth=self._sub_width * 0.9)
        return 36.0, build

    def row_info(self, text: str, color=None, scale: float = 0.7, align: str = 'center'):
        lines = wrap_text(text, self._sub_width - 60, scale)
        line_h = 26.0 * scale + 2.0
        col = color if color is not None else bui.app.ui_v1.infotextcolor

        def build(y: float) -> None:
            v = y + line_h * len(lines) - line_h * 0.5 + 3
            for line in lines:
                bui.textwidget(parent=self._subcontainer,
                               position=(self._sub_width * 0.5 if align == 'center' else 24, v), size=(0, 0),
                               h_align=align, v_align='center', text=line, scale=scale, color=col,
                               maxwidth=self._sub_width - 48)
                v -= line_h
        return line_h * len(lines) + 6.0, build

    def row_button(self, name: str, label: str, call: Callable[[], Any], color=None, width: float = 300.0,
                   enabled: bool = True):
        def build(y: float) -> None:
            extra: dict = {}
            if color is not None:
                extra['color'] = color
            if color is COLOR_BTN_SECOND:
                extra['textcolor'] = COLOR_BTN_SECOND_TEXT
            btn = bui.buttonwidget(
                parent=self._subcontainer, id=self.wid(name), position=(self._sub_width * 0.5 - width * 0.5, y + 6),
                size=(width, 50), autoselect=True, label=label, text_scale=0.9, **extra)
            if enabled:
                bui.buttonwidget(edit=btn, on_activate_call=lambda: call_with(call, btn))
            else:
                bui.buttonwidget(edit=btn, color=(0.4, 0.4, 0.4), textcolor=(0.6, 0.6, 0.6),
                                 on_activate_call=lambda: bui.getsound('error').play())
            bui.widget(edit=btn, show_buffer_top=40, show_buffer_bottom=40)
        return 62.0, build

    def row_check(self, name: str, text: str, value: bool, on_change: Callable[[bool], Any]):
        def build(y: float) -> None:
            chk = bui.checkboxwidget(
                parent=self._subcontainer, id=self.wid(name), position=(20, y + 2),
                size=(self._sub_width - 40, 46), text=text, value=value, autoselect=True,
                maxwidth=self._sub_width - 110, scale=1.0, textcolor=COLOR_ROW_TEXT,
                on_value_change_call=on_change)
            bui.widget(edit=chk, show_buffer_top=40, show_buffer_bottom=40)
        return 50.0, build

    def row_tabs(self, name: str, tabs: list, current: str, on_pick: Callable[[str], Any]):
        """A row of the game's tab buttons (like the Watch / Gather windows). tabs = [(key, label)]."""
        def build(y: float) -> None:
            n = max(1, len(tabs))
            total = min(self._sub_width - 20, 150.0 * n)
            tab_w = total / n
            x = (self._sub_width - total) * 0.5
            for key, label in tabs:
                lit = key == current
                btn = bui.buttonwidget(
                    parent=self._subcontainer, id=self.wid('%s.%s' % (name, key)), position=(x + 3, y + 4),
                    size=(tab_w - 6, 46), autoselect=True, button_type='tab', label=label, enable_sound=False,
                    text_scale=0.8, color=(0.5, 0.4, 0.93) if lit else (0.50, 0.44, 0.63),
                    textcolor=(0.82, 0.72, 0.92) if lit else (0.65, 0.6, 0.7),
                    on_activate_call=lambda k=key: _tab_click(on_pick, k))
                bui.widget(edit=btn, show_buffer_top=40, show_buffer_bottom=40)
                x += tab_w
        return 56.0, build

    def row_line(self, name: str, title: str, sub: str = '', buttons: list | None = None, right: str = '',
                 right_color=None, title_color=None, sub_color=None, right_sub: str = '', height: float = 58.0,
                 on_tap: Callable[[], Any] | None = None):
        """One list line in the stock look: a title (and a dim line under it) on the left, a status on the
        right, then up to three buttons. buttons = [(label, call, kind)] with kind 'go' (green), 'second'
        (purple), 'plain' (stock) or 'off' (greyed, error sound)."""
        buttons = list(buttons or [])

        def build(y: float) -> None:
            sub_w = self._sub_width
            x_end = sub_w - 14.0
            for i, (label, call, kind) in enumerate(reversed(buttons)):
                bw = max(96.0, min(170.0, text_width(str(label)) * 0.7 + 34))
                x_end -= bw
                extra: dict = {}
                if kind == 'go':
                    extra = {'color': COLOR_BTN_GO}
                elif kind == 'second':
                    extra = {'color': COLOR_BTN_SECOND, 'textcolor': COLOR_BTN_SECOND_TEXT}
                elif kind == 'off':
                    extra = {'color': (0.4, 0.4, 0.4), 'textcolor': (0.6, 0.6, 0.6)}
                btn = bui.buttonwidget(parent=self._subcontainer, id=self.wid('%s.b%d' % (name, i)),
                                       position=(x_end, y + (height - 40) * 0.5), size=(bw, 40), autoselect=True,
                                       label=label, text_scale=0.75, **extra)
                if kind == 'off':
                    bui.buttonwidget(edit=btn, on_activate_call=lambda: bui.getsound('error').play())
                else:
                    bui.buttonwidget(edit=btn, on_activate_call=lambda c=call, b=btn: call_with(c, b))
                bui.widget(edit=btn, show_buffer_top=40, show_buffer_bottom=40)
                x_end -= 8.0
            text_w = x_end - 30.0
            if right:
                rw = min(200.0, max(60.0, text_w * 0.4))
                bui.textwidget(parent=self._subcontainer, position=(x_end - 4, y + height * 0.5 + (9 if right_sub
                                                                                                  else 0)),
                               size=(0, 0), h_align='right', v_align='center', text=right, scale=0.7,
                               maxwidth=rw, color=right_color if right_color is not None else COLOR_ROW_DIM)
                if right_sub:
                    bui.textwidget(parent=self._subcontainer, position=(x_end - 4, y + height * 0.5 - 12),
                                   size=(0, 0), h_align='right', v_align='center', text=right_sub, scale=0.58,
                                   maxwidth=rw, color=COLOR_ROW_DIM)
                text_w -= rw + 10
            if on_tap is not None:
                tap = bui.textwidget(parent=self._subcontainer, id=self.wid('%s.tap' % name),
                                     position=(20, y + 4), size=(text_w + 10, height - 8), text='',
                                     selectable=True, autoselect=True, click_activate=True,
                                     on_activate_call=on_tap)
                bui.widget(edit=tap, show_buffer_top=40, show_buffer_bottom=40)
            ty = y + height * 0.5 + (10 if sub else 0)
            bui.textwidget(parent=self._subcontainer, position=(28, ty), size=(0, 0), h_align='left',
                           v_align='center', text=title, scale=0.82, maxwidth=text_w,
                           color=title_color if title_color is not None else COLOR_ROW_TEXT)
            if sub:
                bui.textwidget(parent=self._subcontainer, position=(28, y + height * 0.5 - 13), size=(0, 0),
                               h_align='left', v_align='center', text=sub, scale=0.6, maxwidth=text_w,
                               color=sub_color if sub_color is not None else COLOR_ROW_DIM)
        return height, build

    def row_radio(self, name: str, title: str, options: list, current: str, on_change: Callable[[str], Any]):
        """A title and the game's own radio buttons (one per option). options = [(value, label)]."""
        from bauiv1lib.radiogroup import make_radio_group
        line_h = 38.0
        height = 34.0 + len(options) * line_h

        def build(y: float) -> None:
            top = y + height
            bui.textwidget(parent=self._subcontainer, position=(28, top - 16), size=(0, 0), h_align='left',
                           v_align='center', text=title, scale=0.82, maxwidth=self._sub_width - 60,
                           color=COLOR_ROW_TEXT)
            v = top - 34.0 - line_h
            boxes: list = []
            for i, (_value, label) in enumerate(options):
                box = bui.checkboxwidget(parent=self._subcontainer, id=self.wid('%s.%d' % (name, i)),
                                         position=(54, v + 2), size=(self._sub_width - 110, 34), text=label,
                                         value=False, autoselect=True, maxwidth=self._sub_width - 180,
                                         textcolor=COLOR_ROW_TEXT, scale=0.85)
                bui.widget(edit=box, show_buffer_top=40, show_buffer_bottom=40)
                boxes.append(box)
                v -= line_h
            make_radio_group(boxes, [o[0] for o in options], current, on_change)
        return height, build

    def row_passive(self, what: str):
        """The note shown while the old BSM Mod is on (this plugin then does nothing)."""
        return self.row_info(tr('BSM Mod is on and already has %s, so %s stays off. To use it, turn BSM Mod '
                                'off in Settings > Plugins and restart the game.') % (what, tr(self.TITLE)),
                             color=COLOR_ROW_WARN, scale=0.75)

    def open_page(self, make: Callable[[], bui.MainWindow]) -> None:
        """Open a sub-page of this window (Back comes back here)."""
        if self.alive() and self.main_window_has_control():
            self.main_window_replace(make)

    def rows_about(self, ctx: BsmContext) -> list:
        """The same footer in every BSM plugin window: BSM account link + version / update."""
        rows: list = self.rows_family(ctx) + [self.row_space(14.0)]
        linked = bool(ctx.link_token())
        signed_in = bool(account_key())

        def build_link(y: float) -> None:
            bui.textwidget(parent=self._subcontainer, position=(24, y + 24), size=(0, 0), h_align='left',
                           v_align='center', scale=0.75, maxwidth=self._sub_width - 250,
                           text=tr('BSM account: linked') if linked else tr('BSM account: not linked'),
                           color=COLOR_ROW_ON if linked else COLOR_ROW_DIM)
            btn = bui.buttonwidget(parent=self._subcontainer, id=self.wid('link'),
                                   position=(self._sub_width - 190, y + 4), size=(170, 40), autoselect=True,
                                   text_scale=0.8, label=tr('Unlink') if linked else tr('Link'),
                                   color=COLOR_BTN_SECOND, textcolor=COLOR_BTN_SECOND_TEXT)
            bui.buttonwidget(edit=btn, on_activate_call=lambda: self._link_pressed(ctx, btn, linked, signed_in))
            bui.widget(edit=btn, show_buffer_top=40, show_buffer_bottom=40)

        def build_version(y: float) -> None:
            bui.textwidget(parent=self._subcontainer, position=(24, y + 24), size=(0, 0), h_align='left',
                           v_align='center', scale=0.75, maxwidth=self._sub_width - 250,
                           text='%s %s' % (ctx.name, ctx.version), color=COLOR_ROW_DIM)
            if ctx.update_installed:
                label, color = tr('Restart'), COLOR_BTN_GO
            elif ctx.update:
                label, color = tr('Update to %s') % ctx.update['version'], COLOR_BTN_GO
            else:
                label, color = tr('Check for updates'), COLOR_BTN_SECOND
            btn = bui.buttonwidget(parent=self._subcontainer, id=self.wid('update'),
                                   position=(self._sub_width - 190, y + 4), size=(170, 40), autoselect=True,
                                   text_scale=0.8, label=label, color=color,
                                   **({'textcolor': COLOR_BTN_SECOND_TEXT} if color is COLOR_BTN_SECOND else {}))
            bui.buttonwidget(edit=btn, on_activate_call=lambda: self._update_pressed(ctx, btn))
            bui.widget(edit=btn, show_buffer_top=40, show_buffer_bottom=40)

        rows.append((48.0, build_link))
        rows.append((48.0, build_version))
        return rows

    def rows_family(self, ctx: BsmContext) -> list:
        """"More BSM plugins": the ones that are not on this device, each with an Install button. [] when none."""
        fresh = registry().setdefault('family_new', {})
        listed = [] if ctx.passive else family_listed(_family_here(ctx), fresh)
        if not listed:
            return []
        rows: list = [self.row_space(14.0), self.row_heading(tr('More BSM plugins'))]
        for pid in listed:
            stage, sub = fresh.get(pid), tr(FAMILY_ABOUT[pid])
            if stage == 'done':
                button = (tr('Restart'), lambda w, p=pid: offer_restart(tr('%s is installed.') % BSM_FAMILY[p], origin=w), 'go')
                sub = tr('Works after the game is restarted') if babase.app.config.get('Auto Enable New Plugins', True) \
                    else tr('Restart the game, then turn it on in Settings > Plugins')
            elif stage == 'busy':
                button = (tr('Downloading...'), None, 'off')
            else:
                button = (tr('Install'), lambda p=pid: self._install_pressed(ctx, p), 'go')
            rows.append(self.row_line('more_' + pid, BSM_FAMILY[pid], sub, [button]))
        return rows

    # ---- footer actions
    def _install_pressed(self, ctx: BsmContext, plugin_id: str) -> None:
        bui.getsound('click01').play()
        install_family(ctx, plugin_id, self._refresh_if_alive)

    def _link_pressed(self, ctx: BsmContext, btn: bui.Widget, linked: bool, signed_in: bool) -> None:
        if not signed_in:
            say(tr('Sign in to a game account first.'), 'error')
            return
        if linked:
            ask(tr('Unlink this game account from your BSM account on this device?'),
                lambda: self._unlink(ctx), ok_text=tr('Unlink'), cancel_selected=True, origin=btn)
            return
        open_link_window(ctx, btn)

    def _unlink(self, ctx: BsmContext) -> None:
        if ctx.link_token():
            ctx.site_json(REVOKE_API_PATH, lambda _d: None, body={}, auth=True)
        ctx.links.set_token(account_key(), None)
        say(tr('Unlinked on this device.'))
        if self.alive():
            self.refresh()

    def _update_pressed(self, ctx: BsmContext, btn: bui.Widget) -> None:
        if ctx.update_installed:
            offer_restart(tr('%s was updated.') % ctx.name, origin=btn)
        elif ctx.update:
            offer_update(ctx, origin=btn, refresh=self._refresh_if_alive)
        else:
            check_for_update(ctx, manual=True, refresh=self._refresh_if_alive)

    def _refresh_if_alive(self) -> None:
        if self.alive():
            self.refresh()


def open_link_window(ctx: BsmContext, origin: bui.Widget | None = None) -> None:
    """What linking is for, the main-account warning, and the Link button that does everything by itself."""
    if link_busy():
        say(tr('Linking...'))
        return
    name = account_tag()
    NoticeWindow(
        tr('Link your BSM account'),
        [(tr('Then your BSM \u20ac, purchases, friends and messages from bs.bsm.best work in the game.'), None),
         (tr('Press Link: the game joins the BSM Try server and links by itself. No code and no password.'), None),
         (tr('Attention: link from your MAIN account!'), COLOR_ROW_WARN),
         (tr('You are signed in as: %s') % name if name else tr('Sign in to a game account first.'),
          COLOR_ROW_ON if name else COLOR_ROW_WARN)],
        lambda: start_link(ctx), tr('Link'), origin=origin, cancel_text=tr('Later'), ok_selected=True)


def offer_link(ctx: BsmContext) -> None:
    """After the plugins were installed: open the link window by itself in the main menu, once on this device (whatever
    number of BSM plugins there are). Nothing is linked or sent unless the player presses Link."""
    reg = registry()
    if ctx.passive or reg.get('link_offer') or ctx.state.get('link_offered'):
        return

    def look() -> None:
        if ctx.state.get('link_offered'):
            reg['link_offer'] = True
            return
        if ctx.link_token() or not account_key() or not in_main_menu() or link_busy():
            return
        reg['link_offer'] = True
        ctx.state.set('link_offered', int(time.time()))
        open_link_window(ctx)
    reg['link_offer'] = bui.AppTimer(3.0, lambda: look() if reg.get('link_offer') is not True else None, repeat=True)


def call_with(call: Callable, widget: bui.Widget) -> None:
    """Call call(widget) when it has a required argument, else call(). (Arguments with a default value, as in
    `lambda r=r: ...`, are not counted: they only bind loop variables.)"""
    if _required_args(call) >= 1:
        call(widget)
    else:
        call()


def _required_args(call: Callable) -> int:
    import inspect
    try:
        params = inspect.signature(call).parameters.values()
    except (TypeError, ValueError):
        return 0
    return sum(1 for p in params if p.default is p.empty
               and p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD))


def open_side_window(win_type: type, make: Callable[[], bui.MainWindow]) -> None:
    """Open one of our windows as a 'side' window from anywhere (the store button, the chat window), the way
    the game opens its own Account / Store windows. In a game with no menu up, the pause menu comes first."""
    def go() -> None:
        try:
            bui.app.ui_v1.auxiliary_window_activate(win_type=win_type, win_create_call=make)
        except Exception:
            bui.getsound('error').play()
    try:
        if bui.app.ui_v1.get_main_window() is None and bui.app.classic is not None:
            bui.app.classic.request_main_ui()
            bui.apptimer(0.05, go)
            return
    except Exception:
        pass
    go()


def _tab_click(on_pick: Callable[[str], Any], key: str) -> None:
    bui.getsound('click01').play()
    on_pick(key)


def open_plugin_window(make: Callable[[], bui.MainWindow]) -> None:
    """Open one of our windows the way the game opens its own: as the next page of the current main window
    (so Back returns to the Plugins list)."""
    try:
        cur = bui.app.ui_v1.get_main_window()
        if cur is not None and cur.main_window_has_control():
            cur.main_window_replace(make)
            return
    except Exception:
        pass
    bui.getsound('error').play()


# ----------------------------------------------------------------------------------- self-update
def check_for_update(ctx: BsmContext, manual: bool = False, refresh: Callable[[], Any] | None = None) -> None:
    """Ask the site for a signed newer release of this plugin. Background checks are silent unless there is
    one; nothing is ever installed without the player saying Yes."""
    if ctx.passive and not manual:
        return

    def got(resp: Any) -> None:
        try:
            if isinstance(resp, Exception):
                raise SignedError('no answer')
            release = check_release(resp, ctx.plugin_id, ctx.version, BSM_PUBKEY_HEX)
        except SignedError:
            if manual:          # the endpoint does not exist yet, or it is not for this plugin: stay calm
                say(tr('No update information yet.'))
            return
        if release is None:
            if manual:
                say(tr('%s is up to date.') % ctx.name, 'ok')
            return
        ctx.update = release
        if refresh is not None:
            refresh()
        if manual:
            offer_update(ctx, refresh=refresh)
        else:
            seen_key = 'update_seen_' + ctx.plugin_id
            if ctx.state.get(seen_key) != release['version']:
                ctx.state.set(seen_key, release['version'])
                say(tr('%s %s is out. Open its settings in Plugins to update.') % (ctx.name, release['version']))

    ctx.site_json('%s?id=%s' % (VERSION_API_PATH, ctx.plugin_id), got)


def _family_here(ctx: BsmContext) -> set:
    return family_present(os.path.dirname(ctx.plugin_file), registry().get('plugins', {}))


def offer_family(ctx: BsmContext) -> None:
    """One short line about the other BSM plugins: once on this device for all of them together, in the main menu only,
    and never about a plugin the player had and removed."""
    reg = registry()
    here = _family_here(ctx)
    seen = ctx.state.get('family_seen')
    known = set(seen if isinstance(seen, list) else ())
    if here - known:
        ctx.state.set('family_seen', sorted(here | known))
    if ctx.passive or reg.get('family_hint') or ctx.state.get('family_hinted'):
        return

    def look() -> None:
        if reg.get('family_hint') is True:
            return
        if ctx.state.get('family_hinted') or not family_hintable(_family_here(ctx), ctx.state.get('family_seen')):
            reg['family_hint'] = True
        elif babase.apptime() > 75.0 and in_main_menu() and not link_busy():
            reg['family_hint'] = True
            ctx.state.set('family_hinted', int(time.time()))
            say(tr('There are more BSM plugins: Settings > Plugins > %s > Settings.') % ctx.name)
    reg['family_hint'] = bui.AppTimer(5.0, look, repeat=True)


def install_family(ctx: BsmContext, plugin_id: str, refresh: Callable[[], Any]) -> None:
    """Install another BSM plugin after the player's tap: the same signed release and the same checks as an update."""
    fresh = registry().setdefault('family_new', {})
    if fresh.get(plugin_id):
        return
    fresh[plugin_id] = 'busy'
    refresh()
    path = os.path.join(os.path.dirname(ctx.plugin_file), plugin_id + '.py')

    def work() -> str:
        answer = http_json(site(), '%s?id=%s' % (VERSION_API_PATH, plugin_id), context=ctx.ssl_context(),
                           user_agent=ctx.user_agent())
        release = check_release(answer, plugin_id, '0', BSM_PUBKEY_HEX)
        if release is None:
            return 'no release'
        return install_release(ctx.site_get(release['url'], MAX_PLUGIN_BYTES), release, path)

    def done(res: Any) -> None:
        if res == 'ok':
            fresh[plugin_id] = 'done'
            known = ctx.state.get('family_seen')
            ctx.state.set('family_seen', sorted(set(known if isinstance(known, list) else ()) | {plugin_id}))
            bui.getsound('ding').play()
            refresh()
            offer_restart(tr('%s is installed.') % BSM_FAMILY[plugin_id])
        else:
            fresh.pop(plugin_id, None)
            say(tr('%s could not be installed. Nothing was changed.') % BSM_FAMILY[plugin_id], 'error')
            refresh()

    run_bg(work, done)


def offer_update(ctx: BsmContext, origin: bui.Widget | None = None,
                 refresh: Callable[[], Any] | None = None) -> None:
    release = ctx.update
    if not release:
        return
    ask(tr('Update %s to version %s?') % (ctx.name, release['version']) + '\n'
        + tr('The update is signed by BSM and checked before it is installed.'),
        lambda: _install_update(ctx, release, refresh), ok_text=tr('Update'), origin=origin)


def _install_update(ctx: BsmContext, release: dict, refresh: Callable[[], Any] | None) -> None:
    say(tr('Downloading...'))

    def work() -> str:
        data = ctx.site_get(release['url'], MAX_PLUGIN_BYTES)
        return install_release(data, release, ctx.plugin_file)

    def done(res: Any) -> None:
        if res == 'ok':
            ctx.update = None
            ctx.update_installed = release['version']
            bui.getsound('ding').play()
            if refresh is not None:
                refresh()
            offer_restart(tr('%s was updated.') % ctx.name)
        else:
            say(tr('The update was not installed. Nothing was changed.'), 'error')

    run_bg(work, done)


STRINGS.update({
    'More BSM plugins': ('Другие плагины BSM', 'Diğer BSM eklentileri', 'إضافات BSM أخرى', 'Más plugins de BSM'),
    'Install': ('Установить', 'Kur', 'تثبيت', 'Instalar'),
    '%s is installed.': ('%s установлен.', '%s kuruldu.', 'تم تثبيت %s.', '%s está instalado.'),
    '%s could not be installed. Nothing was changed.': (
        'Не удалось установить %s. Ничего не изменено.', '%s kurulamadı. Hiçbir şey değişmedi.',
        'تعذّر تثبيت %s. لم يتغير شيء.', 'No se pudo instalar %s. No se cambió nada.'),
    'Works after the game is restarted': (
        'Заработает после перезапуска игры', 'Oyun yeniden başlatılınca çalışır', 'تعمل بعد إعادة تشغيل اللعبة',
        'Funciona después de reiniciar el juego'),
    'Restart the game, then turn it on in Settings > Plugins': (
        'Перезапустите игру и включите его в Настройки > Плагины',
        'Oyunu yeniden başlatın, sonra Ayarlar > Eklentiler bölümünden açın',
        'أعد تشغيل اللعبة ثم فعّلها من الإعدادات > الإضافات', 'Reinicia el juego y actívalo en Ajustes > Plugins'),
    'There are more BSM plugins: Settings > Plugins > %s > Settings.': (
        'Есть и другие плагины BSM: Настройки > Плагины > %s > Настройки.',
        'Başka BSM eklentileri de var: Ayarlar > Eklentiler > %s > Ayarlar.',
        'توجد إضافات BSM أخرى: الإعدادات > الإضافات > %s > الإعدادات.',
        'Hay más plugins de BSM: Ajustes > Plugins > %s > Ajustes.'),
    'BSM rooms, recent servers and your own server groups': (
        'Комнаты BSM, недавние серверы и свои группы серверов', 'BSM odaları, son sunucular ve kendi sunucu gruplarınız',
        'غرف BSM والسيرفرات الأخيرة ومجموعاتك الخاصة', 'Salas BSM, servidores recientes y tus propios grupos'),
    'A better chat: private messages, reply, copy, translate': (
        'Удобный чат: личные сообщения, ответ, копирование, перевод',
        'Daha iyi sohbet: özel mesaj, yanıt, kopyalama, çeviri', 'دردشة أفضل: رسائل خاصة ورد ونسخ وترجمة',
        'Un chat mejor: mensajes privados, responder, copiar, traducir'),
    'Stadium, ball, grass and City in the BSM look': (
        'Стадион, мяч, газон и Сити в стиле BSM', 'BSM tarzında stadyum, top, çim ve City',
        'الملعب والكرة والعشب وCity بمظهر BSM', 'Estadio, balón, césped y City con el estilo BSM'),
    'Replays: seek, speed, pause, free camera': (
        'Повторы: перемотка, скорость, пауза, свободная камера', 'Tekrarlar: sarma, hız, duraklatma, serbest kamera',
        'الإعادات: تقديم وسرعة وإيقاف وكاميرا حرة', 'Repeticiones: avanzar, velocidad, pausa, cámara libre'),
    'Several accounts, switch with one tap': (
        'Несколько аккаунтов, смена одним нажатием', 'Birden çok hesap, tek dokunuşla geçiş',
        'عدة حسابات والتبديل بضغطة واحدة', 'Varias cuentas, cambia con un toque'),
    'A larger, clearer plugin list: ticks, settings and links': (
        'Крупный и понятный список плагинов: галочки, настройки и ссылки',
        'Daha büyük ve anlaşılır eklenti listesi: işaretler, ayarlar ve bağlantılar',
        'قائمة إضافات أكبر وأوضح: علامات وإعدادات وروابط',
        'Una lista de plugins más grande y clara: casillas, ajustes y enlaces'),
    'BSM items and the daily reward': (
        'Предметы BSM и ежедневная награда', 'BSM eşyaları ve günlük ödül', 'عناصر BSM والمكافأة اليومية',
        'Objetos BSM y la recompensa diaria'),
    'BSM Mod is on and already has %s, so %s stays off. To use it, turn BSM Mod off in Settings > Plugins and restart the game.': (
        'BSM Mod включён и уже умеет %s, поэтому %s не работает. Чтобы пользоваться им, выключите BSM Mod в '
        'Настройки > Плагины и перезапустите игру.',
        'BSM Mod açık ve zaten %s sunuyor; bu yüzden %s kapalı kalır. Kullanmak için Ayarlar > Eklentiler '
        'bölümünden BSM Mod\'u kapatıp oyunu yeniden başlatın.',
        'BSM Mod مفعّل ويوفّر %s بالفعل، لذلك يبقى %s متوقفًا. لاستخدامه أوقف BSM Mod من الإعدادات > الإضافات '
        'وأعد تشغيل اللعبة.',
        'BSM Mod está activado y ya ofrece %s, así que %s queda apagado. Para usarlo, desactiva BSM Mod en '
        'Ajustes > Plugins y reinicia el juego.'),
    'Restart the game now?': ('Перезапустить игру сейчас?', 'Oyun şimdi yeniden başlatılsın mı?',
                              'إعادة تشغيل اللعبة الآن؟', '¿Reiniciar el juego ahora?'),
    'Restart': ('Перезапустить', 'Yeniden başlat', 'إعادة التشغيل', 'Reiniciar'),
    'Later': ('Позже', 'Sonra', 'لاحقًا', 'Más tarde'),
    'Close the game now? Open it again to see the changes.': (
        'Закрыть игру сейчас? Откройте её снова, чтобы увидеть изменения.',
        'Oyun şimdi kapatılsın mı? Değişiklikleri görmek için yeniden açın.',
        'إغلاق اللعبة الآن؟ افتحها مرة أخرى لرؤية التغييرات.',
        '¿Cerrar el juego ahora? Ábrelo de nuevo para ver los cambios.'),
    'Close the game': ('Закрыть игру', 'Oyunu kapat', 'إغلاق اللعبة', 'Cerrar el juego'),
    'BSM account: linked': ('Аккаунт BSM: привязан', 'BSM hesabı: bağlı', 'حساب BSM: مرتبط',
                            'Cuenta BSM: vinculada'),
    'BSM account: not linked': ('Аккаунт BSM: не привязан', 'BSM hesabı: bağlı değil', 'حساب BSM: غير مرتبط',
                                'Cuenta BSM: sin vincular'),
    'Link': ('Привязать', 'Bağla', 'ربط', 'Vincular'),
    'Unlink': ('Отвязать', 'Bağlantıyı kes', 'إلغاء الربط', 'Desvincular'),
    'Check for updates': ('Проверить обновления', 'Güncelleme denetle', 'البحث عن تحديثات',
                          'Buscar actualizaciones'),
    'Update to %s': ('Обновить до %s', '%s sürümüne güncelle', 'التحديث إلى %s', 'Actualizar a %s'),
    'Update': ('Обновить', 'Güncelle', 'تحديث', 'Actualizar'),
    'Sign in to a game account first.': ('Сначала войдите в игровой аккаунт.',
                                         'Önce bir oyun hesabına giriş yapın.',
                                         'سجّل الدخول إلى حساب اللعبة أولًا.',
                                         'Primero inicia sesión en una cuenta del juego.'),
    'Unlink this game account from your BSM account on this device?': (
        'Отвязать этот игровой аккаунт от аккаунта BSM на этом устройстве?',
        'Bu oyun hesabının BSM hesabınızla bağlantısı bu cihazda kesilsin mi?',
        'إلغاء ربط حساب اللعبة هذا بحساب BSM على هذا الجهاز؟',
        '¿Desvincular esta cuenta del juego de tu cuenta BSM en este dispositivo?'),
    'Link account': ('Привязать', 'Hesabı bağla', 'ربط الحساب', 'Vincular'),
    'Link your BSM account': ('Привяжите аккаунт BSM', 'BSM hesabınızı bağlayın', 'اربط حساب BSM', 'Vincula tu cuenta BSM'),
    'Then your BSM \u20ac, purchases, friends and messages from bs.bsm.best work in the game.': (
        'Тогда ваши BSM \u20ac, покупки, друзья и сообщения с bs.bsm.best будут работать в игре.',
        'Böylece bs.bsm.best üzerindeki BSM \u20ac, satın alımlar, arkadaşlar ve mesajlar oyunda çalışır.',
        'عندها يعمل رصيد BSM \u20ac ومشترياتك وأصدقاؤك ورسائلك من bs.bsm.best داخل اللعبة.',
        'Así tus BSM \u20ac, compras, amigos y mensajes de bs.bsm.best funcionan en el juego.'),
    'Press Link: the game joins the BSM Try server and links by itself. No code and no password.': (
        'Нажмите «Привязать»: игра сама зайдёт на сервер BSM Try и всё привяжет. Без кода и пароля.',
        'Bağla\'ya basın: oyun BSM Try sunucusuna girer ve kendisi bağlar. Kod ve şifre yok.',
        'اضغط ربط: تدخل اللعبة سيرفر BSM Try وتربط الحساب بنفسها. بلا رمز ولا كلمة مرور.',
        'Pulsa Vincular: el juego entra en BSM Try y lo vincula solo. Sin código ni contraseña.'),
    'Attention: link from your MAIN account!': (
        'Внимание: привязывайте со своего ОСНОВНОГО аккаунта!', 'Dikkat: ANA hesabınızdan bağlayın!',
        'انتبه: اربط من حسابك الأساسي!', 'Atención: ¡vincula desde tu cuenta PRINCIPAL!'),
    'You are signed in as: %s': ('Сейчас вы вошли как: %s', 'Şu anki hesap: %s', 'أنت مسجّل باسم: %s',
                                 'Has iniciado sesión como: %s'),
    'BSM account linked until you close the game (it cannot be saved on this device).': (
        'Аккаунт BSM привязан до закрытия игры (на этом устройстве его нельзя сохранить).',
        'BSM hesabı oyunu kapatana kadar bağlı (bu cihazda kaydedilemiyor).',
        'تم ربط حساب BSM حتى إغلاق اللعبة (لا يمكن حفظه على هذا الجهاز).',
        'Cuenta BSM vinculada hasta que cierres el juego (no se puede guardar en este dispositivo).'),
    'No connection to the BSM site. Try again later.': (
        'Нет связи с сайтом BSM. Попробуйте позже.', 'BSM sitesine bağlanılamadı. Sonra tekrar deneyin.',
        'لا يوجد اتصال بموقع BSM. حاول لاحقًا.', 'Sin conexión con el sitio de BSM. Inténtalo más tarde.'),
    'Unlinked on this device.': ('Отвязано на этом устройстве.', 'Bu cihazda bağlantı kesildi.',
                                 'تم إلغاء الربط على هذا الجهاز.', 'Desvinculada en este dispositivo.'),
    '%s was updated.': ('%s обновлён.', '%s güncellendi.', 'تم تحديث %s.', '%s se ha actualizado.'),
    'No update information yet.': ('Сведений об обновлениях пока нет.', 'Henüz güncelleme bilgisi yok.',
                                   'لا توجد معلومات عن التحديثات بعد.',
                                   'Aún no hay información de actualizaciones.'),
    '%s is up to date.': ('%s — последняя версия.', '%s güncel.', '%s محدّث.', '%s está al día.'),
    '%s %s is out. Open its settings in Plugins to update.': (
        'Вышел %s %s. Откройте его настройки в «Плагины», чтобы обновить.',
        '%s %s çıktı. Güncellemek için Eklentiler\'de ayarlarını açın.',
        'صدر %s %s. افتح إعداداته في الإضافات للتحديث.',
        'Ha salido %s %s. Abre sus ajustes en Plugins para actualizar.'),
    'Update %s to version %s?': ('Обновить %s до версии %s?', '%s, %s sürümüne güncellensin mi?',
                                 'تحديث %s إلى الإصدار %s؟', '¿Actualizar %s a la versión %s?'),
    'The update is signed by BSM and checked before it is installed.': (
        'Обновление подписано BSM и проверяется перед установкой.',
        'Güncelleme BSM tarafından imzalanır ve kurulmadan önce doğrulanır.',
        'التحديث موقّع من BSM ويُفحص قبل التثبيت.',
        'La actualización está firmada por BSM y se comprueba antes de instalarla.'),
    'Downloading...': ('Загрузка...', 'İndiriliyor...', 'جارٍ التنزيل...', 'Descargando...'),
    # reasons why secrets cannot be stored on a device (storage.REASON_*)
    'Windows encryption (DPAPI) is not available on this PC.': (
        'Шифрование Windows (DPAPI) на этом ПК недоступно.', 'Bu bilgisayarda Windows şifrelemesi (DPAPI) yok.',
        'تشفير Windows (DPAPI) غير متاح على هذا الحاسوب.',
        'El cifrado de Windows (DPAPI) no está disponible en este PC.'),
    'The game keeps its settings on shared storage on this device, where other apps could read them.': (
        'На этом устройстве игра хранит настройки в общей памяти, где их могут прочитать другие приложения.',
        'Oyun bu cihazda ayarlarını, başka uygulamaların okuyabileceği paylaşılan depolamada tutuyor.',
        'تحفظ اللعبة إعداداتها على هذا الجهاز في التخزين المشترك حيث قد تقرؤها تطبيقات أخرى.',
        'En este dispositivo el juego guarda sus ajustes en el almacenamiento compartido, donde otras apps '
        'podrían leerlos.'),
    'The game folder on this device could not be confirmed as private.': (
        'Не удалось убедиться, что папка игры на этом устройстве закрыта от других.',
        'Bu cihazdaki oyun klasörünün özel olduğu doğrulanamadı.',
        'تعذّر التأكد من أن مجلد اللعبة على هذا الجهاز خاص.',
        'No se pudo confirmar que la carpeta del juego en este dispositivo sea privada.'),
    'The storage folder on this device cannot be made private.': (
        'Папку хранения на этом устройстве нельзя сделать закрытой.',
        'Bu cihazdaki depolama klasörü özel yapılamıyor.',
        'لا يمكن جعل مجلد التخزين على هذا الجهاز خاصًا.',
        'La carpeta de almacenamiento de este dispositivo no se puede hacer privada.'),
    'This feature works on Windows and Android only.': (
        'Эта функция работает только на Windows и Android.', 'Bu özellik yalnızca Windows ve Android\'de çalışır.',
        'هذه الميزة تعمل على Windows وAndroid فقط.', 'Esta función solo funciona en Windows y Android.'),
    'The update was not installed. Nothing was changed.': (
        'Обновление не установлено. Ничего не изменено.', 'Güncelleme kurulmadı. Hiçbir şey değişmedi.',
        'لم يُثبَّت التحديث. لم يتغير شيء.', 'La actualización no se instaló. No se cambió nada.'),
})


# ==================================================================================================
# plugins/shop/catalog.py: BSM Shop data: the catalog, prices, owned / equipped items, daily reward, TRY. Pure Python: no game imports.
# ==================================================================================================
SHOP_API_PATH = '/api/plugin/shop/'
SHOP_BUY_PATH = '/api/plugin/shop/buy/'
SHOP_EQUIP_PATH = '/api/plugin/shop/equip/'
SHOP_UNEQUIP_PATH = '/api/plugin/shop/unequip/'
SHOP_PUBLIC_PATH = '/api/shop/'
DAILY_API_PATH = '/api/plugin/daily/'
SHOP_WEB_PATH = '/shop'

# Shop tabs: (key, English label, item kinds in it). 'owned' is filled from the player's items.
CATEGORIES = (
    ('all', 'All', ()),
    ('zone', 'Zone', ('zone_style', 'zone_color')),
    ('skins', 'Skins', ('skin', 'skin_pack')),
    ('effects', 'Effects', ('goal_effect', 'kick_effect', 'fx_set')),
    ('style', 'Styles', ('msg_style', 'profile_decor')),
    ('owned', 'Mine', ()),
)

KIND_LABELS = {
    'zone_style': 'Zone style', 'zone_color': 'Zone colour', 'skin': 'Skin', 'skin_pack': 'Skin pack',
    'goal_effect': 'Goal effect', 'kick_effect': 'Kick effect', 'fx_set': 'Effect set',
    'msg_style': 'Message style', 'profile_decor': 'Profile decor',
}
TIER_COLORS = {     # the game's own rarity colours (store / chests)
    'common': (0.8, 0.8, 0.8), 'rare': (0.45, 0.7, 1.0), 'epic': (0.8, 0.5, 1.0),
    'legendary': (1.0, 0.75, 0.3),
}

# Reasons the site may give when buying / equipping (SITE_API.md section 5) -> English text (translated).
BUY_ERRORS = {
    'not_enough': 'Not enough BSM \u20ac.',
    'price_changed': 'The price has just changed. Check it and try again.',
    'owned': 'You already have this item.',
    'closed': 'The shop is closed right now.',
    'not_for_sale': 'This item is not for sale right now.',
    'rate_limited': 'Too many tries. Wait a minute.',
    'bad_token': 'Your BSM link has expired. Link your account again.',
    'not_owned': 'You do not have this item.',
    'need_skin': 'Pick a skin first.',
}


def format_eur(value) -> str:
    """4000000 -> '4,000,000 BSM €' (no-break spaces: a dialog never splits the amount)."""
    try:
        return '{:,}\u00a0BSM\u00a0\u20ac'.format(int(value))
    except (TypeError, ValueError):
        return '?\u00a0BSM\u00a0\u20ac'


def _name_dict(raw: dict) -> dict | str:
    """The public catalog has 'name' + 'name_ru'; the plugin API has 'name' as {en, ru, ...}."""
    name = raw.get('name')
    if isinstance(name, dict):
        return {str(k): str(v) for k, v in name.items() if v}
    out = {'en': str(name or raw.get('key') or '')}
    for code in ('ru', 'tr', 'ar', 'es'):
        if raw.get('name_' + code):
            out[code] = str(raw['name_' + code])
    return out


@dataclass
class ShopItem:
    key: str
    kind: str
    name: dict | str
    price: int
    list_price: int = 0
    tier: str = ''
    days: int = 0
    skins: list = field(default_factory=list)
    for_sale: bool = True
    owned: bool = False
    equipped: bool = False
    expires_at: float | None = None
    can_try: bool = True
    needs_pass: bool = False        # works only with an active Season Pass

    @property
    def sale_pct(self) -> int:
        if self.list_price > self.price > 0:
            return int(round(100.0 * (self.list_price - self.price) / self.list_price))
        return 0

    def title(self, lang: str | None = None) -> str:
        """'Zone style · Sniper' -> 'Sniper' (the kind is shown on its own line)."""
        full = localized(self.name, lang)
        return full.split(' \u00b7 ', 1)[-1].strip() or full or self.key

    def kind_label(self, lang: str | None = None) -> str:
        label = KIND_LABELS.get(self.kind)
        return tr(label, lang) if label else self.kind.replace('_', ' ').capitalize()

    def in_category(self, cat: str) -> bool:
        if cat == 'all':
            return True
        if cat == 'owned':
            return self.owned
        kinds = next((k for c, _l, k in CATEGORIES if c == cat), ())
        return self.kind in kinds


def parse_item(raw) -> ShopItem | None:
    if not isinstance(raw, dict) or not raw.get('key') or not raw.get('kind'):
        return None
    try:
        price = int(raw.get('price_eur', raw.get('eur', 0)) or 0)
        list_price = int(raw.get('list_price_eur', raw.get('eur_list', price)) or price)
        days = int(raw.get('days') or 0)
    except (TypeError, ValueError):
        return None
    exp = raw.get('expires_at')
    try:
        exp = float(exp) if exp not in (None, '') else None
    except (TypeError, ValueError):
        exp = None
    return ShopItem(key=str(raw['key'])[:64], kind=str(raw['kind'])[:32], name=_name_dict(raw), price=price,
                    list_price=list_price, tier=str(raw.get('tier') or raw.get('rarity') or ''), days=days,
                    skins=[str(s)[:40] for s in raw.get('skins') or [] if s][:64],
                    for_sale=bool(raw.get('for_sale', True)), owned=bool(raw.get('owned')),
                    equipped=bool(raw.get('equipped')), expires_at=exp,
                    can_try=bool(raw.get('can_try', True)), needs_pass=bool(raw.get('needs_pass')))


@dataclass
class Catalog:
    items: list = field(default_factory=list)
    open: bool = True
    balance: int | None = None        # BSM EUR of the linked player (None = unknown / not linked)
    in_game_buying: bool = False      # True when the plugin shop API answered (buy / equip in the game)

    def visible(self, cat: str) -> list:
        return [i for i in self.items if i.in_category(cat) and (i.for_sale or i.owned)]

    def get(self, key: str) -> ShopItem | None:
        return next((i for i in self.items if i.key == key), None)

    def counts(self) -> dict:
        return {c: len(self.visible(c)) for c, _l, _k in CATEGORIES}


def parse_catalog(doc) -> Catalog:
    """Answer of /api/plugin/shop/ ({ok, open, balance_eur, items}) or of /api/shop/ ({open, catalog})."""
    if not isinstance(doc, dict):
        return Catalog()
    plugin_api = isinstance(doc.get('items'), list)
    raws = doc.get('items') if plugin_api else doc.get('catalog')
    items = [it for it in (parse_item(r) for r in raws or []) if it is not None][:400]
    if plugin_api:
        eq = doc.get('equipped')
        if isinstance(eq, dict):
            keys = {str(v) for v in eq.values() if v}
            for it in items:
                it.equipped = it.equipped or it.key in keys
    bal = doc.get('balance_eur')
    try:
        balance = int(bal) if bal is not None else None
    except (TypeError, ValueError):
        balance = None
    return Catalog(items=items, open=bool(doc.get('open', True)), balance=balance, in_game_buying=plugin_api)


def balance_from_me(me) -> int | None:
    """/api/plugin/me/ -> balance_eur."""
    if not isinstance(me, dict):
        return None
    try:
        return int(me.get('balance_eur'))
    except (TypeError, ValueError):
        return None


def new_request_id() -> str:
    """One id per Buy press: the site charges a request id once, so a retry can never buy twice."""
    return uuid.uuid4().hex


def buy_body(item: ShopItem, request_id: str, skin: str | None = None, ack_pass: bool = False) -> dict:
    """ack_pass: only after the player read that the item needs a Season Pass and still said Buy."""
    body = {'key': item.key, 'price_eur': int(item.price), 'request_id': request_id}
    if ack_pass:
        body['ack_pass'] = True
    if skin:
        body['skin'] = skin
    return body


def buy_outcome(ok: bool, code: str, reason: str) -> str:
    """What an answer to Buy means. ok: the site said yes; code: NetError code ('' = an answer came); reason: the site's error.
    'ok' | 'closed' (no such service, nothing charged) | 'refused' (nothing charged) | 'unknown': the order may or may not
    have gone through, so only the SAME request id may be sent again."""
    if ok:
        return 'ok'
    if reason in ('busy', 'unavailable'):
        return 'unknown'
    if reason:
        return 'refused'
    if code in ('http_404', 'http_405'):
        return 'closed'
    return 'unknown'


def error_text(reason: str) -> str:
    return tr(BUY_ERRORS.get(reason, 'The shop could not do that right now. Try again later.'))


def days_left(item: ShopItem, now: float | None = None) -> int | None:
    if not item.expires_at:
        return None
    left = item.expires_at - (time.time() if now is None else now)
    return max(0, int((left + 86399) // 86400))


# ----------------------------------------------------------------------------------- daily reward
@dataclass
class Daily:
    known: bool = False
    claimed_today: bool = True
    amount: int = 0
    streak: int = 0
    next_at: float | None = None

    @property
    def can_claim(self) -> bool:
        return self.known and not self.claimed_today


def parse_daily(doc) -> Daily:
    """/api/plugin/daily/ -> {claimed_today, amount_eur, streak, next_at}."""
    if not isinstance(doc, dict) or doc.get('ok') is False:
        return Daily()
    try:
        amount = int(doc.get('amount_eur') or 0)
        streak = int(doc.get('streak') or 0)
    except (TypeError, ValueError):
        return Daily()
    nxt = doc.get('next_at')
    try:
        nxt = float(nxt) if nxt not in (None, '') else None
    except (TypeError, ValueError):
        nxt = None
    return Daily(known=True, claimed_today=bool(doc.get('claimed_today', True)), amount=amount, streak=streak,
                 next_at=nxt)


DAILY_ERRORS = {
    'token_too_new': 'Your BSM link is very new. Try again later today.',
    'no_recent_match': 'Play a match on a BSM server first.',
    'already_claimed': 'Already claimed today.',
}


def hours_until(ts: float | None, now: float | None = None) -> int | None:
    if not ts:
        return None
    return max(0, int(((ts - (time.time() if now is None else now)) + 3599) // 3600))


# ----------------------------------------------------------------------------------- TRY
class TryJoin:
    """TRY: join the BSM Try server, wait until connected, give the room 3 s, then send '/try <key> [skin]'.
    Pure state machine; the engine calls step() every 0.5 s with the server we are connected to."""

    SETTLE = 3.0
    TIMEOUT = 25.0

    def __init__(self, key: str, skin: str | None, server: tuple, now: float):
        self.command = ('/try %s %s' % (key, skin)) if skin else ('/try %s' % key)
        self.server = (str(server[0]), int(server[1]))
        self.t0 = now
        self.on_since: float | None = None
        self.state = 'joining'

    def step(self, connected: tuple | None, now: float) -> str:
        """-> 'wait' | 'send' (send self.command now) | 'fail'."""
        if self.state != 'joining':
            return 'wait'
        if connected is not None and (str(connected[0]), int(connected[1])) == self.server:
            if self.on_since is None:
                self.on_since = now
            elif now - self.on_since >= self.SETTLE:
                self.state = 'sent'
                return 'send'
            return 'wait'
        self.on_since = None
        if now - self.t0 > self.TIMEOUT:
            self.state = 'failed'
            return 'fail'
        return 'wait'


STRINGS.update({
    'All': ('Все', 'Tümü', 'الكل', 'Todo'),
    'Zone': ('Зона', 'Bölge', 'المنطقة', 'Zona'),
    'Skins': ('Скины', 'Kostümler', 'المظاهر', 'Skins'),
    'Effects': ('Эффекты', 'Efektler', 'التأثيرات', 'Efectos'),
    'Styles': ('Стили', 'Stiller', 'الأنماط', 'Estilos'),
    'Mine': ('Мои', 'Benim', 'الخاصة بي', 'Míos'),
    'Zone style': ('Стиль зоны', 'Bölge stili', 'نمط المنطقة', 'Estilo de zona'),
    'Zone colour': ('Цвет зоны', 'Bölge rengi', 'لون المنطقة', 'Color de zona'),
    'Skin': ('Скин', 'Kostüm', 'مظهر', 'Skin'),
    'Skin pack': ('Набор скинов', 'Kostüm paketi', 'حزمة مظاهر', 'Paquete de skins'),
    'Goal effect': ('Эффект гола', 'Gol efekti', 'تأثير الهدف', 'Efecto de gol'),
    'Kick effect': ('Эффект удара', 'Vuruş efekti', 'تأثير الركلة', 'Efecto de patada'),
    'Effect set': ('Набор эффектов', 'Efekt seti', 'مجموعة تأثيرات', 'Set de efectos'),
    'Message style': ('Стиль сообщений', 'Mesaj stili', 'نمط الرسائل', 'Estilo de mensajes'),
    'Profile decor': ('Декор профиля', 'Profil süsü', 'زينة الملف', 'Decoración de perfil'),
    'Not enough BSM \u20ac.': ('Недостаточно BSM €.', 'Yeterli BSM € yok.', 'رصيد BSM € غير كافٍ.',
                               'No tienes suficientes BSM €.'),
    'The price has just changed. Check it and try again.': (
        'Цена только что изменилась. Проверьте её и попробуйте снова.',
        'Fiyat az önce değişti. Kontrol edip tekrar deneyin.',
        'تغيّر السعر للتو. تحقّق منه وحاول مجددًا.',
        'El precio acaba de cambiar. Revísalo e inténtalo otra vez.'),
    'You already have this item.': ('Этот предмет у вас уже есть.', 'Bu eşya zaten sizde.',
                                    'هذا العنصر لديك بالفعل.', 'Ya tienes este objeto.'),
    'The shop is closed right now.': ('Магазин сейчас закрыт.', 'Mağaza şu anda kapalı.',
                                      'المتجر مغلق الآن.', 'La tienda está cerrada ahora.'),
    'This item is not for sale right now.': ('Этот предмет сейчас не продаётся.', 'Bu eşya şu anda satışta değil.',
                                             'هذا العنصر غير معروض للبيع الآن.',
                                             'Este objeto no está a la venta ahora.'),
    'Too many tries. Wait a minute.': ('Слишком много попыток. Подождите минуту.',
                                       'Çok fazla deneme. Bir dakika bekleyin.',
                                       'محاولات كثيرة. انتظر دقيقة.', 'Demasiados intentos. Espera un minuto.'),
    'Your BSM link has expired. Link your account again.': (
        'Привязка BSM устарела. Привяжите аккаунт снова.', 'BSM bağlantınızın süresi doldu. Hesabınızı yeniden bağlayın.',
        'انتهت صلاحية ربط BSM. اربط حسابك مجددًا.', 'Tu vínculo con BSM caducó. Vincula tu cuenta otra vez.'),
    'You do not have this item.': ('У вас нет этого предмета.', 'Bu eşya sizde yok.', 'لا تملك هذا العنصر.',
                                   'No tienes este objeto.'),
    'The shop could not do that right now. Try again later.': (
        'Магазин сейчас не смог это сделать. Попробуйте позже.', 'Mağaza bunu şu anda yapamadı. Sonra tekrar deneyin.',
        'تعذّر على المتجر تنفيذ ذلك الآن. حاول لاحقًا.', 'La tienda no pudo hacerlo ahora. Inténtalo más tarde.'),
    'Your BSM link is very new. Try again later today.': (
        'Привязка BSM совсем новая. Попробуйте позже сегодня.', 'BSM bağlantınız çok yeni. Bugün daha sonra deneyin.',
        'ربط BSM جديد جدًا. حاول لاحقًا اليوم.', 'Tu vínculo con BSM es muy reciente. Inténtalo más tarde hoy.'),
    'Play a match on a BSM server first.': ('Сначала сыграйте матч на сервере BSM.',
                                            'Önce bir BSM sunucusunda maç oynayın.',
                                            'العب مباراة على سيرفر BSM أولًا.',
                                            'Primero juega un partido en un servidor BSM.'),
    'Already claimed today.': ('Сегодня уже получено.', 'Bugün zaten alındı.', 'تم الاستلام اليوم بالفعل.',
                               'Ya lo reclamaste hoy.'),
})


# ==================================================================================================
# plugins/shop/engine.py: BSM Shop engine: catalog + balance from the site, buy / equip in the game, daily reward, TRY, store button.
# ==================================================================================================
SHOP_ID = 'bsm_shop'
SHOP_VERSION = '1.2.0'
BUY_RETRY = (1.5, 3.0, 6.0)       # seconds before asking about the same order again


def _missing(res: Any) -> bool:
    """The site has no such endpoint yet (or answers something that is not ours)."""
    if isinstance(res, NetError):
        return res.code in ('http_404', 'http_405', 'json')
    return not isinstance(res, dict)


class ShopEngine:
    def __init__(self, ctx: BsmContext):
        self.ctx = ctx
        self.catalog = Catalog()
        self.daily = Daily()
        self.loading = False
        self.loaded_at = 0.0
        self.error = ''
        self.busy = ''                  # key of the item being bought / equipped
        self._orders: dict = {}         # item key -> request id of an order whose result is not known
        self.revision = 0
        self.open_window: Callable[[Any], Any] | None = None     # set by the plugin class
        self._try: TryJoin | None = None
        self._try_timer: Any = None
        self._orig_store_call: Any = None
        self._hook_timer: Any = None
        self._prefs_file = os.path.join(ctx.dir, 'prefs.json')

    # ------------------------------------------------------------------ prefs
    def prefs(self) -> dict:
        d = read_json(self._prefs_file, {})
        return d if isinstance(d, dict) else {}

    def set_pref(self, key: str, value: Any) -> None:
        d = self.prefs()
        d[key] = value
        write_json(self._prefs_file, d)
        if key == 'store_button':
            self.hook_store_button()
        self.revision += 1

    def store_hook_on(self) -> bool:
        return not self.ctx.passive and bool(self.prefs().get('store_button', True))

    # ------------------------------------------------------------------ start
    def start(self) -> None:
        if self.ctx.passive:
            return
        # The game (re)fills its top-bar calls when its app mode starts, so the hook is checked every 2 s.
        self._hook_timer = bui.AppTimer(2.0, self.hook_store_button, repeat=True)
        babase.apptimer(20.0, self.daily_notice)
        on_link_change(SHOP_ID, lambda: None if link_busy() else self.refresh(force=True))

    def linked(self) -> bool:
        return bool(self.ctx.link_token())

    # ------------------------------------------------------------------ catalog
    def refresh(self, force: bool = False) -> None:
        if self.ctx.passive or self.loading:
            return
        if not force and self.catalog.items and time.time() - self.loaded_at < 60:
            return
        self.loading = True
        self.error = ''
        self.revision += 1
        if self.linked():
            self.ctx.site_json(SHOP_API_PATH, self._got_plugin_shop, auth=True)
        else:
            self._load_public()
        self.refresh_daily()

    def _got_plugin_shop(self, res: Any) -> None:
        if isinstance(res, dict) and res.get('ok') is not False and isinstance(res.get('items'), list):
            self._set_catalog(parse_catalog(res))
            return
        if isinstance(res, NetError) and res.code == 'http_401':
            self.error = error_text('bad_token')
        self._load_public()             # in-game buying not open yet: public catalog + balance

    def _load_public(self) -> None:
        def got(res: Any) -> None:
            if isinstance(res, dict) and isinstance(res.get('catalog'), list):
                cat = parse_catalog(res)
                cat.balance = self.catalog.balance
                self._set_catalog(cat)
                if self.linked():
                    self.ctx.site_json(ME_API_PATH, self._got_me, auth=True)
            else:
                self.loading = False
                self.error = tr('No connection to the BSM site. Try again later.')
                self.revision += 1
        self.ctx.site_json(SHOP_PUBLIC_PATH, got)

    def _got_me(self, res: Any) -> None:
        bal = balance_from_me(res)
        if bal is not None:
            self.catalog.balance = bal
            self.revision += 1

    def _set_catalog(self, cat: Catalog) -> None:
        self.catalog = cat
        self.loading = False
        self.loaded_at = time.time()
        self.revision += 1

    # ------------------------------------------------------------------ daily reward
    def refresh_daily(self, done: Callable[[], Any] | None = None) -> None:
        if not self.linked():
            self.daily = Daily()
            return

        def got(res: Any) -> None:
            self.daily = parse_daily(res) if isinstance(res, dict) else Daily()
            self.revision += 1
            if done is not None:
                done()
        self.ctx.site_json(DAILY_API_PATH, got, auth=True)

    def daily_notice(self) -> None:
        """Once a day, when the reward is waiting: one screen line (never a window)."""
        if self.ctx.passive or not self.linked():
            return
        today = time.strftime('%Y-%m-%d')
        if self.prefs().get('daily_told') == today:
            return

        def check() -> None:
            if self.daily.can_claim and self.prefs().get('daily_told') != today:
                self.set_pref('daily_told', today)
                say(tr('Daily BSM reward is ready: +%s. Open BSM Shop to claim it.') % format_eur(self.daily.amount),
                    'ok')
        self.refresh_daily(check)

    def claim_daily(self) -> None:
        if not self.linked():
            say(tr('Link your BSM account first (button at the top right).'), 'warn')
            return

        def got(res: Any) -> None:
            if isinstance(res, dict) and res.get('ok') is not False and res.get('claimed_today'):
                self.daily = parse_daily(res)
                bui.getsound('cashRegister').play()
                say(tr('Daily reward: day %d, +%s.') % (max(1, self.daily.streak), format_eur(self.daily.amount)),
                    'ok')
                self.ctx.site_json(ME_API_PATH, self._got_me, auth=True)
            else:
                reason = res.reason if isinstance(res, NetError) else str((res or {}).get('error') or '') \
                    if isinstance(res, dict) else ''
                say(tr(DAILY_ERRORS.get(reason, 'The daily reward could not be claimed now. Try again later.')),
                    'error')
            self.revision += 1
        self.ctx.site_json(DAILY_API_PATH, got, body={}, auth=True)

    # ------------------------------------------------------------------ buy / equip
    def open_site_shop(self) -> None:
        bui.open_url(site() + SHOP_WEB_PATH)

    def buy(self, item: ShopItem, origin: bui.Widget | None = None, skin: str | None = None) -> None:
        if self.busy:
            bui.getsound('error').play()
            return
        if not self.linked():
            say(tr('Link your BSM account first (button at the top right).'), 'warn')
            return
        if not self.catalog.in_game_buying:
            ask(tr('Buying in the game is not open yet. Buy it on bs.bsm.best?'), self.open_site_shop,
                ok_text=tr('Open the site'), origin=origin)
            return
        bal = self.catalog.balance
        if bal is not None and bal < item.price:
            ask(tr('%s costs %s, you have %s.') % (item.title(), format_eur(item.price), format_eur(bal)) + '\n'
                + tr('Get more BSM \u20ac on bs.bsm.best?'), self.open_site_shop, ok_text=tr('Open the site'),
                origin=origin)
            return
        text = tr('Buy %s (%s) for %s?') % (item.title(), item.kind_label(), format_eur(item.price))
        if item.days:
            text += '\n' + tr('It lasts %d days.') % item.days
        if bal is not None:
            text += '\n' + tr('Balance after: %s.') % format_eur(bal - item.price)
        if item.needs_pass:
            text += '\n' + tr('It works only with an active Season Pass.')
        # An order without a clear answer keeps its id: asking again finishes that order instead of paying twice.
        request_id = self._orders.get(item.key) or new_request_id()
        ask(text, lambda: self._do_buy(item, request_id, skin, item.needs_pass), ok_text=tr('Buy'), origin=origin)

    def _do_buy(self, item: ShopItem, request_id: str, skin: str | None, ack_pass: bool = False, tries: int = 0) -> None:
        self.busy = item.key
        self._orders[item.key] = request_id
        self.revision += 1

        def got(res: Any) -> None:
            good = isinstance(res, dict) and bool(res.get('ok'))
            body = (res.body or {}) if isinstance(res, NetError) else res if isinstance(res, dict) else {}
            reason = '' if good else str(body.get('error') or '')
            outcome = buy_outcome(good, res.code if isinstance(res, NetError) else '', reason)
            if outcome == 'unknown' and tries < len(BUY_RETRY):
                babase.apptimer(BUY_RETRY[tries], lambda: self._do_buy(item, request_id, skin, ack_pass, tries + 1))
                return
            self.busy = ''
            if outcome == 'unknown':
                say(tr('The site did not answer, so it is not clear if the purchase went through. Press Buy again: '
                       'you will not pay twice.'), 'warn')
                self.refresh(force=True)
                self.revision += 1
                return
            self._orders.pop(item.key, None)
            if 'balance_eur' in body:
                try:
                    self.catalog.balance = int(body['balance_eur'])
                except (TypeError, ValueError):
                    pass
            if outcome == 'ok':
                item.owned = True
                bui.getsound('cashRegister').play()
                say(tr('%s is yours.') % item.title(), 'ok')
                self.refresh(force=True)
                if not item.equipped:
                    ask(tr('Use %s now?') % item.title(), lambda: self.equip(item), ok_text=tr('Use'),
                        cancel_text=tr('Later'))
            elif outcome == 'closed':
                self.catalog.in_game_buying = False
                say(tr('Buying in the game is not open yet. Nothing was charged.'), 'warn')
            elif reason == 'needs_pass' and not ack_pass:
                item.needs_pass = True
                ask(tr('It works only with an active Season Pass.') + '\n' + tr('Buy it anyway?'),
                    lambda: self._do_buy(item, new_request_id(), skin, True), ok_text=tr('Buy'))
            else:
                say(error_text(reason), 'error')
                if reason in ('price_changed', 'owned', 'not_for_sale'):
                    self.refresh(force=True)
            self.revision += 1
        self.ctx.site_json(SHOP_BUY_PATH, got, body=buy_body(item, request_id, skin, ack_pass), auth=True)

    def equip(self, item: ShopItem, on: bool = True, origin: bui.Widget | None = None, skin: str | None = None) -> None:
        if self.busy:
            return
        if on and skin is None and item.kind == 'skin_pack' and len(item.skins) > 1 and self.catalog.in_game_buying:
            popup_menu(origin if origin else (0.0, 0.0), [(s, s) for s in item.skins[:24]],     # which skin of the pack
                       lambda s: self.equip(item, True, skin=s), width=240)
            return
        if not self.catalog.in_game_buying:
            say(tr('Equipping in the game is not open yet. Use bs.bsm.best for now.'), 'warn')
            return
        self.busy = item.key
        self.revision += 1

        def got(res: Any) -> None:
            self.busy = ''
            if isinstance(res, dict) and res.get('ok'):
                for other in self.catalog.items:
                    if on and other.kind == item.kind and other is not item:
                        other.equipped = False
                item.equipped = on
                bui.getsound('gunCocking').play()
                say((tr('%s is on.') if on else tr('%s is off.')) % item.title(), 'ok')
                eq = res.get('equipped')
                if isinstance(eq, dict):
                    keys = {str(v) for v in eq.values() if v}
                    for it in self.catalog.items:
                        it.equipped = it.key in keys
            elif _missing(res):
                say(tr('Equipping in the game is not open yet. Use bs.bsm.best for now.'), 'warn')
            else:
                reason = res.reason if isinstance(res, NetError) else str((res or {}).get('error') or '')
                say(error_text(reason), 'error')
            self.revision += 1
        path = SHOP_EQUIP_PATH if on else SHOP_UNEQUIP_PATH
        body = {'key': item.key}
        if on and item.kind == 'skin_pack' and (skin or item.skins):
            body['skin'] = skin or item.skins[0]
        self.ctx.site_json(path, got, body=body, auth=True)

    # ------------------------------------------------------------------ TRY
    def try_item(self, item: ShopItem, skin: str | None = None, origin: bui.Widget | None = None) -> None:
        if not signed_in():
            say(tr('Sign in to a game account first.'), 'warn')
            return
        info = host_info()
        here = (str(info.address or ''), int(info.port)) if info is not None and info.port else None
        if here == BSM_TRY_SERVER:
            send_chat(TryJoin(item.key, skin, BSM_TRY_SERVER, time.time()).command)
            say(tr('Trying it now: 5 minutes, nothing is charged.'), 'ok')
            return
        if here is not None:
            ask(tr('TRY moves you to the BSM Try server and puts %s on you for 5 minutes. Leave %s?')
                % (item.title(), str(info.name or here[0])), lambda: self._start_try(item, skin),
                ok_text=tr('Try'), origin=origin)
            return
        self._start_try(item, skin)

    def _start_try(self, item: ShopItem, skin: str | None) -> None:
        self._try = TryJoin(item.key, skin, BSM_TRY_SERVER, time.time())
        say(tr('Joining the BSM Try server...'))
        join_server(*BSM_TRY_SERVER)
        self._try_timer = bui.AppTimer(0.5, self._try_tick, repeat=True)

    def _try_tick(self) -> None:
        job = self._try
        if job is None:
            self._try_timer = None
            return
        info = host_info()
        here = (str(info.address or ''), int(info.port)) if info is not None and info.port else None
        act = job.step(here, time.time())
        if act == 'send':
            send_chat(job.command)
            say(tr('Trying it now: 5 minutes, nothing is charged.'), 'ok')
        elif act == 'fail':
            say(tr('Could not reach the BSM Try server. Try again later.'), 'error')
        if act in ('send', 'fail'):
            self._try = None
            self._try_timer = None

    # ------------------------------------------------------------------ the game's store button
    def hook_store_button(self) -> None:
        """With the option on, the game's store button (top right) asks: BSM Shop or the game's store."""
        try:
            ui = bui.app.ui_v1
            elem = ui.RootUIElement.STORE_BUTTON
            cur = ui.root_ui_calls.get(elem)
            ours = self._store_pressed
            if self.store_hook_on():
                if cur is not None and cur != ours:
                    self._orig_store_call = cur
                    ui.root_ui_calls[elem] = ours
            elif cur == ours and self._orig_store_call is not None:
                ui.root_ui_calls[elem] = self._orig_store_call
        except Exception:
            pass

    def _store_pressed(self) -> None:
        btn = bui.get_special_widget('store_button')
        if not self.store_hook_on():
            self.open_game_store()
            return
        popup_menu(btn, [('bsm', tr('BSM Shop')), ('game', tr('Game store'))], self._store_choice, width=230)

    def _store_choice(self, choice: str) -> None:
        if choice == 'bsm' and self.open_window is not None:
            self.open_window(bui.get_special_widget('store_button'))
        else:
            self.open_game_store()

    def open_game_store(self) -> None:
        call = self._orig_store_call
        if call is None:
            try:
                call = bui.app.ui_v1.root_ui_calls.get(bui.app.ui_v1.RootUIElement.STORE_BUTTON)
                if call == self._store_pressed:
                    call = None
            except Exception:
                call = None
        if call is not None:
            call()
        else:
            bui.getsound('error').play()


STRINGS.update({
    'Daily BSM reward is ready: +%s. Open BSM Shop to claim it.': (
        'Ежедневная награда BSM готова: +%s. Откройте BSM Shop, чтобы забрать её.',
        'Günlük BSM ödülü hazır: +%s. Almak için BSM Shop\'u açın.',
        'مكافأة BSM اليومية جاهزة: +%s. افتح BSM Shop لاستلامها.',
        'La recompensa diaria de BSM está lista: +%s. Abre BSM Shop para reclamarla.'),
    'Link your BSM account first (button at the top right).': (
        'Сначала привяжите аккаунт BSM (кнопка справа вверху).', 'Önce BSM hesabınızı bağlayın (sağ üstteki düğme).',
        'اربط حساب BSM أولًا (الزر أعلى اليمين).', 'Primero vincula tu cuenta BSM (botón de arriba a la derecha).'),
    'Daily reward: day %d, +%s.': ('Ежедневная награда: день %d, +%s.', 'Günlük ödül: %d. gün, +%s.',
                                   'المكافأة اليومية: اليوم %d، +%s.', 'Recompensa diaria: día %d, +%s.'),
    'The daily reward could not be claimed now. Try again later.': (
        'Сейчас не удалось получить награду. Попробуйте позже.', 'Günlük ödül şu anda alınamadı. Sonra deneyin.',
        'تعذّر استلام المكافأة اليومية الآن. حاول لاحقًا.',
        'No se pudo reclamar la recompensa diaria ahora. Inténtalo más tarde.'),
    'Buying in the game is not open yet. Buy it on bs.bsm.best?': (
        'Покупки в игре пока не открыты. Купить на bs.bsm.best?', 'Oyun içi satın alma henüz açık değil. bs.bsm.best\'te satın alınsın mı?',
        'الشراء داخل اللعبة غير متاح بعد. هل تشتريه من bs.bsm.best؟',
        'La compra en el juego aún no está abierta. ¿Comprarlo en bs.bsm.best?'),
    'Open the site': ('Открыть сайт', 'Siteyi aç', 'افتح الموقع', 'Abrir el sitio'),
    '%s costs %s, you have %s.': ('%s стоит %s, у вас %s.', '%s fiyatı %s, sizde %s var.',
                                  'سعر %s هو %s، ولديك %s.', '%s cuesta %s, tienes %s.'),
    'Get more BSM \u20ac on bs.bsm.best?': ('Получить больше BSM € на bs.bsm.best?',
                                           'bs.bsm.best\'te daha fazla BSM € alınsın mı?',
                                           'هل تحصل على المزيد من BSM € من bs.bsm.best؟',
                                           '¿Conseguir más BSM € en bs.bsm.best?'),
    'Buy %s (%s) for %s?': ('Купить %s (%s) за %s?', '%s (%s) %s karşılığında satın alınsın mı?',
                            'شراء %s (%s) مقابل %s؟', '¿Comprar %s (%s) por %s?'),
    'It lasts %d days.': ('Действует %d дн.', '%d gün geçerli.', 'صالح لمدة %d يومًا.', 'Dura %d días.'),
    'Balance after: %s.': ('Баланс после покупки: %s.', 'Sonraki bakiye: %s.', 'الرصيد بعد الشراء: %s.',
                           'Saldo después: %s.'),
    'Buy': ('Купить', 'Satın al', 'شراء', 'Comprar'),
    '%s is yours.': ('%s теперь ваш.', '%s artık sizin.', '%s أصبح لك.', '%s ya es tuyo.'),
    'Use %s now?': ('Включить %s сейчас?', '%s şimdi kullanılsın mı?', 'استخدام %s الآن؟', '¿Usar %s ahora?'),
    'Use': ('Включить', 'Kullan', 'استخدام', 'Usar'),
    'Buying in the game is not open yet. Nothing was charged.': (
        'Покупки в игре пока не открыты. Ничего не списано.', 'Oyun içi satın alma henüz açık değil. Ücret alınmadı.',
        'الشراء داخل اللعبة غير متاح بعد. لم يُخصم شيء.',
        'La compra en el juego aún no está abierta. No se cobró nada.'),
    'The site did not answer, so it is not clear if the purchase went through. Press Buy again: you will not pay twice.': (
        'Сайт не ответил, поэтому неясно, прошла ли покупка. Нажмите «Купить» ещё раз: дважды не спишется.',
        'Site yanıt vermedi, satın almanın olup olmadığı belli değil. Tekrar Satın al\'a basın: iki kez ödemezsiniz.',
        'لم يرد الموقع، لذا لا يُعرف هل تم الشراء. اضغط شراء مرة أخرى: لن تدفع مرتين.',
        'El sitio no respondió y no se sabe si la compra se hizo. Pulsa Comprar otra vez: no pagarás dos veces.'),
    'It works only with an active Season Pass.': (
        'Работает только с активным Season Pass.', 'Yalnızca etkin bir Season Pass ile çalışır.',
        'يعمل فقط مع Season Pass مفعّل.', 'Solo funciona con un Season Pass activo.'),
    'Buy it anyway?': ('Всё равно купить?', 'Yine de satın alınsın mı?', 'الشراء على أي حال؟', '¿Comprar de todos modos?'),
    'Pick a skin first.': ('Сначала выберите скин.', 'Önce bir görünüm seçin.', 'اختر مظهرًا أولًا.', 'Elige primero un aspecto.'),
    'Equipping in the game is not open yet. Use bs.bsm.best for now.': (
        'Надевать предметы в игре пока нельзя. Пока используйте bs.bsm.best.',
        'Oyun içinde kuşanma henüz açık değil. Şimdilik bs.bsm.best\'i kullanın.',
        'التجهيز داخل اللعبة غير متاح بعد. استخدم bs.bsm.best حاليًا.',
        'Equipar en el juego aún no está abierto. Por ahora usa bs.bsm.best.'),
    '%s is on.': ('%s включён.', '%s açık.', 'تم تفعيل %s.', '%s activado.'),
    '%s is off.': ('%s выключен.', '%s kapalı.', 'تم إيقاف %s.', '%s desactivado.'),
    'Trying it now: 5 minutes, nothing is charged.': (
        'Примерка: 5 минут, бесплатно.', 'Deneniyor: 5 dakika, ücret alınmaz.', 'التجربة الآن: 5 دقائق، دون أي خصم.',
        'Probándolo: 5 minutos, no se cobra nada.'),
    'TRY moves you to the BSM Try server and puts %s on you for 5 minutes. Leave %s?': (
        'TRY перенесёт вас на сервер BSM Try и наденет %s на 5 минут. Покинуть %s?',
        'TRY sizi BSM Try sunucusuna götürür ve %s\'i 5 dakika üzerinize giydirir. %s terk edilsin mi?',
        'تنقلك TRY إلى سيرفر BSM Try وتضع عليك %s لمدة 5 دقائق. هل تغادر %s؟',
        'TRY te lleva al servidor BSM Try y te pone %s durante 5 minutos. ¿Salir de %s?'),
    'Try': ('Примерить', 'Dene', 'جرّب', 'Probar'),
    'Joining the BSM Try server...': ('Подключение к серверу BSM Try...', 'BSM Try sunucusuna bağlanılıyor...',
                                      'جارٍ الانضمام إلى سيرفر BSM Try...', 'Entrando al servidor BSM Try...'),
    'Could not reach the BSM Try server. Try again later.': (
        'Не удалось подключиться к серверу BSM Try. Попробуйте позже.',
        'BSM Try sunucusuna ulaşılamadı. Sonra tekrar deneyin.',
        'تعذّر الوصول إلى سيرفر BSM Try. حاول لاحقًا.',
        'No se pudo llegar al servidor BSM Try. Inténtalo más tarde.'),
    'BSM Shop': ('BSM Shop', 'BSM Shop', 'BSM Shop', 'BSM Shop'),
    'Game store': ('Магазин игры', 'Oyun mağazası', 'متجر اللعبة', 'Tienda del juego'),
})


# ==================================================================================================
# plugins/shop/ui.py: BSM Shop window: balance, daily reward, tabs, items with Try / Buy / Use.
# ==================================================================================================
_SHOP_ENGINE: list = [None]      # the one ShopEngine of this game run (set by the plugin class)
_SHOP_TAB: list = ['all']


def shop_engine() -> ShopEngine:
    return _SHOP_ENGINE[0]


class ShopWindow(BsmWindow):
    """Plugins -> BSM Shop -> Settings, or the game's store button -> BSM Shop."""

    TITLE = 'BSM Shop'

    def __init__(self, transition: str | None = 'in_right', origin_widget: bui.Widget | None = None):
        self._shown: Any = None
        super().__init__(transition=transition, origin_widget=origin_widget)
        self._poll_timer = bui.AppTimer(0.3, bui.WeakCallStrict(self._poll), repeat=True)
        eng = shop_engine()
        if not eng.ctx.passive:
            eng.refresh()

    def _signature(self) -> tuple:
        eng = shop_engine()
        return (eng.revision, eng.ctx.update is not None, eng.ctx.update_installed, bool(eng.ctx.link_token()),
                _SHOP_TAB[0])

    def _poll(self) -> None:
        if self.alive() and self._signature() != self._shown:
            self.refresh()

    # ------------------------------------------------------------------ rows
    def rows(self) -> list:
        eng = shop_engine()
        ctx = eng.ctx
        self._shown = self._signature()
        rows: list = []
        if ctx.passive:
            rows.append(self.row_passive(tr('a shop')))
            return rows + self.rows_about(ctx)
        cat = eng.catalog
        linked = eng.linked()
        # balance + daily reward
        if linked:
            bal = format_eur(cat.balance) if cat.balance is not None else '...'
            rows.append(self.row_line('balance', tr('Your balance'), right=bal, right_color=(1.0, 0.85, 0.35),
                                      buttons=[(tr('Get BSM \u20ac'), eng.open_site_shop, 'second')], height=50))
            rows.append(self._row_daily())
        else:
            rows.append(self.row_info(tr('Link your BSM account (button at the top right) to see your balance, buy in '
                                         'the game and claim the daily reward.'), color=COLOR_ROW_WARN, scale=0.7))
        if not cat.open and cat.items:
            rows.append(self.row_info(tr('The shop is closed right now.'), color=COLOR_ROW_WARN, scale=0.75))
        counts = cat.counts()
        tabs = [(key, tr(label)) for key, label, _k in CATEGORIES
                if key == 'all' or counts.get(key) or (key == 'owned' and cat.in_game_buying and linked)]
        if _SHOP_TAB[0] not in [t[0] for t in tabs]:
            _SHOP_TAB[0] = 'all'
        rows.append(self.row_tabs('tab', tabs, _SHOP_TAB[0], self._tab_picked))
        items = cat.visible(_SHOP_TAB[0])
        if eng.loading and not cat.items:
            rows.append(self.row_info(tr('Loading the shop...'), color=COLOR_ROW_DIM, scale=0.75))
        elif eng.error and not cat.items:
            rows.append(self.row_info(eng.error, color=(1.0, 0.3, 0.3), scale=0.75))
        elif not items:
            rows.append(self.row_info(tr('Nothing here yet.'), color=COLOR_ROW_DIM, scale=0.75))
        for index, item in enumerate(items):
            rows.append(self._row_item(index, item))
        rows.append(self.row_space(6.0))
        note = tr('BSM \u20ac are earned by playing on BSM servers. Payments with real money stay on bs.bsm.best.')
        if not cat.in_game_buying and cat.items:
            note = tr('Buying in the game opens soon; for now Buy takes you to bs.bsm.best.') + ' ' + note
        rows.append(self.row_info(note, color=COLOR_ROW_DIM, scale=0.62))
        rows.append(self.row_check('storebtn', tr('The store button (top right) offers BSM Shop'),
                                   eng.store_hook_on(), lambda v: eng.set_pref('store_button', bool(v))))
        return rows + self.rows_about(ctx)

    def _row_daily(self):
        eng = shop_engine()
        d = eng.daily
        if d.can_claim:
            return self.row_line('daily', tr('Daily reward'), sub=tr('Day %d') % max(1, d.streak),
                                 right='+' + format_eur(d.amount), right_color=COLOR_ROW_ON,
                                 buttons=[(tr('Claim'), eng.claim_daily, 'go')], height=54)
        if d.known:
            hours = hours_until(d.next_at)
            sub = tr('Next one in %d h') % hours if hours else tr('Come back tomorrow')
            return self.row_line('daily', tr('Daily reward'), sub=sub, right=tr('Claimed'),
                                 right_color=COLOR_ROW_DIM, height=54)
        return self.row_line('daily', tr('Daily reward'), sub=tr('Checking...'), height=54)

    def _row_item(self, index: int, item: ShopItem):
        eng = shop_engine()
        busy = eng.busy == item.key
        sub_bits = [item.kind_label()]
        if item.skins and item.kind == 'skin_pack':
            sub_bits.append(tr('%d skins') % len(item.skins))
        if item.days:
            sub_bits.append(tr('%d days') % item.days)
        left = days_left(item)
        if item.owned and left is not None:
            sub_bits.append(tr('%d days left') % left)
        buttons: list = []
        if item.can_try:
            buttons.append((tr('Try'), lambda btn: self._try(item, btn), 'second'))
        if busy:
            buttons.append(('...', lambda: None, 'off'))
        elif item.owned and eng.catalog.in_game_buying:
            if item.equipped:
                buttons.append((tr('Take off'), lambda: eng.equip(item, False), 'plain'))
            else:
                buttons.append((tr('Use'), lambda btn: eng.equip(item, True, origin=btn), 'go'))
        else:
            buttons.append((tr('Buy'), lambda btn: eng.buy(item, origin=btn), 'go'))
        if item.equipped:
            right, right_color, right_sub = tr('In use'), COLOR_ROW_ON, ''
        elif item.owned:
            right, right_color, right_sub = tr('Yours'), COLOR_ROW_ON, ''
        else:
            right, right_color = format_eur(item.price), (1.0, 0.85, 0.35)
            right_sub = ('-%d%%  %s' % (item.sale_pct, format_eur(item.list_price))) if item.sale_pct else ''
        return self.row_line('item%d' % index, item.title(), sub=' \u00b7 '.join(sub_bits), buttons=buttons,
                             right=right, right_color=right_color, right_sub=right_sub,
                             title_color=TIER_COLORS.get(item.tier, COLOR_ROW_TEXT), height=60)

    # ------------------------------------------------------------------ actions
    def _tab_picked(self, key: str) -> None:
        _SHOP_TAB[0] = key
        self.refresh()

    def _try(self, item: ShopItem, btn: bui.Widget) -> None:
        eng = shop_engine()
        if item.kind == 'skin_pack' and len(item.skins) > 1:
            popup_menu(btn, [(s, s) for s in item.skins[:24]], lambda skin: eng.try_item(item, skin, origin=btn),
                       width=240)
            return
        eng.try_item(item, item.skins[0] if item.kind == 'skin' and item.skins else None, origin=btn)


STRINGS.update({
    'a shop': ('магазин', 'bir mağaza', 'متجرًا', 'una tienda'),
    'Your balance': ('Ваш баланс', 'Bakiyeniz', 'رصيدك', 'Tu saldo'),
    'Get BSM \u20ac': ('Пополнить', 'BSM € al', 'احصل على BSM €', 'Conseguir BSM €'),
    'Link your BSM account (button at the top right) to see your balance, buy in the game and claim the daily reward.': (
        'Привяжите аккаунт BSM (кнопка справа вверху), чтобы видеть баланс, покупать в игре и получать ежедневную награду.',
        'Bakiyenizi görmek, oyunda satın almak ve günlük ödülü almak için BSM hesabınızı bağlayın (sağ üstteki düğme).',
        'اربط حساب BSM (الزر أعلى اليمين) لرؤية رصيدك والشراء داخل اللعبة واستلام المكافأة اليومية.',
        'Vincula tu cuenta BSM (botón de arriba a la derecha) para ver tu saldo, comprar en el juego y reclamar la recompensa '
        'diaria.'),
    'Loading the shop...': ('Загрузка магазина...', 'Mağaza yükleniyor...', 'جارٍ تحميل المتجر...',
                            'Cargando la tienda...'),
    'Nothing here yet.': ('Здесь пока пусто.', 'Burada henüz bir şey yok.', 'لا شيء هنا بعد.', 'Aún no hay nada aquí.'),
    'BSM \u20ac are earned by playing on BSM servers. Payments with real money stay on bs.bsm.best.': (
        'BSM € зарабатываются игрой на серверах BSM. Оплата реальными деньгами — только на bs.bsm.best.',
        'BSM € BSM sunucularında oynayarak kazanılır. Gerçek parayla ödemeler bs.bsm.best\'te kalır.',
        'تُكسب BSM € باللعب على سيرفرات BSM. الدفع بالمال الحقيقي يبقى على bs.bsm.best.',
        'Los BSM € se ganan jugando en servidores BSM. Los pagos con dinero real siguen en bs.bsm.best.'),
    'Buying in the game opens soon; for now Buy takes you to bs.bsm.best.': (
        'Покупки в игре скоро откроются; пока «Купить» ведёт на bs.bsm.best.',
        'Oyun içi satın alma yakında açılıyor; şimdilik Satın al sizi bs.bsm.best\'e götürür.',
        'الشراء داخل اللعبة قريبًا؛ حاليًا يأخذك زر الشراء إلى bs.bsm.best.',
        'La compra en el juego abre pronto; por ahora Comprar te lleva a bs.bsm.best.'),
    'The store button (top right) offers BSM Shop': (
        'Кнопка магазина (справа вверху) предлагает BSM Shop', 'Mağaza düğmesi (sağ üst) BSM Shop\'u sunar',
        'زر المتجر (أعلى اليمين) يعرض BSM Shop', 'El botón de tienda (arriba a la derecha) ofrece BSM Shop'),
    'Daily reward': ('Ежедневная награда', 'Günlük ödül', 'المكافأة اليومية', 'Recompensa diaria'),
    'Day %d': ('День %d', '%d. gün', 'اليوم %d', 'Día %d'),
    'Claim': ('Забрать', 'Al', 'استلام', 'Reclamar'),
    'Next one in %d h': ('Следующая через %d ч', 'Sonraki %d sa sonra', 'التالية بعد %d ساعة',
                         'La siguiente en %d h'),
    'Come back tomorrow': ('Возвращайтесь завтра', 'Yarın tekrar gelin', 'عد غدًا', 'Vuelve mañana'),
    'Claimed': ('Получено', 'Alındı', 'تم الاستلام', 'Reclamado'),
    'Checking...': ('Проверка...', 'Kontrol ediliyor...', 'جارٍ التحقق...', 'Comprobando...'),
    '%d skins': ('скинов: %d', '%d kostüm', '%d مظاهر', '%d skins'),
    '%d days': ('%d дн.', '%d gün', '%d يومًا', '%d días'),
    '%d days left': ('осталось %d дн.', '%d gün kaldı', 'بقي %d يومًا', 'quedan %d días'),
    'Take off': ('Снять', 'Çıkar', 'إزالة', 'Quitar'),
    'In use': ('Включено', 'Kullanımda', 'قيد الاستخدام', 'En uso'),
    'Yours': ('Ваше', 'Sizin', 'لك', 'Tuyo'),
})


# ==================================================================================================
# plugins/shop/plugin.py: BSM Shop: the plugin class (entry point the game loads).
# ==================================================================================================
def _open_shop_aux(origin: bui.Widget | None) -> None:
    """From the store button: open as a side window, the way the game opens its own store."""
    open_side_window(ShopWindow, lambda: ShopWindow(origin_widget=origin))


# ba_meta export babase.Plugin
class BsmShop(babase.Plugin):
    """BSM Shop: BSM items for BSM euros, daily reward, and TRY on the BSM Try server."""

    def on_app_running(self) -> None:
        ctx = BsmContext(SHOP_ID, SHOP_VERSION, __file__)
        engine = ShopEngine(ctx)
        engine.open_window = _open_shop_aux
        _SHOP_ENGINE[0] = engine
        ctx.coexistence_notice()
        engine.start()
        if not ctx.passive:
            offer_link(ctx)
            offer_family(ctx)
            babase.apptimer(53.0, lambda: check_for_update(ctx))
            self._update_timer = babase.AppTimer(6 * 3600.0, lambda: check_for_update(ctx), repeat=True)

    def has_settings_ui(self) -> bool:
        return True

    def show_settings_ui(self, source_widget=None) -> None:
        del source_widget
        if _SHOP_ENGINE[0] is None:
            bui.getsound('error').play()
            return
        open_plugin_window(lambda: ShopWindow(transition='in_right'))
