# ba_meta require api 9
# bsm-plugin: bsm_resources 1.3.2 
"""BSM Resources: BSM resource packs (stadium, goals, ball, grass) as one list of ticks.

Settings > Advanced > Plugins > BSM Resources > Settings. Every pack is signed by BSM (Ed25519) and each file
is checked (size + sha256) before it is written; the game's original files are backed up once and can be
restored at any time.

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
import urllib.parse
import urllib.request
from typing import Any, Callable

import _babase
import babase
import bascenev1 as bs
import bauiv1 as bui
from bauiv1lib.confirm import ConfirmWindow


# ==================================================================================================
# common/meta.py: Constants shared by all BSM plugins. Pure Python: no game imports.
# ==================================================================================================
# The BSM site. Every network call goes to this origin only (BSM Plugins also reads the community catalog on GitHub).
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
    return write_plugin(data, path)


def write_plugin(data: bytes, path: str) -> str:
    """Put a checked download in the place of a plugin file (the old one is kept as <path>.prev). 'ok' or the reason."""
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

        self._title_text_x, self._title_text_y = self._width * 0.5, yoffs - (42 if small else 30)
        self._title_text = bui.textwidget(
            parent=self._root_widget, position=(self._title_text_x, self._title_text_y),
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
# plugins/resources/packs.py: BSM Resources: resource packs, the signed pack list, pack status. Pure Python: no game imports.
# ==================================================================================================
PACKS_API_PATH = '/api/plugin/packs/'
LEGACY_ASSETS_API_PATH = '/api/plugin/assets/'

MAX_FILE_BYTES = 16 * 1024 * 1024
MAX_PACK_FILES = 64
MAX_PACKS = 64
MAX_OPTIONS = 8
TEXTURE_EXTS = ('dds', 'ktx', 'pvr', 'ktx2')       # ktx2: BombSquad 1.8+, every device

# Only asset files, only inside the game's asset folders. Never Python, never data files.
TARGET_RE = re.compile(r'^(textures|textures2|meshes|meshes2|audio|audio2)/([A-Za-z0-9_]{1,64})\.'
                       r'(dds|ktx2|ktx|pvr|bob|cob|ogg)$')
_TARGET_KIND = {'dds': 'textures', 'ktx2': 'textures', 'ktx': 'textures', 'pvr': 'textures', 'bob': 'meshes', 'cob': 'meshes',
                'ogg': 'audio'}
_PACK_ID_RE = re.compile(r'^[a-z0-9_]{1,32}$')
_SHA_RE = re.compile(r'^[0-9a-f]{64}$')

# Packs the plugin knows by name (English; translated in the UI). The server may publish more at any time:
# unknown ids are shown with the names the signed list carries.
KNOWN_PACKS = (
    ('arena_stadium', 'BSM Arena stadium', 'Stands, crowd and pitch of the BSM football arena.'),
    ('goals', 'Goals', 'New goal posts and nets.'),
    ('ball', 'Ball', 'A new match ball. Pick one.'),
    ('grass', 'Grass', 'Realistic checkered grass on football servers.'),
    ('hud', 'Scoreboard', 'The BSM scoreboard on football servers.'),
)
# Later packs (basketball, volleyball arenas, ...) need no plugin update: they appear as soon as the signed pack
# list names them, with the names it carries.

# How the old asset bundle maps to packs: bundle file name -> target inside the game's ba_data folder.
LEGACY_PACKS = {
    'arena_stadium': {
        'hockeyStadiumStands.bob': 'meshes/hockeyStadiumStands.bob',
        'lakeFrigidReflections.dds': 'textures/lakeFrigidReflections.dds',
        'hockeyStadium.dds': 'textures/hockeyStadium.dds',
    },
}

# Pack status
ST_SOON = 'soon'                # known pack, not published yet
ST_DEVICE = 'device'            # published, but no files for this device (texture format)
ST_NOT_INSTALLED = 'none'
ST_INSTALLED = 'installed'
ST_UPDATE = 'update'            # an older version of the pack is in place


def valid_target(target: str) -> bool:
    """True for 'textures/name.dds'-style paths the plugin is allowed to write."""
    m = TARGET_RE.match(str(target or ''))
    return bool(m) and m.group(1).rstrip('2') == _TARGET_KIND[m.group(3)]


class PackFile:
    def __init__(self, target: str, sha256: str, size: int, url: str):
        self.target = target
        self.sha256 = sha256
        self.size = size
        self.url = url

    @property
    def ext(self) -> str:
        return self.target.rsplit('.', 1)[1]

    @property
    def stem(self) -> str:
        return self.target.rsplit('.', 1)[0]


class Pack:
    def __init__(self, pack_id: str, version: int, name=None, desc=None, files: list | None = None,
                 group: str | None = None, option_name=None, needs_restart: bool = False):
        self.id = pack_id
        self.version = version
        self.name = name            # str | {'en': ...} | None (None: use the known English name)
        self.desc = desc
        self.files: list[PackFile] = files or []
        self.group = group          # options of one pack share the group (= the pack id); None: a plain pack
        self.option_name = option_name
        self.needs_restart = needs_restart      # the game shows it only after a restart
        self.waits = False                      # True: no BSM server draws it yet

    def files_for(self, tex_ext: str | None) -> list[PackFile] | None:
        """The files to install on a device whose textures use tex_ext ('dds' on PC, 'ktx' on Android).
        None when the pack has no complete set for this device."""
        if not self.files or tex_ext not in TEXTURE_EXTS:
            return None
        out: list[PackFile] = []
        tex_groups: dict[str, PackFile | None] = {}
        for f in self.files:
            if f.ext in TEXTURE_EXTS:
                if f.ext == tex_ext:
                    tex_groups[f.stem] = f
                else:
                    tex_groups.setdefault(f.stem, None)
            else:
                out.append(f)
        if any(v is None for v in tex_groups.values()):
            return None
        out.extend(v for v in tex_groups.values() if v is not None)
        return sorted(out, key=lambda f: f.target)

    def all_hashes(self) -> set:
        return {f.sha256 for f in self.files}


class Catalog:
    """A verified list of packs. source: 'packs' (new signed list) | 'legacy' (old bundle) | 'none'."""

    def __init__(self, packs: list | None = None, serial: int = 0, source: str = 'none'):
        self.packs: list[Pack] = packs or []
        self.serial = serial
        self.source = source

    def get(self, pack_id: str) -> Pack | None:
        for p in self.packs:
            if p.id == pack_id:
                return p
        return None

    def all_hashes(self) -> set:
        out: set = set()
        for p in self.packs:
            out |= p.all_hashes()
        return out

    def target_hashes(self) -> set:
        """{(target, sha256)} of every file of every pack: what a pack file looks like at each target."""
        return {(f.target, f.sha256) for p in self.packs for f in p.files}


def _parse_file(d) -> PackFile | None:
    if not isinstance(d, dict):
        return None
    target = str(d.get('path') or '')
    sha = str(d.get('sha256') or '').lower()
    url = str(d.get('url') or '')
    try:
        size = int(d.get('size'))
    except (TypeError, ValueError):
        return None
    if not valid_target(target) or not _SHA_RE.match(sha) or not url or not 0 < size <= MAX_FILE_BYTES:
        return None
    return PackFile(target, sha, size, url)


def _parse_files(raw_files) -> list | None:
    if not isinstance(raw_files, list) or not 0 < len(raw_files) <= MAX_PACK_FILES:
        return None
    files = [_parse_file(f) for f in raw_files]
    if any(f is None for f in files):
        return None
    targets = [f.target for f in files]
    if len(set(targets)) != len(targets):
        return None
    return files


def _text(value):
    return value if isinstance(value, (str, dict)) else None


def _parse_pack(d) -> list:
    """One pack of the signed list -> [Pack] (one per option for a pack with options). Anything odd in it
    and the whole pack is left out ([])."""
    if not isinstance(d, dict):
        return []
    pack_id = str(d.get('id') or '')
    try:
        version = int(d.get('version'))
    except (TypeError, ValueError):
        return []
    if not _PACK_ID_RE.match(pack_id) or version < 1:
        return []
    name, desc, restart = _text(d.get('name')), _text(d.get('desc')), bool(d.get('needs_restart'))
    options = d.get('options')
    if options is None:
        files = _parse_files(d.get('files'))
        return [Pack(pack_id, version, name, desc, files, needs_restart=restart)] if files else []
    if not isinstance(options, list) or not 0 < len(options) <= MAX_OPTIONS:
        return []
    out: list[Pack] = []
    for opt in options:
        if not isinstance(opt, dict) or not _PACK_ID_RE.match(str(opt.get('id') or '')):
            return []
        files = _parse_files(opt.get('files'))
        if not files:
            return []
        try:
            opt_version = int(opt.get('version', version))
        except (TypeError, ValueError):
            return []
        out.append(Pack('%s.%s' % (pack_id, opt['id']), max(1, opt_version), name, desc, files, group=pack_id,
                        option_name=_text(opt.get('name')) or str(opt['id']),
                        needs_restart=bool(opt.get('needs_restart', restart))))
    if len({p.id for p in out}) != len(out):
        return []
    return out


def catalog_from_packs_answer(resp, pubkey_hex: str, min_serial: int = 0) -> Catalog:
    """Verify and read an answer of /api/plugin/packs/. Raises SignedError.
    min_serial: the newest list this device has already accepted; an older (replayed) list is refused."""
    doc = open_signed(resp, KIND_PACKS, pubkey_hex)
    try:
        serial = int(doc.get('serial'))
    except (TypeError, ValueError):
        raise SignedError('bad pack list') from None
    if serial < min_serial:
        raise SignedError('older pack list')
    raw = doc.get('packs')
    if not isinstance(raw, list) or len(raw) > MAX_PACKS:
        raise SignedError('bad pack list')
    packs: list[Pack] = []
    seen: set = set()
    for item in raw:
        parsed = _parse_pack(item)
        base = str(item.get('id')) if isinstance(item, dict) else ''
        if parsed and base not in seen:
            seen.add(base)
            packs.extend(parsed)
    return Catalog(packs, serial, 'packs')


def add_known_packs(catalog: Catalog, known: list, tex_ext: str | None, here) -> Catalog:
    """catalog plus the packs of `known` (builtin.py) that it lacks or has older, and whose files are all on this device already.
    here(PackFile) -> bool."""
    have: dict = {}
    for p in catalog.packs:         # the old bundle has no files for 1.8 / Android: such a pack counts as older
        version = p.version if p.files_for(tex_ext) is not None else 0
        have[p.group or p.id] = max(version, have.get(p.group or p.id, 0))
    packs = list(catalog.packs)
    for d in known:
        if have.get(d['id'], 0) >= d['version']:
            continue

        def full(rows: list) -> list:
            return [{'path': t, 'size': n, 'sha256': h, 'url': '/api/plugin/pack/' + h} for t, n, h in rows]
        entry = dict(d)
        if 'options' in d:
            entry['options'] = [dict(o, files=full(o['files'])) for o in d['options']]
        else:
            entry['files'] = full(d['files'])
        parsed = _parse_pack(entry)
        files = [p.files_for(tex_ext) for p in parsed]
        if files and all(fs is not None and all(here(f) for f in fs) for fs in files):
            for p in parsed:            # not on the site at all: the BSM servers do not show it yet
                p.waits = d['id'] not in have
            packs = [p for p in packs if (p.group or p.id) != d['id']] + parsed
    return Catalog(packs, catalog.serial, catalog.source)


def legacy_manifest_text(resp: dict) -> str:
    """The exact text the old bundle's signature covers: canonical JSON of {version, files}."""
    return json.dumps({'version': resp.get('version'), 'files': resp.get('files')}, sort_keys=True,
                      separators=(',', ':'), ensure_ascii=False)


def catalog_from_legacy_answer(resp, pubkey_hex: str, min_serial: int = 0) -> Catalog:
    """Verify the old BSM Mod asset bundle (/api/plugin/assets/) and cut the known packs out of it.
    Raises SignedError."""
    if not isinstance(resp, dict) or not isinstance(resp.get('files'), list) or not resp.get('sig'):
        raise SignedError('not a signed answer')
    if not verify_b64(pubkey_hex, legacy_manifest_text(resp).encode('utf-8'), str(resp['sig'])):
        raise SignedError('signature mismatch')
    ver = parse_version(resp.get('version'))
    serial = ver[0] if ver else 0
    if serial < min_serial:
        raise SignedError('older pack list')
    by_name = {str(f.get('name')): f for f in resp['files'] if isinstance(f, dict)}
    packs: list[Pack] = []
    for pack_id, mapping in LEGACY_PACKS.items():
        files: list[PackFile] = []
        for name, target in mapping.items():
            src = by_name.get(name)
            pf = _parse_file({'path': target, 'sha256': src.get('sha256'), 'size': src.get('size'),
                              'url': src.get('url')}) if src else None
            if pf is None:
                files = []
                break
            files.append(pf)
        if files:
            packs.append(Pack(pack_id, max(serial, 1), None, None, files))
    return Catalog(packs, serial, 'legacy')


# ----------------------------------------------------------------------------------- status and plan
class PackRow:
    """One line of the pack list as the player sees it."""

    def __init__(self, pack_id: str, name, desc, status: str, size: int, selected: bool,
                 files: list | None, version: int = 0, group: str | None = None, option_name=None,
                 needs_restart: bool = False):
        self.group = group
        self.option_name = option_name
        self.needs_restart = needs_restart
        self.id = pack_id
        self.name = name
        self.desc = desc
        self.status = status
        self.size = size
        self.selected = selected
        self.files = files or []
        self.version = version
        self.waits = False

    @property
    def selectable(self) -> bool:
        return self.status in (ST_NOT_INSTALLED, ST_INSTALLED, ST_UPDATE)

    @property
    def pending(self) -> str:
        """'' | 'install' | 'remove': what Apply would do with this pack."""
        if not self.selectable:
            return ''
        if self.selected and self.status in (ST_NOT_INSTALLED, ST_UPDATE):
            return 'install'
        if not self.selected and self.status in (ST_INSTALLED, ST_UPDATE):
            return 'remove'
        return ''


def pack_status(files: list | None, installed_record: dict | None, disk_hash) -> str:
    """Status of one published pack on this device. disk_hash(target) -> sha256 of the game's file or None."""
    if files is None:
        return ST_DEVICE
    if all(disk_hash(f.target) == f.sha256 for f in files):
        return ST_INSTALLED
    rec_files = (installed_record or {}).get('files')
    if isinstance(rec_files, dict) and rec_files and all(disk_hash(t) == h for t, h in rec_files.items()):
        return ST_UPDATE
    return ST_NOT_INSTALLED


AWAY_SECONDS = 4.0          # packs stay in this long after leaving a BSM server (a rejoin takes a second or two)


def packs_wanted(only_bsm: bool, address: str | None, hosts: set, away_since: float | None, now: float, shown: bool) -> bool:
    """Should the packs show now? address: the server we are on or joining (None: none)."""
    if not only_bsm or (address is not None and address in hosts):
        return True
    if address is not None or away_since is None:
        return False
    return shown and now - away_since < AWAY_SECONDS


def hosts_from_answer(doc) -> set:
    """The addresses in /api/plugin/servers/."""
    rows = doc.get('servers') if isinstance(doc, dict) else None
    out = set()
    for r in rows if isinstance(rows, list) else []:
        host = str(r.get('address') or '').strip().split(':')[0] if isinstance(r, dict) else ''
        if host:
            out.add(host)
    return out


def build_rows(catalog: Catalog, tex_ext: str | None, state: dict, disk_hash) -> list[PackRow]:
    """The pack list: known packs first (in their fixed order), then anything else the site publishes.
    state: {'selected': {id: bool}, 'installed': {id: {'version', 'files': {target: sha256}}}}."""
    selected = state.get('selected') if isinstance(state.get('selected'), dict) else {}
    installed = state.get('installed') if isinstance(state.get('installed'), dict) else {}
    rows: list[PackRow] = []
    known_ids = [k[0] for k in KNOWN_PACKS]
    order: list = list(known_ids)
    for p in catalog.packs:
        key = p.group or p.id
        if key not in order:
            order.append(key)
    for pack_id in installed:           # still in place, but no longer in the list
        if str(pack_id).split('.')[0] not in order:
            order.append(str(pack_id).split('.')[0])
    known = {k[0]: k for k in KNOWN_PACKS}
    for key in order:
        members = [p for p in catalog.packs if (p.group or p.id) == key]
        first = members[0] if members else None
        name = (first.name if first is not None and first.name else None) or known.get(key, (0, key))[1]
        desc = (first.desc if first is not None and first.desc else None) or known.get(key, (0, 0, ''))[2]
        if not members:
            # In place on this device although the list does not carry it (now): it must stay possible to switch it off.
            mine = [i for i in installed if i == key or i.startswith(key + '.')]
            if mine:
                rows.append(PackRow(mine[0], name, desc, ST_INSTALLED, 0, bool(selected.get(mine[0], True)), None))
            else:
                rows.append(PackRow(key, name, desc, ST_SOON, 0, False, None))
            continue
        group_rows: list[PackRow] = []
        for pack in members:
            files = pack.files_for(tex_ext)
            status = pack_status(files, installed.get(pack.id), disk_hash)
            if pack.id in selected:
                sel = bool(selected[pack.id])
            else:
                sel = status in (ST_INSTALLED, ST_UPDATE)      # found in place (e.g. put there by BSM Mod)
            if status == ST_DEVICE:
                sel = False
            size = sum(f.size for f in files) if files else 0
            group_rows.append(PackRow(pack.id, name, desc, status, size, sel, files, pack.version, pack.group,
                                      pack.option_name, pack.needs_restart))
            group_rows[-1].waits = pack.waits and catalog.source == 'packs'
        if first.group:
            # options replace the same files: never more than one ticked (the first ticked one wins)
            ticked = [r for r in group_rows if r.selected]
            for r in ticked[1:]:
                r.selected = False
        rows.extend(group_rows)
    return rows


def group_choice(rows: list, group: str) -> str:
    """The ticked option id of a pack with options ('' = Game default)."""
    for r in rows:
        if r.group == group and r.selected:
            return r.id
    return ''


def plan_summary(rows: list[PackRow]) -> tuple[list[PackRow], list[PackRow]]:
    """(packs Apply would install or update, packs Apply would switch off)."""
    return [r for r in rows if r.pending == 'install'], [r for r in rows if r.pending == 'remove']


# ==================================================================================================
# plugins/resources/builtin.py: BSM packs this version already knows, made by tools/make_known_files.py (do not edit by hand).
# ==================================================================================================
BUILTIN_PACKS = [{'id': 'arena_stadium',
  'version': 7,
  'files': [('meshes/hockeyStadiumStands.bob',
             54268,
             '0ba0ac3ee811d4151ab4b10d15df60ab0aeaccec2b37a7c17903b24db45b5c6f'),
            ('textures/hockeyStadium.dds',
             699192,
             '1acce5d8d98b336a00af6eef27c694f95fb0d659ec671b623fefe0b549d7d5e8'),
            ('textures/hockeyStadium.ktx2',
             5592852,
             '1fd04c61d535b78e631b020efd741fdbcd521d7fcaa8a93ad4dce9df2803e9d6'),
            ('textures/lakeFrigidReflections.dds',
             2796344,
             'b37fd834f558664e1dd63cfbcab4269ed338ce6048070c28510e286444251d00'),
            ('textures/lakeFrigidReflections.ktx2',
             5592852,
             '28e6a653497e5a1e7da82d48f9797c9d9631d448615fade1196879ad87ac54fd')]},
 {'id': 'ball',
  'version': 3,
  'needs_restart': True,
  'options': [{'id': 'light',
               'name': {'en': 'Light', 'ru': 'Светлый', 'tr': 'Açık', 'ar': 'فاتح', 'es': 'Claro'},
               'files': [('meshes/impactBomb.bob',
                          20680,
                          'bab884f7005eb27278141597e7773d4077937568968587d8a053184c6799a950'),
                         ('meshes/thePadVRFillTop.bob',
                          42664,
                          '3b6d0337f57b8c2f2ef9fdcf61f532a92738c0b5d10fb50abce6d9644a3e3f8a'),
                         ('textures/googlePlusIcon.dds',
                          349672,
                          '3425cf776ebd6587a6d5220b2665f8f7c1604694e5a574192554deef6478c7ea'),
                         ('textures/googlePlusIcon.ktx',
                          349652,
                          '27d1546ed48c919b432f3d8946a8ea6b4f1cf780e9437e65144f33b68c404b23'),
                         ('textures/googlePlusIcon.ktx2',
                          2796652,
                          '098cf2c20d7a6216b1d0ea687116b9680955ace739b92a3d4cae4a5807da6453')]},
              {'id': 'dark',
               'name': {'en': 'Dark', 'ru': 'Тёмный', 'tr': 'Koyu', 'ar': 'داكن', 'es': 'Oscuro'},
               'files': [('meshes/impactBomb.bob',
                          20680,
                          'bab884f7005eb27278141597e7773d4077937568968587d8a053184c6799a950'),
                         ('meshes/thePadVRFillTop.bob',
                          42664,
                          '3b6d0337f57b8c2f2ef9fdcf61f532a92738c0b5d10fb50abce6d9644a3e3f8a'),
                         ('textures/googlePlusIcon.dds',
                          349672,
                          '66826c9ab9e21ba556cf378617244344b25fc53a09dab639454b4df14082e49b'),
                         ('textures/googlePlusIcon.ktx',
                          349652,
                          '62b6b7d5d3f03637ee15f28e18d8961266d709ebb4bcdc5b1205925c07ba1bfd'),
                         ('textures/googlePlusIcon.ktx2',
                          2796652,
                          '242ba54caa31d69ef0bc531523be2c97a05725bf25fe39d381613a169c0bd516')]}]},
 {'id': 'basketball_arena',
  'version': 5,
  'name': {'en': 'Basketball arena',
           'ru': 'Баскетбольная арена',
           'tr': 'Basketbol salonu',
           'ar': 'صالة كرة السلة',
           'es': 'Pabellón de baloncesto'},
  'files': [('meshes/rampageVRFill.bob', 635374, '27ba3690ad8fd090c9f2ae6e9db3d121407be71610c933c4ec994b8b87e4ac25'),
            ('meshes/stepRightUpVRFillMound.bob',
             155422,
             'ebf3405a967fd6388cb73850db65ce39e51b211fe542d4d4b12e240340ae04fb'),
            ('textures/googlePlayGamesIcon.dds',
             699192,
             'f99ca7bcdcacd2fa7299ff1776b4bac1d520195cb86cb61c78c2eb634b334dfc'),
            ('textures/googlePlayGamesIcon.ktx',
             699172,
             'd673d5452a8e5102445158956452b749878bd57f899ffa2cf309111f2890599d'),
            ('textures/googlePlayGamesIcon.ktx2',
             5592852,
             'c41c95cf3a5b61cdbcf1c9c2a15395b00f502422fe49024623b1249304ab7e4c'),
            ('textures/storeCharacter.dds',
             349672,
             '4ec43a075a466e19d3a83b6787023a48fc27efb92bc79b81ce5ce8bc09d9ead8'),
            ('textures/storeCharacter.ktx',
             349652,
             'be2bd98f9807cdbbf4caa944540dc5bb91fafe0ccb13f62248c7822848f0e49c'),
            ('textures/storeCharacter.ktx2',
             2796652,
             '9a2d3fea98a2f691ba460ccf74f48bb7f6b4b374885c32869145fe5f18a7a5bf')]},
 {'id': 'grass',
  'version': 1,
  'needs_restart': True,
  'files': [('meshes/thePadVRFillBottom.bob',
             6166,
             '389cfe519ba894fbcc9fb93a9b67972c9fdead2cc867e95182e8e820dbfa2752'),
            ('textures/googlePlusSignInButton.dds',
             349672,
             'f246f7ec9207501c597eb54ab2f338121442a7c11139cd32154f526211c58515'),
            ('textures/googlePlusSignInButton.ktx',
             349652,
             '378224dc575c207224dd84044c0ea3303173c35852b9cf0727e5c60714d49776'),
            ('textures/googlePlusSignInButton.ktx2',
             2796652,
             '57b04af2b7b53ef67057443f03dd476219f0953c5e7466ac8c2e24f78585cdb0')]},
 {'id': 'hud',
  'version': 1,
  'files': [('meshes/alwaysLandVRFillMound.bob',
             124,
             '07d06ad581b54e7655be2a105831d63ff1758cd74eb147c834c047952ce67d31'),
            ('textures/ticketRolls.dds', 87568, 'bd64520b434284b9f8c36b9af524f243970a3ea08272a29b0b7c9fc15942d394'),
            ('textures/ticketRolls.ktx', 87544, 'fda1c41c0c1dae07e41a341956a1317d067fd96b38673a58b10ce449a16355e2'),
            ('textures/ticketRolls.ktx2', 349948, '51ac8cec797a83e1e78339040cb4879656b56af7e9b2b4f450912b3eac106f3c'),
            ('textures/ticketsMore.dds', 699216, '48871d12962e817650fdcbd7275222a05cc3b1338306e6e18ca2dfe84afb0d54'),
            ('textures/ticketsMore.ktx', 699196, 'fef9bf48f4b02e88edd42c86448a7ae3e85177b9a06f92c19ee28adecb85e19b'),
            ('textures/ticketsMore.ktx2',
             2796652,
             '4f3abaaa650ebeff464501005516622a41126e91bc4fb08ef5251c646c17f725')]},
 {'id': 'volleyball_arena',
  'version': 5,
  'name': {'en': 'Volleyball arena',
           'ru': 'Волейбольная арена',
           'tr': 'Voleybol salonu',
           'ar': 'صالة الكرة الطائرة',
           'es': 'Pabellón de voleibol'},
  'files': [('meshes/lakeFrigidVRFill.bob',
             632050,
             'aa412f48cf894ff2c9347f3950aaf08f359197ff6665600de6f799a0ba6ad2a4'),
            ('meshes/stepRightUpVRFillMound.bob',
             155422,
             'ebf3405a967fd6388cb73850db65ce39e51b211fe542d4d4b12e240340ae04fb'),
            ('textures/storeCharacterEaster.dds',
             349672,
             'baaf95f10302629e3871830236faa928e66fe7c160a241351ed720a3c951f89b'),
            ('textures/storeCharacterEaster.ktx',
             349652,
             '87627ed9a5b6b73a6f45ab9aeae34e17a5fdfec6bb72223beff7e09ebe217826'),
            ('textures/storeCharacterEaster.ktx2',
             2796652,
             'a538d28c6067151d61cd7f9f4554644c789b124bb40d243e322881e5a532b47f'),
            ('textures/ticketRollBig.dds',
             699192,
             'f99ca7bcdcacd2fa7299ff1776b4bac1d520195cb86cb61c78c2eb634b334dfc'),
            ('textures/ticketRollBig.ktx',
             699172,
             'd673d5452a8e5102445158956452b749878bd57f899ffa2cf309111f2890599d'),
            ('textures/ticketRollBig.ktx2',
             5592852,
             'c41c95cf3a5b61cdbcf1c9c2a15395b00f502422fe49024623b1249304ab7e4c')]}]


# ==================================================================================================
# plugins/resources/installer.py: BSM Resources: writing pack files into the game folder, backing the originals up once, restoring them.
# ==================================================================================================
class InstallError(Exception):
    """Applying a pack failed. reason: 'download' | 'verify' | 'write' | 'target'. detail: file name."""

    def __init__(self, reason: str, detail: str = ''):
        super().__init__(reason)
        self.reason = reason
        self.detail = detail


def sha256_file(path: str) -> str | None:
    try:
        h = hashlib.sha256()
        with open(path, 'rb') as f:
            for chunk in iter(lambda: f.read(1 << 20), b''):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return None


class Installer:
    def __init__(self, game_data_dir: str, work_dir: str):
        """game_data_dir: the game's ba_data folder. work_dir: <config dir>/bsm/resources."""
        self.game_dir = os.path.abspath(game_data_dir)
        self.work_dir = os.path.abspath(work_dir)
        self.backup_dir = os.path.join(self.work_dir, 'backup')
        self.cache_dir = os.path.join(self.work_dir, 'cache')
        self.index_path = os.path.join(self.backup_dir, 'index.json')
        self._hash_cache: dict = {}

    # ---- the game folder
    def target_path(self, target: str) -> str:
        if not valid_target(target):
            raise InstallError('target', str(target))
        path = os.path.abspath(os.path.join(self.game_dir, *target.split('/')))
        if not path.startswith(self.game_dir + os.sep):
            raise InstallError('target', str(target))
        return path

    def texture_ext(self) -> str | None:
        """Texture format of this game build ('dds' on PC, 'ktx' on most Android, 'pvr' on iOS): looked up
        from a texture every build has. None when the game folder cannot be read as plain files."""
        for ext in TEXTURE_EXTS:
            if os.path.isfile(os.path.join(self.game_dir, 'textures', 'white.' + ext)):
                return ext
        return None

    def writable(self) -> bool:
        """Can files in the game's asset folders be replaced? (Really tried with a probe file.)"""
        for sub in ('textures', 'meshes'):
            folder = os.path.join(self.game_dir, sub)
            probe = os.path.join(folder, '.bsm_write_probe')
            try:
                with open(probe, 'wb') as f:
                    f.write(b'ok')
                os.remove(probe)
            except OSError:
                return False
        return True

    def disk_hash(self, target: str) -> str | None:
        """sha256 of the game's current file for target (cached by size + mtime). None when absent."""
        try:
            path = self.target_path(target)
            st = os.stat(path)
        except (OSError, InstallError):
            return None
        key = (st.st_size, st.st_mtime_ns)
        hit = self._hash_cache.get(target)
        if hit is not None and hit[0] == key:
            return hit[1]
        digest = sha256_file(path)
        self._hash_cache[target] = (key, digest)
        return digest

    # ---- download cache (verified files, named by their sha256)
    def cache_path(self, sha256: str) -> str:
        return os.path.join(self.cache_dir, sha256)

    def cached(self, f: PackFile) -> bool:
        path = self.cache_path(f.sha256)
        try:
            return os.path.getsize(path) == f.size and sha256_file(path) == f.sha256
        except OSError:
            return False

    def on_device(self, f: PackFile) -> bool:
        """In place or downloaded (by size only: the content is checked when it is installed)."""
        try:
            return os.path.getsize(self.cache_path(f.sha256)) == f.size
        except OSError:
            return self.disk_hash(f.target) == f.sha256

    def missing_bytes(self, files: list) -> int:
        """Bytes that still have to be downloaded for these files."""
        return sum(f.size for f in files if self.disk_hash(f.target) != f.sha256 and not self.cached(f))

    def fetch_to_cache(self, f: PackFile, fetch) -> None:
        """Download one file and keep it only if size and sha256 match the signed list."""
        if self.cached(f):
            return
        try:
            data = fetch(f.url)
        except Exception:
            raise InstallError('download', os.path.basename(f.target)) from None
        if len(data) != f.size or hashlib.sha256(data).hexdigest() != f.sha256:
            raise InstallError('verify', os.path.basename(f.target))
        ensure_dir(self.cache_dir)
        tmp = self.cache_path(f.sha256) + '.part'
        try:
            with open(tmp, 'wb') as fh:
                fh.write(data)
            os.replace(tmp, self.cache_path(f.sha256))
        except OSError:
            remove_file(tmp)
            raise InstallError('write', os.path.basename(f.target)) from None

    # ---- backups of the game's original files
    def _index(self) -> dict:
        d = read_json(self.index_path, {})
        if not isinstance(d, dict):
            d = {}
        d.setdefault('files', {})
        d.setdefault('written', [])
        return d

    def _save_index(self, index: dict) -> None:
        ensure_dir(self.backup_dir)
        write_json(self.index_path, index)

    def backup_path(self, target: str) -> str:
        return os.path.join(self.backup_dir, *target.split('/'))

    def has_backup(self, target: str) -> bool:
        return target in self._index()['files']

    def backed_up_targets(self) -> list:
        return sorted(self._index()['files'])

    def _adopt_stock_sibling(self, target: str, index: dict) -> bool:
        """The old BSM Mod kept the original next to the game file as <name>.stock: take it as our backup."""
        sibling = self.target_path(target) + '.stock'
        if not os.path.isfile(sibling):
            return False
        dst = self.backup_path(target)
        ensure_dir(os.path.dirname(dst))
        shutil.copyfile(sibling, dst)
        index['files'][target] = {'sha256': sha256_file(dst), 'absent': False, 'at': int(time.time()),
                                  'from': 'stock'}
        return True

    @staticmethod
    def _known_for(target: str, pack_hashes, written: list) -> set:
        """sha256 values that count as "a pack file" at target. Pack knowledge is per target: a pack may
        legitimately ship bytes equal to some OTHER stock file, and that stock file is still an original.
        Entries: (target, sha) pairs, or bare sha strings (any target)."""
        out: set = set()
        for item in list(pack_hashes or ()) + list(written or ()):
            if isinstance(item, (tuple, list)) and len(item) == 2:
                if item[0] == target:
                    out.add(item[1])
            elif isinstance(item, str):
                if '|' in item:
                    t, h = item.split('|', 1)
                    if t == target:
                        out.add(h)
                else:
                    out.add(item)
        return out

    def wrote(self, target: str) -> bool:
        """True when this plugin has ever written a pack file at target."""
        return any(isinstance(w, str) and w.startswith(target + '|') for w in self._index()['written'])

    def backup_original(self, target: str, pack_hashes) -> None:
        """Keep the game's original of target, once. pack_hashes: what known pack files look like
        ((target, sha256) pairs, or bare sha256 strings), so a pack file that is already in place is never
        mistaken for an original. If the game itself replaced the file since the last backup (a game
        update), the backup is refreshed."""
        index = self._index()
        known = self._known_for(target, pack_hashes, index['written'])
        path = self.target_path(target)
        cur = self.disk_hash(target)
        entry = index['files'].get(target)
        if cur is not None and cur in known:
            # A pack file is in place right now: the original must come from elsewhere.
            if entry is None and self._adopt_stock_sibling(target, index):
                self._save_index(index)
            return
        if entry is not None and (entry.get('sha256') == cur or (entry.get('absent') and cur is None)):
            return
        if cur is None:
            index['files'][target] = {'sha256': None, 'absent': True, 'at': int(time.time())}
        else:
            dst = self.backup_path(target)
            ensure_dir(os.path.dirname(dst))
            tmp = dst + '.part'
            shutil.copyfile(path, tmp)
            os.replace(tmp, dst)
            index['files'][target] = {'sha256': cur, 'absent': False, 'at': int(time.time())}
        self._save_index(index)

    def restore_target(self, target: str) -> bool:
        """Put the original of target back. False when we have no (intact) original for it."""
        index = self._index()
        entry = index['files'].get(target)
        if entry is None:
            if not self._adopt_stock_sibling(target, index):
                return False
            self._save_index(index)
            entry = index['files'][target]
        path = self.target_path(target)
        if entry.get('absent'):
            remove_file(path)
            self._hash_cache.pop(target, None)
            return not os.path.exists(path)
        src = self.backup_path(target)
        if sha256_file(src) != entry.get('sha256'):
            return False
        try:
            tmp = path + '.part'
            shutil.copyfile(src, tmp)
            os.replace(tmp, path)
        except OSError:
            return False
        self._hash_cache.pop(target, None)
        remove_file(path + '.stock')
        return True

    def stock_siblings(self) -> list:
        """Files whose original lies next to them as <name>.stock (put there by hand or by the old BSM Mod)."""
        out = []
        for sub in ('textures', 'meshes', 'audio'):
            try:
                names = os.listdir(os.path.join(self.game_dir, sub))
            except OSError:
                continue
            out += ['%s/%s' % (sub, n[:-6]) for n in names if n.endswith('.stock') and valid_target('%s/%s' % (sub, n[:-6]))]
        return out

    def restore_all(self) -> tuple[list, list]:
        """Every backed-up original back in place. Returns (restored targets, failed targets)."""
        restored, failed = [], []
        for target in sorted(set(self.backed_up_targets()) | set(self.stock_siblings())):
            (restored if self.restore_target(target) else failed).append(target)
        return restored, failed

    # ---- installing / removing a pack
    def install_files(self, files: list, fetch, pack_hashes: set, progress=None) -> None:
        """Download (when needed), verify, back up, write. Raises InstallError; on a failed write the files
        of this pack that were already replaced are put back."""
        todo = [f for f in files if self.disk_hash(f.target) != f.sha256]
        for i, f in enumerate(todo):
            if progress is not None:
                progress('download', i, len(todo), f)
            self.fetch_to_cache(f, fetch)
        written: list[str] = []
        try:
            for i, f in enumerate(todo):
                if progress is not None:
                    progress('write', i, len(todo), f)
                path = self.target_path(f.target)
                if not self.cached(f):
                    raise InstallError('verify', os.path.basename(f.target))
                self.backup_original(f.target, pack_hashes)
                index = self._index()
                mark = '%s|%s' % (f.target, f.sha256)
                if mark not in index['written']:
                    index['written'].append(mark)
                    self._save_index(index)
                try:
                    ensure_dir(os.path.dirname(path))
                    tmp = path + '.part'
                    shutil.copyfile(self.cache_path(f.sha256), tmp)
                    os.replace(tmp, path)
                except OSError:
                    remove_file(path + '.part')
                    raise InstallError('write', os.path.basename(f.target)) from None
                self._hash_cache.pop(f.target, None)
                written.append(f.target)
                if self.disk_hash(f.target) != f.sha256:
                    raise InstallError('write', os.path.basename(f.target))
        except InstallError:
            for target in written:
                self.restore_target(target)
            raise

    def remove_targets(self, targets: list, keep: set | None = None) -> list:
        """Put the originals of these targets back (except the ones another pack still needs).
        Returns the targets that could not be restored."""
        failed = []
        for target in targets:
            if keep and target in keep:
                continue
            if not self.has_backup(target) and not self.wrote(target) \
                    and not os.path.isfile(self.target_path(target) + '.stock'):
                continue        # never written by us: the file in place is the game's own
            if not self.restore_target(target):
                failed.append(target)
        return failed

    # ---- packs that show only on BSM servers: out of the way and back (local copies only, no download)
    def set_aside(self, files: dict) -> int:
        """The originals back in place of these pack files ({target: sha256}); the pack files stay in the cache.
        Returns how many files changed."""
        changed = 0
        for target, sha in files.items():
            if self.disk_hash(target) != sha:
                continue                                    # not in place (already aside, or the game changed it)
            keep = self.cache_path(sha)
            if sha256_file(keep) != sha:
                ensure_dir(self.cache_dir)
                shutil.copyfile(self.target_path(target), keep + '.part')
                os.replace(keep + '.part', keep)
            changed += bool(self.restore_target(target))
        return changed

    def put_in(self, files: dict, pack_hashes: set) -> int:
        """The reverse of set_aside. Returns how many files changed."""
        changed = 0
        for target, sha in files.items():
            if self.disk_hash(target) == sha or sha256_file(self.cache_path(sha)) != sha:
                continue
            self.backup_original(target, pack_hashes)       # also notices an original the game has updated
            path = self.target_path(target)
            shutil.copyfile(self.cache_path(sha), path + '.part')
            os.replace(path + '.part', path)
            self._hash_cache.pop(target, None)
            changed += 1
        return changed

    def clear_cache(self) -> None:
        shutil.rmtree(self.cache_dir, ignore_errors=True)


# ==================================================================================================
# plugins/resources/pkgassets.py: BSM Resources on BombSquad 1.8 and newer (game side).
# ==================================================================================================
_NEEDED = ('register_asset_package_buckets', 'resolve_legacy_asset_name', 'reload_changed_media')


def uses_asset_packages() -> bool:
    return all(hasattr(_babase, n) for n in _NEEDED) and hasattr(babase.app, 'assets')


class PackageInstaller(Installer):
    """The same installer (check, cache, undo), but working in the plugin's own folder."""

    def texture_ext(self) -> str | None:
        return 'ktx2'

    def writable(self) -> bool:
        try:
            for sub in ('textures', 'meshes', 'audio'):
                ensure_dir(os.path.join(self.game_dir, sub))
        except OSError:
            return False
        return super().writable()

    def targets(self) -> list:
        out = []
        for sub in ('textures', 'meshes'):
            try:
                names = os.listdir(os.path.join(self.game_dir, sub))
            except OSError:
                continue
            out += ['%s/%s' % (sub, n) for n in names if valid_target('%s/%s' % (sub, n))]
        return sorted(out)


def replaced(specs: Any, swaps: dict) -> list:
    """The game's table with our files in it. specs: [(package, bucket, {path: {part: sha}})];
    swaps: {(package, path): sha}. The game's own dicts are never changed."""
    out = []
    for package, bucket, entries in specs:
        mine = {path: sha for (pkg, path), sha in swaps.items() if pkg == int(package) and entries.get(path)}
        if mine:
            entries = dict(entries)
            for path, sha in mine.items():
                entries[path] = {part: sha for part in entries[path]}
        out.append((package, bucket, entries))
    return out


SECOND_BASE = 900000000         # numbers of our second packages: far above the game's own (a few thousand)
SECOND_STEP = 1000000


def second_number(package: int, generation: int) -> int:
    return SECOND_BASE + generation % 1000 * SECOND_STEP + int(package)


def compat_numbers() -> dict:
    """{the engine's package key: package number}, the table the game sets up when it starts. Servers name art by its old
    plain name ('hockeyStadiumStands'); the engine finds the package for such a name through this table."""
    from baclassic import _appmode
    out = {}
    for name, module in vars(_appmode).items():
        number = getattr(module, '_ASSET_PACKAGE', None)
        if name.startswith('_') and isinstance(number, int):
            out['bauiv1assets' if name == '_uiv1assets' else name[1:]] = number
    return out


class PackageAssets:
    """Two ways to show our files:

    * only on BSM servers (only_servers): the game's packages stay as they are. A second copy of the ones we change is
      registered under other numbers, with our files in it, and the names a server sends lead to that copy while we are
      on a BSM server. The game keeps loaded meshes for good, so this is also the only way to go back and forth.
    * everywhere: our files take the places of the game's own in its table."""

    def __init__(self, installer: PackageInstaller):
        self.installer = installer
        self.shown = False              # only_servers: do the names of servers lead to our copy now?
        self.only_servers = True
        self.swaps: dict = {}           # in the game's own table: (package number, path in it) -> sha256 of our file
        self.second: dict = {}          # the same, in our second packages
        self._generation = 0
        self._specs: Any = None         # a list while the game registers packages for us
        self._orig: Any = None

    def _hook(self) -> None:
        if self._orig is not None:
            return
        self._orig = orig = _babase.register_asset_package_buckets

        def register(buckets: Any) -> None:
            if self._specs is not None:
                self._specs.extend(buckets)
            try:
                table = replaced(buckets, self.swaps)
            except Exception:
                table = buckets
            orig(table)
        _babase.register_asset_package_buckets = register

    def _register(self, packages: set) -> list:
        """Have the game register these packages again (local files only, no downloads), through our hook."""
        self._hook()
        numbers = sorted(packages)
        self._specs = []
        try:
            babase.app.assets.resolve_local(numbers, optional=set(numbers))
            return self._specs
        finally:
            self._specs = None

    def _files(self) -> dict:
        """Our files, copied to where the game looks for them: {(package number, path): sha256}."""
        assets = babase.app.assets
        out: dict = {}
        for target in self.installer.targets():
            kind, name = target.rsplit('.', 1)[0].split('/')
            package, _sep, path = _babase.resolve_legacy_asset_name(name, kind).partition(':')
            if not path or not package.isdigit():
                continue            # this game version has no such file
            src = self.installer.target_path(target)
            sha = self.installer.disk_hash(target)
            if sha is None:
                continue
            dst = assets._writable_blob_path(sha)
            if not (os.path.isfile(dst) and sha256_file(dst) == sha):
                ensure_dir(os.path.dirname(dst))
                shutil.copyfile(src, dst + '.part')
                os.replace(dst + '.part', dst)
            out[(int(package), path)] = sha
        return out

    def _point(self, second: bool) -> None:
        """Where the plain names lead: to our second packages or to the game's own."""
        numbers = compat_numbers()
        mine = {pkg for pkg, _path in self.second}
        for key, n in numbers.items():
            if n not in mine:
                continue
            try:
                babase.set_asset_name_compat_versions({key: second_number(n, self._generation) if second else n})
            except RuntimeError:
                pass                # a package of the game without old plain names

    def show(self, on: bool) -> bool:
        """only_servers: switch before a connection starts. Nothing is reloaded."""
        try:
            self._point(on and self.only_servers)
            self.shown = on
            return True
        except Exception:
            return False

    def sync(self) -> bool:
        """Bring the game in line with the files that are in our folder now. Logic thread. False: it could not."""
        before = dict(self.swaps)
        try:
            self._point(False)          # _files() must see the game's own numbers
            files = self._files()
            swaps = {} if self.only_servers else files
            if swaps != before:
                self.swaps = swaps
                self._register({pkg for pkg, _path in set(swaps) | set(before)})
                _babase.reload_changed_media()
            if self.only_servers and files != self.second:
                specs = self._register({pkg for pkg, _path in files}) if files else []
                self._generation += 1       # new numbers: meshes of the copy before may still be loaded
                if specs:
                    self._orig([(second_number(p, self._generation), b, e) for p, b, e in replaced(specs, files)])
                self.second = files
            self._point(self.shown and self.only_servers)
            return True
        except Exception:
            self.swaps = before
            return False


# ==================================================================================================
# plugins/resources/smooth.py: BSM Resources: "Smoother game" for weak phones. Pure Python: no game imports.
# ==================================================================================================
# 1.7 has the texture setting, 1.8 has edge smoothing (MSAA) instead: only what this game knows is touched.
SMOOTH_VALUES = {'Graphics Quality': 'Low', 'Texture Quality': 'Low', 'MSAA': 'Off'}


class SmoothGame:
    def __init__(self, path: str):
        self.path = path

    def _saved(self) -> dict:
        doc = read_json(self.path, {})
        return {k: v for k, v in doc.items() if k in SMOOTH_VALUES and isinstance(v, dict) and 'had' in v} \
            if isinstance(doc, dict) else {}

    def is_on(self, cfg) -> bool:
        return any(cfg.get(k) == SMOOTH_VALUES[k] for k in self._saved())

    def turn_on(self, cfg, known_keys) -> bool:
        """False when the old values could not be written down; then nothing is changed."""
        if self.is_on(cfg):
            return True
        keys = [k for k in SMOOTH_VALUES if k in set(known_keys)]
        if not keys or not write_json(self.path, {k: {'had': k in cfg, 'was': cfg.get(k)} for k in keys}):
            return False
        for k in keys:
            cfg[k] = SMOOTH_VALUES[k]
        return True

    def turn_off(self, cfg) -> None:
        for k, old in self._saved().items():
            if cfg.get(k) != SMOOTH_VALUES[k]:
                continue
            if old['had']:
                cfg[k] = old.get('was')
            else:
                cfg.pop(k, None)
        remove_file(self.path)


# ==================================================================================================
# plugins/resources/quiet.py: BSM Resources: nothing of a BSM room is drawn over the player's menu or chat. Pure Python: no game imports.
# ==================================================================================================
# every room of ours on the main host that takes the line out of the chat, and the other ports that lead to them
QUIET_PORTS = frozenset((43211, 43221, 43223, 43224, 43225, 43226, 43227, 43228, 43229, 43231, 43241, 43262, 43270,
                         43275, 43276, 43290, 43302, 43303, 7777, 27015, 27017))
NOT_YET = frozenset(('216.238.118.183',))       # the rooms in Brazil do not know this line yet
STEADY = 0.6            # a window that still slides after that long is told where it is now
MOVED = 40              # units: less than that is the same place
SPAN = 5.0              # the game blocks a player who sends 5 chat lines in 5 seconds: 3 are ours at most, the last one to close


def same_place(a: tuple, b: tuple) -> bool:
    return len(a) == len(b) and all(abs(x - y) < MOVED for p, q in zip(a, b) for x, y in zip(p, q))


class QuietScreen:
    """step() -> the line to send now, or None. It says which window is open (1 menu, 2 only the chat, 0 none) and where."""

    def __init__(self) -> None:
        self.room: object = None
        self.reset()

    def reset(self) -> None:
        self.told: tuple = (0, ())
        self.sent: list = []
        self.seen: tuple = ()
        self.since: float | None = None

    def step(self, now: float, room, mode: int, windows: tuple = (), size: tuple = (1280, 720)) -> str | None:
        """room: anything that names this connection to a room that understands us, else None.
        windows: (x0, y0, x1, y1) of each, from the middle of the screen, y up; size: of the screen, in the same units."""
        if room != self.room:
            self.room = room
            self.reset()
        if room is None:
            return None
        windows = tuple(tuple(int(round(x)) for x in p) for p in windows)
        moving = windows != self.seen
        self.seen = windows
        if mode == self.told[0] and same_place(windows, self.told[1]):
            self.since = None
            return None
        self.sent = [t for t in self.sent if now - t < SPAN]
        if mode:
            if self.since is None:
                self.since = now
            if (moving and now - self.since < STEADY) or len(self.sent) > 1:
                return None
        elif len(self.sent) > 2:
            return None
        self.told, self.since = (mode, windows), None
        self.sent.append(now)
        if not mode or not windows:
            return '/plugin prefs ui=%d' % mode
        return '/plugin prefs ui=%d:%s:%dx%d' % (mode, ';'.join(','.join(map(str, p)) for p in windows[:3]), *size)


# ==================================================================================================
# plugins/resources/touch.py: BSM Resources: own touch buttons for football, for volleyball and basketball, and for the City. Pure Python.
# ==================================================================================================
TOUCH_KEYS = ('Touch Movement Control Type', 'Touch Action Control Type', 'Touch Controls Scale Movement',
              'Touch Controls Scale Actions', 'Touch Controls Swipe Hidden', 'Touch DPad X', 'Touch DPad Y',
              'Touch Buttons X', 'Touch Buttons Y')
_ROOM_KIND = {43231: 'ball', 43229: 'ball', 43276: 'city'}
_NOT_FOR = (43270, 43275)       # chess and Mafia: the usual layout


def room_kind(port) -> str | None:
    """'football', 'ball' or 'city' for a BSM room; None where the usual layout stays."""
    if not isinstance(port, int) or port in _NOT_FOR:
        return None
    return _ROOM_KIND.get(port, 'football')


class TouchLayouts:
    def __init__(self, path: str):
        self.path = path
        doc = read_json(path, {})
        self.doc: dict = doc if isinstance(doc, dict) else {}

    @staticmethod
    def _read(cfg) -> dict:
        return {k: cfg[k] for k in TOUCH_KEYS if k in cfg}

    def _put(self, cfg, layout) -> bool:
        """True when something changed."""
        layout = layout if isinstance(layout, dict) else {}
        before = self._read(cfg)
        for k in TOUCH_KEYS:
            if isinstance(layout.get(k), (str, int, float)):
                cfg[k] = layout[k]
            else:
                cfg.pop(k, None)            # was never set: the game's own default
        return self._read(cfg) != before

    @property
    def on(self) -> bool:
        return self.doc.get('on') is True

    @property
    def active(self) -> str | None:
        return self.doc.get('active') or None

    def enter(self, kind: str | None, cfg) -> bool:
        """The player is in a room of this kind now (None: in none). True when the buttons have to be applied."""
        kind = kind if self.on else None
        if kind == self.active:
            return False
        doc = dict(self.doc, kinds=dict(self.doc.get('kinds') or {}))
        now = self._read(cfg)
        if self.active:
            doc['kinds'][self.active] = now
        else:
            doc['usual'] = now
        doc['active'] = kind
        if not write_json(self.path, doc):
            return False                    # not written down: then nothing is touched
        self.doc = doc
        return self._put(cfg, doc['kinds'].get(kind, doc['usual']) if kind else doc['usual'])

    def set_on(self, value: bool, cfg) -> bool:
        """True when the buttons have to be applied."""
        changed = self.enter(None, cfg)
        doc = dict(self.doc, on=bool(value))
        if write_json(self.path, doc):
            self.doc = doc
        return changed


# ==================================================================================================
# plugins/resources/playerinfo.py: BSM Resources, player card: the site's answer turned into lines to show. Pure Python: no game imports.
# ==================================================================================================
PROFILE_PATH = '/api/plugin/profile/'
PLAYER_PATH = '/api/plugin/player/'
SEARCH_PATH = '/api/plugin/players/search/'
CARD_MODES = (('3v3', '3v3'), ('4v4', '4v4'), ('1v1', '1v1'), ('7v7', '6v6'), ('volley', 'Volleyball'),
              ('basket', 'Basketball'))


def _plain(value, limit: int = 40) -> str:
    """Text from the site as one short safe line."""
    if not isinstance(value, (str, int, float)) or isinstance(value, bool):
        return ''
    out = ' '.join(''.join(c if c.isprintable() else ' ' for c in str(value)).split()).lstrip('{')
    return out if len(out) <= limit else out[:limit - 3] + '...'


def mode_name(mode) -> str:
    known = dict(CARD_MODES).get(mode) if isinstance(mode, str) else None
    return tr(known) if known else _plain(mode, 16)


def card_of(answer) -> dict | None:
    """{'name', 'code', 'facts': [str], 'ratings': [(mode, elo, place)], 'matches': [(title, sub, result)]} or None."""
    if not isinstance(answer, dict) or not answer.get('ok') or not _plain(answer.get('name') or answer.get('code')):
        return None
    facts = []
    tier, league, club = _plain(answer.get('tier'), 6), _plain(answer.get('league'), 24), answer.get('club')
    if tier:
        facts.append(tr('Tier %s') % tier)
    if league:
        facts.append(league)
    if isinstance(club, dict) and _plain(club.get('name') or club.get('tag')):
        tag, name = _plain(club.get('tag'), 8), _plain(club.get('name'), 28)
        facts.append('[%s] %s' % (tag, name) if tag and name else tag or name)
    elo = answer.get('elo') if isinstance(answer.get('elo'), dict) else {}
    place = answer.get('place') if isinstance(answer.get('place'), dict) else {}
    order = [m for m, _n in CARD_MODES]
    ratings = [(mode_name(m), int(v), int(place[m]) if isinstance(place.get(m), int) else 0)
               for m, v in sorted(elo.items(), key=lambda x: order.index(x[0]) if x[0] in order else 99)
               if isinstance(v, (int, float)) and not isinstance(v, bool)]
    matches = []
    last = answer.get('last_matches')
    for m in (last if isinstance(last, list) else [])[:5]:
        if not isinstance(m, dict):
            continue
        at, goals, assists, delta = m.get('at'), m.get('goals'), m.get('assists'), m.get('rating_delta')
        more = [time.strftime('%d.%m %H:%M', time.localtime(at))] if isinstance(at, (int, float)) and 0 < at < 4e9 else []
        if isinstance(goals, int) and goals > 0:
            more.append(tr('goals: %d') % goals)
        if isinstance(assists, int) and assists > 0:
            more.append(tr('assists: %d') % assists)
        if m.get('mvp') is True:
            more.append('MVP')
        if isinstance(delta, (int, float)) and delta:
            more.append('ELO %+d' % delta)
        result = m.get('result') if m.get('result') in ('W', 'L', 'D') else ''
        matches.append(('%s   %s' % (mode_name(m.get('mode')), _plain(m.get('score'), 9)), ' \u00b7 '.join(more), result))
    return {'name': _plain(answer.get('name')) or _plain(answer.get('code')), 'code': _plain(answer.get('code'), 16),
            'facts': facts, 'ratings': ratings, 'matches': matches}


def found_of(answer) -> list:
    """[(name, code, line under it)] of a search."""
    items = answer.get('items') if isinstance(answer, dict) else None
    out = []
    for it in (items if isinstance(items, list) else [])[:8]:
        if not isinstance(it, dict) or not _plain(it.get('code')):
            continue
        code = _plain(it['code'], 16)
        sub = [code]
        if _plain(it.get('tier'), 6):
            sub.append(tr('Tier %s') % _plain(it['tier'], 6))
        if it.get('online') is True:
            sub.append(tr('plays now: %s') % _plain(it.get('server'), 30))
        out.append((_plain(it.get('name')) or code, code, ' \u00b7 '.join(sub)))
    return out


# ==================================================================================================
# plugins/resources/playerpage.py: BSM Resources: the page "Player card": your own card, and the public card of any player you search for.
# ==================================================================================================
_RESULT = {'W': ('Won', COLOR_ROW_ON), 'L': ('Lost', (0.9, 0.35, 0.35)), 'D': ('Draw', COLOR_ROW_TEXT)}

COLOR_ROW_SUB = (0.7, 0.7, 0.7)


class PlayerCardWindow(BsmWindow):
    TITLE = 'Player card'

    def __init__(self, transition: str | None = 'in_right', origin_widget: bui.Widget | None = None):
        self._card: dict | None = None
        self._found: list | None = None
        self._words = ''
        self._note = ''
        self._asked = 0                 # only the answer to the last question is shown
        super().__init__(transition=transition, origin_widget=origin_widget)
        if BsmContext.current.link_token():
            self._ask_site(PROFILE_PATH)

    def _ask_site(self, path: str, search: bool = False) -> None:
        self._asked += 1
        number = self._asked
        self._note, self._card = tr('Loading...'), None
        if search:
            self._found = None

        def got(res: Any) -> None:
            if number != self._asked or not self.alive():
                return
            self._note = ''
            if search:
                self._found = found_of(res)
                if isinstance(res, Exception):
                    self._note = tr('No connection to the BSM site. Try again later.')
                elif not self._found:
                    self._note = tr('Nobody was found.')
            else:
                self._card = card_of(res)
                if self._card is None:
                    self._note = tr('No connection to the BSM site. Try again later.')
            self.refresh()
        BsmContext.current.site_json(path, got, auth=True)
        self._refresh_if_alive()

    def rows(self) -> list:
        ctx = BsmContext.current
        if not ctx.link_token():
            return [self.row_space(30), self.row_info(tr('Link your BSM account to see player cards.'), scale=0.85),
                    self.row_button('linkcard', tr('Link account'), lambda btn: open_link_window(ctx, btn),
                                    color=COLOR_BTN_GO)]
        rows: list = []
        if self._note:
            rows += [self.row_space(20), self.row_info(self._note, color=COLOR_ROW_DIM, scale=0.8)]
        for i, (name, code, sub) in enumerate(self._found or ()):
            if self._card is None and not self._note:
                rows.append(self.row_line('found%d' % i, name, sub, [(tr('Card'), lambda c=code: self._show(c), 'go')]))
        if self._card is not None:
            rows += self._rows_card(self._card)
        rows += [self.row_space(8), self.row_button('find', tr('Find a player'), self._find, color=COLOR_BTN_SECOND)]
        if self._found is not None:
            rows.append(self.row_button('mine', tr('My card'), self._mine, color=COLOR_BTN_SECOND))
        return rows

    def _rows_card(self, card: dict) -> list:
        rows: list = []

        def head(y: float) -> None:
            for text, up, scale, color in ((card['name'], 46, 1.25, bui.app.ui_v1.title_color),
                                           (' \u00b7 '.join([card['code']] + card['facts']), 15, 0.72, COLOR_ROW_TEXT)):
                bui.textwidget(parent=self._subcontainer, position=(self._sub_width * 0.5, y + up), size=(0, 0),
                               h_align='center', v_align='center', text=text, scale=scale, color=color,
                               maxwidth=self._sub_width * 0.9)
        rows.append((70.0, head))
        for mode, elo, place in card['ratings']:
            rows.append(self._line(mode, '', 'ELO %d   #%d' % (elo, place) if place else 'ELO %d' % elo,
                                   COLOR_ROW_ON if place else COLOR_ROW_TEXT))
        if card['matches']:
            rows.append(self.row_heading(tr('Last matches')))
        for title, sub, result in card['matches']:
            word, color = _RESULT.get(result, ('', COLOR_ROW_DIM))
            rows.append(self._line(title, sub, tr(word) if word else '', color))
        return rows

    def _line(self, title: str, sub: str, right: str, color: tuple):
        """A line only to read, larger than the lines of the lists."""
        height = 66.0 if sub else 42.0

        def build(y: float) -> None:
            top = y + height - 21
            for text, x, v, scale, col, align, room in (
                    (title, 28, top, 1.0, COLOR_ROW_TEXT, 'left', 0.55), (sub, 28, top - 26, 0.74, COLOR_ROW_SUB, 'left', 0.9),
                    (right, self._sub_width - 28, top, 0.95, color, 'right', 0.35)):
                if text:
                    bui.textwidget(parent=self._subcontainer, position=(x, v), size=(0, 0), h_align=align, v_align='center',
                                   text=text, scale=scale, color=col, maxwidth=self._sub_width * room)
        return height, build

    def _show(self, code: str) -> None:
        self._ask_site('%s?code=%s&full=1' % (PLAYER_PATH, urllib.parse.quote(code, safe='')))

    def _mine(self) -> None:
        self._found = None
        self._ask_site(PROFILE_PATH)

    def _find(self, btn: bui.Widget) -> None:
        def go(text: str) -> None:
            if not text:
                return
            if len(text) < 2:
                say(tr('Type at least 2 letters.'), 'warn')
                return
            self._words = text
            self._ask_site('%s?q=%s' % (SEARCH_PATH, urllib.parse.quote(text, safe='')), search=True)
        TextPromptWindow(tr('Find a player'), tr('A name in the game or a BSM ID, for example AB#1234.'), go,
                         initial=self._words, max_chars=40, ok_text=tr('Find'), origin=btn)


STRINGS.update({
    'Player card': ('Карточка игрока', 'Oyuncu kartı', 'بطاقة اللاعب', 'Ficha de jugador'),
    'Your ratings, places and last matches': ('Ваши рейтинги, места и последние матчи',
                                             'Puanların, sıraların ve son maçların',
                                             'تقييماتك ومراكزك وآخر مبارياتك', 'Tus puntuaciones, puestos y últimos partidos'),
    'Loading...': ('Загрузка...', 'Yükleniyor...', 'جارٍ التحميل...', 'Cargando...'),
    'No connection to the BSM site. Try again later.': (
        'Нет связи с сайтом BSM. Попробуйте позже.', 'BSM sitesine bağlanılamadı. Sonra tekrar deneyin.',
        'لا اتصال بموقع BSM. حاول لاحقًا.', 'Sin conexión con el sitio de BSM. Inténtalo más tarde.'),
    'Nobody was found.': ('Никто не найден.', 'Kimse bulunamadı.', 'لم يُعثر على أحد.', 'No se encontró a nadie.'),
    'Link your BSM account to see player cards.': (
        'Привяжите аккаунт BSM, чтобы видеть карточки игроков.', 'Oyuncu kartlarını görmek için BSM hesabını bağla.',
        'اربط حساب BSM لرؤية بطاقات اللاعبين.', 'Vincula tu cuenta BSM para ver las fichas.'),
    'Card': ('Карточка', 'Kart', 'البطاقة', 'Ficha'),
    'My card': ('Моя карточка', 'Benim kartım', 'بطاقتي', 'Mi ficha'),
    'Find a player': ('Найти игрока', 'Oyuncu bul', 'ابحث عن لاعب', 'Buscar jugador'),
    'Find': ('Найти', 'Bul', 'بحث', 'Buscar'),
    'Type at least 2 letters.': ('Введите хотя бы 2 буквы.', 'En az 2 harf yazın.', 'اكتب حرفين على الأقل.',
                                 'Escribe al menos 2 letras.'),
    'A name in the game or a BSM ID, for example AB#1234.': (
        'Имя в игре или BSM ID, например AB#1234.', 'Oyundaki ad veya BSM ID, örneğin AB#1234.',
        'الاسم في اللعبة أو BSM ID، مثل AB#1234.', 'Un nombre del juego o un BSM ID, por ejemplo AB#1234.'),
    'Last matches': ('Последние матчи', 'Son maçlar', 'آخر المباريات', 'Últimos partidos'),
    'Won': ('Победа', 'Galibiyet', 'فوز', 'Victoria'),
    'Lost': ('Поражение', 'Mağlubiyet', 'خسارة', 'Derrota'),
    'Draw': ('Ничья', 'Beraberlik', 'تعادل', 'Empate'),
    'Tier %s': ('Тир %s', 'Kademe %s', 'الفئة %s', 'Nivel %s'),
    'goals: %d': ('голы: %d', 'gol: %d', 'أهداف: %d', 'goles: %d'),
    'assists: %d': ('ассисты: %d', 'asist: %d', 'تمريرات حاسمة: %d', 'asistencias: %d'),
    'plays now: %s': ('играет: %s', 'oynuyor: %s', 'يلعب الآن: %s', 'juega ahora: %s'),
    'Volleyball': ('Волейбол', 'Voleybol', 'الكرة الطائرة', 'Voleibol'),
    'Basketball': ('Баскетбол', 'Basketbol', 'كرة السلة', 'Baloncesto'),
})


# ==================================================================================================
# plugins/resources/engine.py: BSM Resources: the pack list of this device, applying and restoring (game side).
# ==================================================================================================
RESOURCES_ID = 'bsm_resources'
RESOURCES_VERSION = '1.3.2'

CATALOG_MAX_AGE = 24 * 3600.0       # background refresh of the pack list at most once a day


def pack_title(row: PackRow) -> str:
    """Name of a pack in the UI language (server-side names when the signed list carries them)."""
    return localized(row.name) if isinstance(row.name, dict) else tr(str(row.name))


def pack_description(row: PackRow) -> str:
    return localized(row.desc) if isinstance(row.desc, dict) else tr(str(row.desc or ''))


def window_rect(window: Any, size: tuple, chat: bool = False) -> tuple | None:
    """Where one of the game's windows is on the screen: (x0, y0, x1, y1) from its middle, y up. None: no window."""
    if window is None:
        return None
    whole = (-size[0] / 2, -size[1] / 2, size[0] / 2, size[1] / 2)
    try:
        root = window.get_root_widget()
        if not root:
            return None
        small, medium = (bui.app.ui_v1.uiscale is x for x in (bui.UIScale.SMALL, bui.UIScale.MEDIUM))
        x, y = root.get_screen_space_center()
        if chat:
            scale, top = 1.6 if small else 1.2 if medium else 0.88, 30.0
        elif type(window).__name__ == 'InGameMenuWindow':
            scale, top = 2.15 if small else 1.6 if medium else 1.0, 0.0
        elif small:
            return whole                # there the game's windows are as large as the screen
        else:
            # Their size is not told by the game: as far as the things inside them reach.
            at = [w.get_screen_space_center() for w in root.get_children()]
            xs, ys = [p[0] for p in at] + [x], [p[1] for p in at] + [y]
            return (max(whole[0], min(xs) - 70), max(whole[1], min(ys) - 60), min(whole[2], max(xs) + 70),
                    min(whole[3], max(ys) + 60))
        w, h = window._width * scale / 2, window._height * scale / 2
        return x - w, y - h, x + w, y + h + top * scale
    except Exception:
        return whole


class ResourceEngine:
    """State and actions of BSM Resources (one per game run)."""

    def __init__(self, ctx: BsmContext):
        self.ctx = ctx
        self.smooth = SmoothGame(os.path.join(ctx.dir, 'smooth.json'))
        self.touch = TouchLayouts(os.path.join(ctx.dir, 'touch.json'))
        self._touch_timer: Any = None
        self.quiet = QuietScreen()
        self._quiet_timer: Any = None
        data_dir = os.path.abspath(babase.app.env.data_directory)
        self.packages: PackageAssets | None = None
        if uses_asset_packages():       # BombSquad 1.8+: the game's files are not touched
            self.installer: Installer = PackageInstaller(os.path.join(ctx.dir, 'files'), ctx.dir)
            self.packages = PackageAssets(self.installer)
        else:
            self.installer = Installer(os.path.join(data_dir, 'ba_data'), ctx.dir)
        self.state_path = os.path.join(ctx.dir, 'state.json')
        self.catalog_path = os.path.join(ctx.dir, 'catalog.json')
        self.catalog = Catalog()
        self.rows: list[PackRow] = []
        self.tex_ext: str | None = None
        self.device_ok = False
        self.device_reason = ''
        self.busy = False
        self.loading = False
        self.progress = ''
        self.error = ''
        self.revision = 0
        self._state: dict | None = None
        self._told_changed = False
        self._started = False
        self.moving = False             # packs are being put in or taken out right now
        self._away_since: float | None = None
        self._follow_timer: Any = None

    # ------------------------------------------------------------------ state file
    def state(self) -> dict:
        if self._state is None:
            d = read_json(self.state_path, {})
            self._state = d if isinstance(d, dict) else {}
            for key in ('selected', 'installed', 'notified'):
                if not isinstance(self._state.get(key), dict):
                    self._state[key] = {}
        return self._state

    def save_state(self) -> None:
        write_json(self.state_path, self.state())

    # ------------------------------------------------------------------ only on BSM servers
    def only_bsm(self) -> bool:
        """The player's choice. Without one: yes on BombSquad 1.8+, where switching costs nothing; no on older versions,
        where the game has to load all its media again each time the packs come or go."""
        return self.state().get('only_bsm', self.packages is not None) is not False

    def set_only_bsm(self, value: bool) -> None:
        self.state()['only_bsm'] = bool(value)
        self.save_state()
        if self.packages is not None and self.device_ok and not self.busy:
            self.packages.only_servers = bool(value)
            self.packages.sync()
            say(tr('They show after the game is restarted.'))      # meshes that are loaded stay as they are
        self.revision += 1

    def aside(self) -> bool:
        """The packs are installed but out of the way: the game shows its own files."""
        return bool(self.state().get('aside'))

    def _installed_files(self) -> dict:
        out: dict = {}
        for rec in self.state()['installed'].values():
            out.update(rec.get('files') or {})
        return out

    def _seen_hash(self, target: str) -> str | None:
        """What counts as in place for the pack list: files that only wait for a BSM server do."""
        if self.aside() and self.packages is None:
            sha = self._installed_files().get(target)
            if sha is not None and os.path.isfile(self.installer.cache_path(sha)):
                return sha
        return self.installer.disk_hash(target)

    def _known_hashes(self) -> set:
        known = self.catalog.target_hashes()
        for rec in self.state()['installed'].values():
            known |= set((rec.get('files') or {}).items())
        return known

    def _follow(self) -> None:
        """Twice a second: the packs show on BSM servers, everything else looks like the plain game."""
        if self.busy or self.moving or not self.device_ok:
            return
        info = host_info()
        address = str(info.address) if info is not None and info.address else None
        now = babase.apptime()
        hosts = bsm_hosts()
        if address in hosts:
            self._away_since = None
        elif self._away_since is None:
            self._away_since = now
        want = packs_wanted(self.only_bsm(), address, hosts, self._away_since, now, not self.aside())
        if want == self.aside():
            self._move(want)

    def _move(self, show: bool, reload: bool = True) -> None:
        st = self.state()
        if self.packages is not None:
            if self.packages.show(show):
                st['aside'] = not show
                self.save_state()
            return
        self.moving = True
        files, known = self._installed_files(), self._known_hashes()
        if not show:
            st['aside'] = True          # said before the first file moves: a crash half way is finished at the next start
            self.save_state()

        def work() -> int:
            return self.installer.put_in(files, known) if show else self.installer.set_aside(files)

        def finished(res: Any) -> None:
            self.moving = False
            st['aside'] = not show
            self.save_state()
            self.revision += 1
            if isinstance(res, int) and res and reload:
                reload_media = getattr(_babase, 'reload_media', None)
                if reload_media is not None:
                    reload_media()
        run_bg(work, finished)

    # ---- own touch buttons for each kind of room
    @staticmethod
    def has_touch() -> bool:
        try:
            return bs.getinputdevice('TouchScreen', '#1', doraise=False) is not None
        except Exception:
            return False

    def touch_start(self) -> None:
        """Look once a second which room this is; without the tick there is no timer at all."""
        self._touch_timer = babase.AppTimer(1.0, self._touch_look, repeat=True) if self.touch.on else None
        self._touch_look()          # also puts the usual buttons back after a game that was closed in a match

    def _touch_look(self) -> None:
        kind = None
        info = host_info() if self.touch.on else None
        if info is not None and str(info.address or '') in bsm_hosts():
            kind = room_kind(int(info.port or 0))
        if self.touch.enter(kind, babase.app.config):
            babase.app.config.apply_and_commit()

    def set_touch(self, value: bool) -> None:
        if self.touch.set_on(value, babase.app.config):
            babase.app.config.apply_and_commit()
        self.touch_start()

    # ---- nothing over the menu and the chat
    def quiet_start(self) -> None:
        self._quiet_timer = babase.AppTimer(0.1, self._quiet_look, repeat=True)

    def _quiet_look(self) -> None:
        info = host_info()
        room = None
        if info is not None and str(info.address or '') in bsm_hosts() - NOT_YET and info.port in QUIET_PORTS:
            room = (info.address, info.port)
        mode, windows, size = 0, [], (1280.0, 720.0)
        if room is not None:
            size = getattr(babase, 'get_virtual_screen_size', lambda: size)()
            menu = bui.app.ui_v1.get_main_window() if bui.app.ui_v1.has_main_window() else None
            party = getattr(bui.app.classic, 'party_window', None)
            chat = party() if party is not None else None
            mode = 1 if bui.app.ui_v1.has_main_window() else 2 if chat is not None else 0
            windows = [r for r in (window_rect(menu, size), window_rect(chat, size, True)) if r]
        line = self.quiet.step(babase.apptime(), room, mode, tuple(windows), size)
        if line is not None:
            bs.chatmessage(line)

    def hook_connect(self) -> None:
        """BombSquad 1.8: the names a server sends are looked up as they arrive, so the packs switch before the
        connection starts. (Older versions reload everything afterwards, see _follow.)"""
        import bascenev1 as bs
        if self.packages is None or getattr(bs.connect_to_party, '_bsm_resources', False):
            return
        orig = bs.connect_to_party

        def connect(address: str, *args: Any, **kwargs: Any) -> None:
            if not self._started:
                self.start()            # joined within the first seconds after launch
            show = packs_wanted(self.only_bsm(), str(address), bsm_hosts(), None, 0.0, False)
            if show == self.aside() and self.device_ok:
                self._move(show)
            orig(address, *args, **kwargs)
        connect._bsm_resources = True       # type: ignore[attr-defined]
        bs.connect_to_party = connect

    def _load_hosts(self) -> None:
        def got(res: Any) -> None:
            hosts = hosts_from_answer(res)
            if hosts:
                registry()['bsm_hosts'] = sorted(hosts | set(registry().get('bsm_hosts', ())))
        self.ctx.site_json(SERVERS_API_PATH, got)

    # ------------------------------------------------------------------ device
    def probe_device(self) -> None:
        """Can packs work here at all? (Plain files we may replace, and a known texture format.)"""
        self.tex_ext = self.installer.texture_ext()
        if self.tex_ext is None:
            self.device_ok, self.device_reason = False, 'The game files cannot be reached on this device.'
        elif not self.installer.writable():
            self.device_ok, self.device_reason = False, 'The game folder cannot be changed on this device.'
        else:
            self.device_ok, self.device_reason = True, ''

    # ------------------------------------------------------------------ pack list
    def _min_serial(self, source: str) -> int:
        return int(self.state().get('serial_' + source) or 0)

    def _read_answer(self, source: str, resp) -> Catalog:
        """Verify an answer (fresh or cached) into a Catalog. Raises SignedError."""
        if source == 'packs':
            return catalog_from_packs_answer(resp, BSM_PUBKEY_HEX, self._min_serial('packs'))
        return catalog_from_legacy_answer(resp, BSM_PUBKEY_HEX, self._min_serial('legacy'))

    def load_cached_catalog(self) -> None:
        """The last accepted pack list (its signature is checked again every time it is loaded)."""
        saved = read_json(self.catalog_path, None)
        if not isinstance(saved, dict) or saved.get('source') not in ('packs', 'legacy'):
            return
        try:
            self.catalog = self._read_answer(saved['source'], saved.get('resp'))
        except SignedError:
            pass

    def recompute(self) -> None:
        self.catalog = add_known_packs(self.catalog, BUILTIN_PACKS, self.tex_ext, self.installer.on_device)
        rows = build_rows(self.catalog, self.tex_ext, self.state(), self._seen_hash)
        self.rows = [r for r in rows if r.status != ST_SOON]       # only what can really be used
        self.revision += 1

    def start(self) -> None:
        """At game start: read what we know, then quietly look for news (never downloads packs by itself)."""
        if self._started:
            return
        self._started = True
        self.probe_device()
        self.load_cached_catalog()
        self.recompute()
        if self.ctx.passive:
            return
        if self.packages is not None:
            self.packages.only_servers = self.only_bsm()
            self.packages.shown = not self.only_bsm()
            self.state()['aside'] = self.only_bsm()
            self.packages.sync()
        elif self.aside() and not self.only_bsm():
            self._move(True, reload=False)      # back in for good; in the menu nothing of them is on the screen yet
        elif self.aside() and self._installed_files():
            self._move(False)           # finishes what a crash may have left half done; changes nothing otherwise
        self._load_hosts()
        self.hook_connect()        # (already there since launch; does nothing the second time)
        self._follow_timer = babase.AppTimer(0.5, self._follow, repeat=True)
        babase.apptimer(50.0, lambda: self.refresh_catalog(quiet=True))

    def catalog_age(self) -> float:
        import time
        return time.time() - float(self.state().get('catalog_at') or 0)

    def refresh_catalog(self, quiet: bool = False, force: bool = False, notify: bool | None = None) -> None:
        """Fetch the signed pack list: the new endpoint first, the old asset bundle as the fallback.
        quiet: no error text when the site cannot be reached. notify: tell about news with a screen message
        (background checks only; not while the player is looking at the list)."""
        if notify is None:
            notify = quiet
        if self.loading or self.busy:
            return
        if quiet and not force and self.catalog.packs and self.catalog_age() < CATALOG_MAX_AGE:
            if notify:
                self._notify_news()
            return
        self.loading = True
        self.revision += 1
        base, ssl_ctx, agent = site(), self.ctx.ssl_context(), self.ctx.user_agent()
        good = self.catalog.source == 'packs' and bool(self.catalog.packs)

        def work() -> tuple:
            last: Any = None
            for source, path in (('packs', PACKS_API_PATH), ('legacy', LEGACY_ASSETS_API_PATH)):
                try:
                    resp = http_json(base, path, context=ssl_ctx, user_agent=agent)
                    return source, resp, self._read_answer(source, resp)
                except Exception as exc:        # not there yet / not signed: try the next source
                    last = exc
                    if good:                    # a hiccup never swaps the list we have for the old, shorter one
                        break
            raise last if last is not None else SignedError('no answer')

        def done(res: Any) -> None:
            import time
            self.loading = False
            if isinstance(res, Exception):
                self.error = '' if quiet else tr('The pack list is not available right now. Try again later.')
                self.revision += 1
                return
            source, resp, catalog = res
            self.catalog = catalog
            self.error = ''
            st = self.state()
            st['serial_' + source] = max(int(st.get('serial_' + source) or 0), catalog.serial)
            st['catalog_at'] = time.time()
            self.save_state()
            write_json(self.catalog_path, {'source': source, 'resp': resp})
            self.recompute()
            if notify:
                self._notify_news()

        run_bg(work, done)

    def _notify_news(self) -> None:
        """Background news, once: an update for a pack in use, or packs undone by a game update."""
        st = self.state()
        for row in self.rows:
            if not row.selected:
                continue
            if row.status == ST_UPDATE and st['notified'].get(row.id) != row.version:
                st['notified'][row.id] = row.version
                self.save_state()
                say(tr('BSM Resources: "%s" has an update. Open BSM Resources in Plugins to get it.')
                    % pack_title(row))
                return
            if row.status == ST_NOT_INSTALLED and row.id in st['installed'] and not self._told_changed:
                self._told_changed = True
                say(tr('BSM Resources: the game files changed. Open BSM Resources in Plugins to apply your '
                       'packs again.'), 'warn')
                return

    # ------------------------------------------------------------------ the player's choice
    def set_selected(self, pack_id: str, value: bool) -> None:
        self.state()['selected'][pack_id] = bool(value)
        self.save_state()
        for row in self.rows:
            if row.id == pack_id:
                row.selected = bool(value)
        self.error = ''
        self.revision += 1

    def set_choice(self, group: str, option_id: str) -> None:
        """Radio choice of a pack with options: option_id ('' = Game default). Only one option can be on,
        because all options replace the same game files."""
        sel = self.state()['selected']
        for row in self.rows:
            if row.group == group:
                row.selected = row.id == option_id
                sel[row.id] = row.selected
        self.save_state()
        self.error = ''
        self.revision += 1

    def pending(self) -> tuple[list, list, int]:
        """(packs to install, packs to switch off, bytes still to download)."""
        install, remove = plan_summary(self.rows)
        need = sum(self.installer.missing_bytes(r.files) for r in install)
        return install, remove, need

    def can_change(self) -> bool:
        return self.device_ok and not self.ctx.passive and not self.busy and not self.moving

    # ------------------------------------------------------------------ apply / restore
    def _set_progress(self, text: str) -> None:
        def setit() -> None:
            self.progress = text
        logic_call(setit)

    def apply(self, done: Callable[[], Any] | None = None) -> None:
        """Do what the ticks say: install / update the ticked packs, put the originals back for the rest."""
        if not self.can_change():
            return
        install, remove, _need = self.pending()
        if not install and not remove:
            return
        self.busy = True
        self.error = ''
        self.progress = tr('Checking...')
        self.revision += 1
        st = self.state()
        known = self._known_hashes()
        waiting = self._installed_files() if self.aside() and self.packages is None else {}
        kept_targets = {f.target for r in self.rows if r.selected and r.files for f in r.files}
        titles = {r.id: pack_title(r) for r in self.rows}

        def fetch(url: str) -> bytes:
            return self.ctx.site_get(url, MAX_FILE_BYTES)

        def work() -> dict:
            out: dict = {'changed': False, 'error': None, 'unrestored': [], 'restart': False}
            if waiting:
                self.installer.put_in(waiting, known)       # _follow() takes them out again when not on a BSM server
                st['aside'] = False
            for row in remove:
                self._set_progress(tr('Switching off "%s"...') % titles[row.id])
                rec_files = (st['installed'].get(row.id) or {}).get('files') or {}
                targets = sorted(set(rec_files) | {f.target for f in row.files})
                out['unrestored'] += self.installer.remove_targets(targets, keep=kept_targets)
                st['installed'].pop(row.id, None)
                out['changed'] = True
                out['restart'] = out['restart'] or row.needs_restart
            for row in install:
                def progress(stage: str, i: int, n: int, f, _row=row) -> None:
                    label = tr('Downloading "%s" (%d of %d)...') if stage == 'download' else \
                        tr('Installing "%s" (%d of %d)...')
                    self._set_progress(label % (titles[_row.id], i + 1, n))
                try:
                    self.installer.install_files(row.files, fetch, known, progress)
                except InstallError as exc:
                    out['error'] = (exc.reason, exc.detail, titles[row.id])
                    break
                # an update may use other files than the version before it: put the originals of the old ones back
                stale = set((st['installed'].get(row.id) or {}).get('files') or {}) - {f.target for f in row.files}
                if stale:
                    out['unrestored'] += self.installer.remove_targets(sorted(stale), keep=kept_targets)
                st['installed'][row.id] = {'version': row.version,
                                           'files': {f.target: f.sha256 for f in row.files}}
                out['changed'] = True
                out['restart'] = out['restart'] or row.needs_restart
            return out

        def finished(res: Any) -> None:
            self.busy = False
            self.progress = ''
            self.save_state()
            self.recompute()
            if isinstance(res, Exception):
                self.error = tr('Something went wrong. Nothing else was changed.')
                say(self.error, 'error')
            else:
                if res['error'] is not None:
                    reason, _detail, title = res['error']
                    if reason == 'download':
                        text = tr('Could not download "%s". Check your connection and try again.')
                    elif reason == 'verify':
                        text = tr('"%s" did not pass the check, so it was not installed.')
                    else:
                        text = tr('Could not write "%s" into the game folder.')
                    self.error = text % title
                    say(self.error, 'error')
                elif res['unrestored']:
                    say(tr('Some original files could not be put back.'), 'warn')
                if res['changed']:
                    if self.only_bsm() and str(getattr(host_info(), 'address', '') or '') not in bsm_hosts():
                        if self.packages is not None:
                            self.packages.sync()
                        self._follow()          # not on a BSM server: straight back to the game's own look
                        bui.getsound('ding').play()
                        say(tr('Packs applied. You see them on BSM servers.'), 'ok')
                    else:
                        self.show_changes(tr('Packs applied.'), need_restart=res['restart'])
            self.revision += 1
            if done is not None:
                done()

        run_bg(work, finished)

    def restore_game_files(self, done: Callable[[], Any] | None = None) -> None:
        """Put every original game file back and switch all packs off."""
        if not self.can_change():
            return
        self.busy = True
        self.error = ''
        self.progress = tr('Restoring the game files...')
        self.revision += 1
        st = self.state()
        need_restart = any(r.needs_restart and r.status != 'soon' and
                           (r.id in st['installed']) for r in self.rows)

        def work() -> tuple:
            return self.installer.restore_all()

        def finished(res: Any) -> None:
            self.busy = False
            self.progress = ''
            if isinstance(res, Exception):
                self.error = tr('Something went wrong. Nothing else was changed.')
                say(self.error, 'error')
            else:
                restored, failed = res
                st['installed'] = {}
                st['aside'] = False
                st['selected'] = {row.id: False for row in self.rows}
                self.save_state()
                if failed:
                    say(tr('Some original files could not be put back.'), 'warn')
                if restored:
                    self.show_changes(tr('The original game files are back.'), need_restart=need_restart)
                else:
                    say(tr('The game files are already the originals.'))
            self.recompute()
            if done is not None:
                done()

        run_bg(work, finished)

    def show_changes(self, message: str, need_restart: bool = False) -> None:
        """Make the game show the files we just changed: reload its media right away where the game can do
        that (no restart needed), otherwise offer a restart in a friendly way. need_restart: a pack the signed
        list marks as "shows after a restart" (the ball, the grass) was changed."""
        if self.packages is not None:
            if self.packages.sync():
                babase.apptimer(1.0, lambda: (bui.getsound('ding').play(), say(message, 'ok')))
            else:
                offer_restart(message + ' ' + tr('They show after the game is restarted.'))
            return
        if need_restart:
            offer_restart(message + ' ' + tr('They show after the game is restarted.'))
            return
        reload_media = getattr(_babase, 'reload_media', None)
        if reload_media is not None:
            try:
                reload_media()
                # The screen goes dark for a moment while the game reloads its pictures: speak after that.
                babase.apptimer(2.5, lambda: (bui.getsound('ding').play(), say(message, 'ok')))
                return
            except Exception:
                pass
        offer_restart(message + ' ' + tr('They show after the game is restarted.'))


STRINGS.update({
    'With this on, the game loads again each time you join or leave a BSM server.': (
        'Если включено, игра заново загружается при каждом входе на сервер BSM и выходе с него.',
        'Bu açıkken, bir BSM sunucusuna her girip çıktığınızda oyun yeniden yüklenir.',
        'عند تفعيل هذا، تُعاد تحميل اللعبة في كل مرة تدخل فيها سيرفر BSM أو تخرج منه.',
        'Con esto activado, el juego vuelve a cargar cada vez que entras o sales de un servidor BSM.'),
    'BSM Resources: "%s" has an update. Open BSM Resources in Plugins to get it.': (
        'BSM Resources: для «%s» есть обновление. Откройте BSM Resources в «Плагины», чтобы получить его.',
        'BSM Resources: "%s" için güncelleme var. Almak için Eklentiler\'de BSM Resources\'ı açın.',
        'BSM Resources: يوجد تحديث لـ «%s». افتح BSM Resources من الإضافات للحصول عليه.',
        'BSM Resources: "%s" tiene una actualización. Abre BSM Resources en Plugins para obtenerla.'),
    'BSM Resources: the game files changed. Open BSM Resources in Plugins to apply your packs again.': (
        'BSM Resources: файлы игры изменились. Откройте BSM Resources в «Плагины», чтобы применить наборы снова.',
        'BSM Resources: oyun dosyaları değişti. Paketlerinizi yeniden uygulamak için Eklentiler\'de BSM '
        'Resources\'ı açın.',
        'BSM Resources: تغيّرت ملفات اللعبة. افتح BSM Resources من الإضافات لتطبيق حزمك من جديد.',
        'BSM Resources: los archivos del juego cambiaron. Abre BSM Resources en Plugins para aplicar tus '
        'paquetes otra vez.'),
    'Checking...': ('Проверка...', 'Denetleniyor...', 'جارٍ الفحص...', 'Comprobando...'),
    'Switching off "%s"...': ('Отключение «%s»...', '"%s" kapatılıyor...', 'جارٍ إيقاف «%s»...',
                              'Desactivando "%s"...'),
    'Downloading "%s" (%d of %d)...': ('Загрузка «%s» (%d из %d)...', '"%s" indiriliyor (%d / %d)...',
                                       'جارٍ تنزيل «%s» (%d من %d)...', 'Descargando "%s" (%d de %d)...'),
    'Installing "%s" (%d of %d)...': ('Установка «%s» (%d из %d)...', '"%s" kuruluyor (%d / %d)...',
                                      'جارٍ تثبيت «%s» (%d من %d)...', 'Instalando "%s" (%d de %d)...'),
    'Something went wrong. Nothing else was changed.': (
        'Что-то пошло не так. Больше ничего не изменено.', 'Bir şeyler ters gitti. Başka hiçbir şey değişmedi.',
        'حدث خطأ ما. لم يتغير شيء آخر.', 'Algo salió mal. No se cambió nada más.'),
    'Could not download "%s". Check your connection and try again.': (
        'Не удалось загрузить «%s». Проверьте соединение и попробуйте снова.',
        '"%s" indirilemedi. Bağlantınızı kontrol edip yeniden deneyin.',
        'تعذّر تنزيل «%s». تحقق من اتصالك وحاول مجددًا.',
        'No se pudo descargar "%s". Revisa tu conexión e inténtalo de nuevo.'),
    '"%s" did not pass the check, so it was not installed.': (
        '«%s» не прошёл проверку и поэтому не установлен.', '"%s" denetimi geçemedi, bu yüzden kurulmadı.',
        'لم يجتز «%s» الفحص، لذلك لم يُثبَّت.', '"%s" no pasó la comprobación, así que no se instaló.'),
    'Could not write "%s" into the game folder.': (
        'Не удалось записать «%s» в папку игры.', '"%s" oyun klasörüne yazılamadı.',
        'تعذّرت كتابة «%s» في مجلد اللعبة.', 'No se pudo escribir "%s" en la carpeta del juego.'),
    'Some original files could not be put back.': (
        'Некоторые исходные файлы не удалось вернуть.', 'Bazı özgün dosyalar geri konulamadı.',
        'تعذّرت إعادة بعض الملفات الأصلية.', 'Algunos archivos originales no se pudieron restaurar.'),
    'Packs applied. You see them on BSM servers.': (
        'Наборы применены. Вы увидите их на серверах BSM.', 'Paketler uygulandı. BSM sunucularında görürsünüz.',
        'تم تطبيق الحزم. ستراها على سيرفرات BSM.', 'Paquetes aplicados. Los verás en los servidores BSM.'),
    'Packs applied.': ('Наборы применены.', 'Paketler uygulandı.', 'تم تطبيق الحزم.', 'Paquetes aplicados.'),
    'Restoring the game files...': ('Возвращаем файлы игры...', 'Oyun dosyaları geri yükleniyor...',
                                    'جارٍ استعادة ملفات اللعبة...', 'Restaurando los archivos del juego...'),
    'The original game files are back.': ('Исходные файлы игры возвращены.', 'Özgün oyun dosyaları geri geldi.',
                                          'عادت ملفات اللعبة الأصلية.',
                                          'Los archivos originales del juego están de vuelta.'),
    'The game files are already the originals.': ('Файлы игры и так исходные.',
                                                  'Oyun dosyaları zaten özgün.',
                                                  'ملفات اللعبة هي الأصلية بالفعل.',
                                                  'Los archivos del juego ya son los originales.'),
    'They show after the game is restarted.': ('Они появятся после перезапуска игры.',
                                               'Oyun yeniden başlatıldıktan sonra görünür.',
                                               'تظهر بعد إعادة تشغيل اللعبة.',
                                               'Se verán después de reiniciar el juego.'),
    'The pack list is not available right now. Try again later.': (
        'Список наборов сейчас недоступен. Попробуйте позже.',
        'Paket listesi şu anda kullanılamıyor. Sonra tekrar deneyin.',
        'قائمة الحزم غير متاحة الآن. حاول لاحقًا.',
        'La lista de paquetes no está disponible ahora. Inténtalo más tarde.'),
    'The game files cannot be reached on this device.': (
        'На этом устройстве нет доступа к файлам игры.', 'Bu cihazda oyun dosyalarına ulaşılamıyor.',
        'لا يمكن الوصول إلى ملفات اللعبة على هذا الجهاز.',
        'No se puede acceder a los archivos del juego en este dispositivo.'),
    'The game folder cannot be changed on this device.': (
        'На этом устройстве папку игры нельзя изменять.', 'Bu cihazda oyun klasörü değiştirilemiyor.',
        'لا يمكن تغيير مجلد اللعبة على هذا الجهاز.',
        'La carpeta del juego no se puede modificar en este dispositivo.'),
    'BSM Arena stadium': ('Стадион BSM Arena', 'BSM Arena stadyumu', 'ملعب BSM Arena', 'Estadio BSM Arena'),
    'Stands, crowd and pitch of the BSM football arena.': (
        'Трибуны, зрители и поле футбольной арены BSM.', 'BSM futbol arenasının tribünleri, seyircisi ve sahası.',
        'مدرجات وجمهور وأرضية ملعب كرة القدم BSM.', 'Gradas, público y campo de la arena de fútbol BSM.'),
    'Goals': ('Ворота', 'Kaleler', 'المرميان', 'Porterías'),
    'New goal posts and nets.': ('Новые штанги и сетки ворот.', 'Yeni kale direkleri ve ağları.',
                                 'قوائم وشباك مرمى جديدة.', 'Nuevos postes y redes.'),
    'Ball': ('Мяч', 'Top', 'الكرة', 'Balón'),
    'A new match ball. Pick one.': ('Новый игровой мяч. Выберите один.', 'Yeni bir maç topu. Birini seçin.',
                                    'كرة مباراة جديدة. اختر واحدة.', 'Un nuevo balón de partido. Elige uno.'),
    'Grass': ('Газон', 'Çim', 'العشب', 'Césped'),
    'Realistic checkered grass on football servers.': ('Реалистичный газон в клетку на футбольных серверах.',
                                                       'Futbol sunucularında gerçekçi kareli çim.',
                                                       'عشب واقعي بمربعات على سيرفرات كرة القدم.',
                                                       'Césped realista a cuadros en los servidores de fútbol.'),
    'Scoreboard': ('Табло', 'Skor tabelası', 'لوحة النتائج', 'Marcador'),
    'The BSM scoreboard on football servers.': ('Табло BSM на футбольных серверах.', 'Futbol sunucularında BSM skor tabelası.',
                                                'لوحة نتائج BSM على خوادم كرة القدم.', 'El marcador BSM en los servidores de fútbol.'),
    'Grass': ('Газон', 'Çim', 'العشب', 'Césped'),
    'A new pitch surface.': ('Новое покрытие поля.', 'Yeni bir saha zemini.', 'أرضية ملعب جديدة.',
                             'Una nueva superficie de campo.'),
})


# ==================================================================================================
# plugins/resources/ui.py: BSM Resources window: the pack list with ticks, Apply, Restore game files.
# ==================================================================================================
_RES_ENGINE: list = [None]      # the one ResourceEngine of this game run (set by the plugin class)


def resource_engine() -> ResourceEngine:
    return _RES_ENGINE[0]


def pack_option_title(row: PackRow) -> str:
    """Name of one option of a pack (Light / Dark), in the UI language."""
    return localized(row.option_name) if isinstance(row.option_name, dict) else tr(str(row.option_name or row.id))


def pack_status_text(row: PackRow) -> tuple[str, tuple]:
    """(text, colour) of the status shown at the right of a pack."""
    if row.status == ST_SOON:
        return tr('Coming soon'), COLOR_ROW_DIM
    if row.status == ST_DEVICE:
        return tr('Not for this device yet'), COLOR_ROW_DIM
    if row.pending == 'install':
        return (tr('Will be updated') if row.status == ST_UPDATE else tr('Will be installed')), COLOR_ROW_WARN
    if row.pending == 'remove':
        return tr('Will be switched off'), COLOR_ROW_WARN
    if row.status == ST_INSTALLED:
        if row.waits:
            return tr('Installed, not on servers yet'), COLOR_ROW_WARN
        return tr('Installed'), COLOR_ROW_ON
    if row.status == ST_UPDATE:
        return tr('Update available'), COLOR_ROW_WARN
    return tr('Not installed'), COLOR_ROW_DIM


class ResourcesWindow(BsmWindow):
    """Opened from the game's plugin list (Settings button)."""

    TITLE = 'BSM Resources'

    def __init__(self, transition: str | None = 'in_right', origin_widget: bui.Widget | None = None):
        self._shown: Any = None
        self._status_text: bui.Widget | None = None
        super().__init__(transition=transition, origin_widget=origin_widget)
        self._poll_timer = bui.AppTimer(0.25, bui.WeakCallStrict(self._poll), repeat=True)
        eng = resource_engine()
        if not eng.ctx.passive:
            # Fresh list when the window opens (at most once an hour), without background-style messages.
            eng.refresh_catalog(quiet=True, force=not eng.catalog.packs or eng.catalog_age() > 3600.0,
                                notify=False)

    def _signature(self) -> tuple:
        eng = resource_engine()
        return eng.revision, eng.busy, eng.loading, eng.ctx.update is not None, eng.ctx.update_installed

    def _poll(self) -> None:
        if not self.alive():
            return
        eng = resource_engine()
        if self._signature() != self._shown:
            self.refresh()
        elif eng.busy and self._status_text:
            bui.textwidget(edit=self._status_text, text=eng.progress)

    # ------------------------------------------------------------------ rows
    def rows(self) -> list:
        eng = resource_engine()
        ctx = eng.ctx
        self._shown = self._signature()
        self._status_text = None
        rows: list = []
        if ctx.passive:
            rows.append(self.row_info(tr('BSM Mod is on and manages the stadium look itself, so BSM Resources '
                                         'stays off. To use BSM Resources, turn BSM Mod off in Settings > '
                                         'Plugins and restart the game.'), color=COLOR_ROW_WARN, scale=0.75))
        elif not eng.device_ok:
            rows.append(self.row_info(tr(eng.device_reason), color=COLOR_ROW_WARN, scale=0.8))
        else:
            rows.append(self.row_info(tr('Tick the packs you want to use, then press Apply.'), scale=0.75))
        done_groups: set = set()
        for index, row in enumerate(eng.rows):
            if row.group:
                if row.group not in done_groups:
                    done_groups.add(row.group)
                    rows.append(self._row_group(index, [r for r in eng.rows if r.group == row.group]))
                continue
            rows.append(self._row_pack(index, row))
        if eng.loading and not eng.rows:
            rows.append(self.row_info(tr('Loading the pack list...'), color=COLOR_ROW_DIM, scale=0.75))
        rows.append(self._row_status())
        if not ctx.passive and eng.device_ok:
            install, remove, need = eng.pending()
            has_work = bool(install or remove) and not eng.busy
            label = tr('Apply')
            if has_work and need > 0:
                label = '%s (%s)' % (tr('Apply'), size_text(need))
            rows.append(self.row_button('apply', label, self._apply_pressed,
                                        color=COLOR_BTN_GO if has_work else None, width=320.0,
                                        enabled=has_work))
            rows.append(self.row_check('onlybsm', tr('Show the packs only on BSM servers'), eng.only_bsm(),
                                       lambda v: eng.set_only_bsm(bool(v))))
            if eng.packages is None:
                rows.append(self.row_info(tr('With this on, the game loads again each time you join or leave a BSM server.'),
                                          color=COLOR_ROW_DIM, scale=0.62))
            rows.append(self.row_button('restore', tr('Restore game files'), self._restore_pressed, width=320.0,
                                        color=COLOR_BTN_SECOND, enabled=not eng.busy))
            rows.append(self.row_info(tr('Every pack is signed by BSM and checked before anything is written. '
                                         'The game\'s own files are kept and can be put back at any time.'),
                                      color=COLOR_ROW_DIM, scale=0.62))
        return rows + ([] if ctx.passive else self._rows_smooth() + self._rows_touch() + self._rows_player()) \
            + self.rows_about(ctx)

    def _rows_smooth(self) -> list:
        cfg = bui.app.config
        smooth = resource_engine().smooth

        def set_smooth(on: bool) -> None:
            if not on:
                smooth.turn_off(cfg)
            elif not smooth.turn_on(cfg, cfg.builtin_keys()):
                say(tr('The old settings could not be saved, so nothing was changed.'), 'error')
            cfg.apply_and_commit()
            bui.apptimer(0.01, bui.WeakCallStrict(self._refresh_if_alive))

        def set_fps(on: bool) -> None:
            cfg['Show FPS'] = on
            cfg.apply_and_commit()
        return [self.row_heading(tr('Speed')),
                self.row_check('smooth', tr('Smoother game (weak phones)'), smooth.is_on(cfg), lambda v: set_smooth(bool(v))),
                self.row_info(tr('Lowers the game\'s own graphics settings. Untick it and they are back as they were.'),
                              color=COLOR_ROW_DIM, scale=0.62),
                self.row_check('showfps', tr('Show FPS'), bool(cfg.resolve('Show FPS')), lambda v: set_fps(bool(v)))]

    def _rows_touch(self) -> list:
        eng = resource_engine()
        if not eng.has_touch():
            return []

        def stock_window(btn: bui.Widget) -> None:
            from bauiv1lib.settings.touchscreen import TouchscreenSettingsWindow
            self.open_page(lambda: TouchscreenSettingsWindow(origin_widget=btn))
        return [self.row_space(8), self.row_heading(tr('Touch buttons')),
                self.row_check('touch', tr('Own buttons for each game'), eng.touch.on, lambda v: eng.set_touch(bool(v))),
                self.row_info(tr('Football, volleyball with basketball, and the City each remember the size and place of '
                                 'your buttons. Set them while you play there.'), color=COLOR_ROW_DIM, scale=0.62),
                self.row_button('touchset', tr('Size and place of the buttons'), stock_window, width=360.0,
                                color=COLOR_BTN_SECOND)]

    def _rows_player(self) -> list:
        return [self.row_space(8), self.row_line(
            'card', tr('Player card'), tr('Your ratings, places and last matches'),
            [(tr('Open'), lambda: self.open_page(lambda: PlayerCardWindow(transition='in_right')), 'second')])]

    def _row_status(self):
        eng = resource_engine()

        def build(y: float) -> None:
            if eng.busy:
                text, color = eng.progress, COLOR_ROW_WARN
            elif eng.error:
                text, color = eng.error, (1.0, 0.3, 0.3)
            elif eng.loading:
                text, color = tr('Loading the pack list...'), COLOR_ROW_DIM
            else:
                text, color = '', COLOR_ROW_DIM
            self._status_text = bui.textwidget(
                parent=self._subcontainer, position=(self._sub_width * 0.5, y + 14), size=(0, 0),
                h_align='center', v_align='center', text=text, scale=0.72, color=color,
                maxwidth=self._sub_width - 60)
        return 30.0, build

    def _row_pack(self, index: int, row: PackRow):
        eng = resource_engine()
        sub = self._subcontainer
        width = self._sub_width
        title = pack_title(row)
        desc = pack_description(row)
        status, status_color = pack_status_text(row)

        def build(y: float) -> None:
            if row.selectable and eng.device_ok and not eng.ctx.passive:
                name_color = COLOR_ROW_ON if row.status == ST_INSTALLED and row.selected else COLOR_ROW_TEXT
                chk = bui.checkboxwidget(
                    parent=sub, id=self.wid('pack.%d' % index), position=(20, y + 15),
                    size=(width - 240, 42), text=title, value=row.selected, autoselect=True,
                    maxwidth=width - 320, textcolor=name_color,
                    on_value_change_call=lambda value: self._pack_ticked(row.id, value))
                bui.widget(edit=chk, show_buffer_top=40, show_buffer_bottom=40)
            else:
                # Not selectable here: the name without a box, in the game's "unavailable" grey.
                bui.textwidget(parent=sub, position=(72, y + 37), size=(0, 0), h_align='left', v_align='center',
                               text=title, maxwidth=width - 320, color=COLOR_ROW_DIM)
            if desc:
                bui.textwidget(parent=sub, position=(72, y + 10), size=(0, 0), h_align='left', v_align='center',
                               text=desc, scale=0.6, maxwidth=width - 300, color=COLOR_ROW_DIM)
            bui.textwidget(parent=sub, position=(width - 24, y + 37), size=(0, 0), h_align='right',
                           v_align='center', text=status, scale=0.7, maxwidth=190, color=status_color)
            if row.size:
                bui.textwidget(parent=sub, position=(width - 24, y + 13), size=(0, 0), h_align='right',
                               v_align='center', text=size_text(row.size), scale=0.6, maxwidth=190,
                               color=COLOR_ROW_DIM)
        return 58.0, build

    def _row_group(self, index: int, options: list):
        """A pack with options (the ball): its name, then the game's own radio buttons: Game default and one
        per option. All options replace the same game files, so only one can be on."""
        from bauiv1lib.radiogroup import make_radio_group
        eng = resource_engine()
        sub = self._subcontainer
        width = self._sub_width
        head = options[0]
        title = pack_title(head)
        desc = pack_description(head)
        usable = [r for r in options if r.selectable]
        active = eng.device_ok and not eng.ctx.passive and bool(usable)
        line_h = 40.0
        height = 46.0 + (len(options) + 1) * line_h + 6.0
        choice = next((r.id for r in options if r.selected), '')

        def build(y: float) -> None:
            top = y + height
            bui.textwidget(parent=sub, position=(72, top - 20), size=(0, 0), h_align='left', v_align='center',
                           text=title, maxwidth=width - 300,
                           color=COLOR_ROW_ON if choice and any(r.id == choice and r.status == ST_INSTALLED
                                                                for r in options) else COLOR_ROW_TEXT)
            if desc:
                bui.textwidget(parent=sub, position=(72, top - 42), size=(0, 0), h_align='left',
                               v_align='center', text=desc, scale=0.6, maxwidth=width - 300, color=COLOR_ROW_DIM)
            v = top - 46.0 - line_h
            boxes: list = []
            names: list = []
            entries = [(None, tr('Game default'))] + [(r, pack_option_title(r)) for r in options]
            for i, (row, label) in enumerate(entries):
                if active and (row is None or row.selectable):
                    box = bui.checkboxwidget(
                        parent=sub, id=self.wid('opt.%d.%d' % (index, i)), position=(96, v + 2),
                        size=(width - 300, 36), text=label, value=False, autoselect=True, maxwidth=width - 380,
                        textcolor=COLOR_ROW_TEXT, scale=0.9)
                    bui.widget(edit=box, show_buffer_top=40, show_buffer_bottom=40)
                    boxes.append(box)
                    names.append(row.id if row is not None else '')
                else:
                    bui.textwidget(parent=sub, position=(142, v + 20), size=(0, 0), h_align='left',
                                   v_align='center', text=label, scale=0.9, maxwidth=width - 380,
                                   color=COLOR_ROW_DIM)
                if row is not None:
                    status, color = pack_status_text(row)
                    bui.textwidget(parent=sub, position=(width - 24, v + 26), size=(0, 0), h_align='right',
                                   v_align='center', text=status, scale=0.65, maxwidth=190, color=color)
                    if row.size:
                        bui.textwidget(parent=sub, position=(width - 24, v + 8), size=(0, 0), h_align='right',
                                       v_align='center', text=size_text(row.size), scale=0.55, maxwidth=190,
                                       color=COLOR_ROW_DIM)
                v -= line_h
            if boxes:
                make_radio_group(boxes, names, choice, lambda value: self._option_picked(head.group, value))

        return height, build

    # ------------------------------------------------------------------ actions
    def _option_picked(self, group: str, option_id: str) -> None:
        eng = resource_engine()
        if eng.busy:
            bui.getsound('error').play()
            bui.apptimer(0.05, bui.WeakCallStrict(self._refresh_if_alive))
            return
        eng.set_choice(group, option_id)

    def _pack_ticked(self, pack_id: str, value: bool) -> None:
        eng = resource_engine()
        if eng.busy:
            bui.getsound('error').play()
            bui.apptimer(0.05, bui.WeakCallStrict(self._refresh_if_alive))
            return
        eng.set_selected(pack_id, bool(value))

    def _apply_pressed(self) -> None:
        resource_engine().apply()

    def _restore_pressed(self, btn: bui.Widget) -> None:
        eng = resource_engine()
        ask(tr('Put the original game files back?') + '\n' + tr('All packs are switched off.'),
            eng.restore_game_files, ok_text=tr('Restore'), cancel_selected=True, origin=btn)


STRINGS.update({
    'Open': ('Открыть', 'Aç', 'فتح', 'Abrir'),
    'Touch buttons': ('Кнопки на экране', 'Dokunmatik düğmeler', 'أزرار اللمس', 'Botones táctiles'),
    'Own buttons for each game': ('Свои кнопки для каждой игры', 'Her oyun için ayrı düğmeler',
                                  'أزرار خاصة بكل لعبة', 'Botones propios para cada juego'),
    'Football, volleyball with basketball, and the City each remember the size and place of your buttons. Set them while you play there.': (
        'Футбол, волейбол с баскетболом и Город запоминают размер и место ваших кнопок. Настраивайте их прямо во время игры там.',
        'Futbol, voleybol ile basketbol ve Şehir, düğmelerinin boyutunu ve yerini ayrı ayrı hatırlar. Orada oynarken ayarla.',
        'كرة القدم، والطائرة مع السلة، والمدينة: كل منها يتذكر حجم أزرارك ومكانها. اضبطها أثناء اللعب هناك.',
        'Fútbol, voleibol con baloncesto y la Ciudad recuerdan cada uno el tamaño y el lugar de tus botones. Ajústalos mientras juegas allí.'),
    'Size and place of the buttons': ('Размер и место кнопок', 'Düğmelerin boyutu ve yeri', 'حجم الأزرار ومكانها',
                                      'Tamaño y lugar de los botones'),
    'Speed': ('Скорость', 'Hız', 'السرعة', 'Velocidad'),
    'Smoother game (weak phones)': ('Плавнее игра (слабые телефоны)', 'Daha akıcı oyun (zayıf telefonlar)',
                                    'لعبة أكثر سلاسة (الهواتف الضعيفة)', 'Juego más fluido (móviles modestos)'),
    'Lowers the game\'s own graphics settings. Untick it and they are back as they were.': (
        'Снижает настройки графики самой игры. Снимите галочку, и всё станет как было.',
        'Oyunun kendi grafik ayarlarını düşürür. İşareti kaldırınca eski haline döner.',
        'يخفّض إعدادات الرسوم في اللعبة نفسها. أزل العلامة لتعود كما كانت.',
        'Baja los ajustes gráficos del propio juego. Desmárcalo y vuelven a como estaban.'),
    'Show FPS': ('Показывать FPS', 'FPS göster', 'إظهار FPS', 'Mostrar FPS'),
    'The old settings could not be saved, so nothing was changed.': (
        'Не удалось сохранить старые настройки, ничего не изменено.', 'Eski ayarlar kaydedilemedi, hiçbir şey değişmedi.',
        'تعذّر حفظ الإعدادات القديمة، لم يتغير شيء.', 'No se pudieron guardar los ajustes antiguos; no se cambió nada.'),
    'BSM Resources': ('BSM Resources', 'BSM Resources', 'BSM Resources', 'BSM Resources'),
    'Installed, not on servers yet': ('Установлено, на серверах ещё нет', 'Kurulu, sunucularda henüz yok',
                                      'مثبّت، ليس على السيرفرات بعد', 'Instalado, aún no en los servidores'),
    'Show the packs only on BSM servers': (
        'Показывать наборы только на серверах BSM', 'Paketleri yalnızca BSM sunucularında göster',
        'إظهار الحزم على سيرفرات BSM فقط', 'Mostrar los paquetes solo en los servidores BSM'),
    'Coming soon': ('Скоро', 'Yakında', 'قريبًا', 'Próximamente'),
    'Not for this device yet': ('Пока не для этого устройства', 'Henüz bu cihaz için değil',
                                'غير متاح لهذا الجهاز بعد', 'Aún no para este dispositivo'),
    'Will be updated': ('Будет обновлён', 'Güncellenecek', 'سيُحدَّث', 'Se actualizará'),
    'Will be installed': ('Будет установлен', 'Kurulacak', 'سيُثبَّت', 'Se instalará'),
    'Will be switched off': ('Будет отключён', 'Kapatılacak', 'سيُوقَف', 'Se desactivará'),
    'Installed': ('Установлен', 'Kurulu', 'مثبَّت', 'Instalado'),
    'Update available': ('Есть обновление', 'Güncelleme var', 'يوجد تحديث', 'Actualización disponible'),
    'Not installed': ('Не установлен', 'Kurulu değil', 'غير مثبَّت', 'No instalado'),
    'BSM Mod is on and manages the stadium look itself, so BSM Resources stays off. To use BSM Resources, turn BSM Mod off in Settings > Plugins and restart the game.': (
        'BSM Mod включён и сам управляет видом стадиона, поэтому BSM Resources не работает. Чтобы пользоваться '
        'BSM Resources, выключите BSM Mod в Настройки > Плагины и перезапустите игру.',
        'BSM Mod açık ve stadyum görünümünü kendisi yönetiyor; bu yüzden BSM Resources kapalı kalır. BSM '
        'Resources\'ı kullanmak için Ayarlar > Eklentiler bölümünden BSM Mod\'u kapatıp oyunu yeniden başlatın.',
        'BSM Mod مفعّل ويدير مظهر الملعب بنفسه، لذلك يبقى BSM Resources متوقفًا. لاستخدام BSM Resources أوقف '
        'BSM Mod من الإعدادات > الإضافات وأعد تشغيل اللعبة.',
        'BSM Mod está activado y gestiona él mismo el aspecto del estadio, así que BSM Resources queda apagado. '
        'Para usar BSM Resources, desactiva BSM Mod en Ajustes > Plugins y reinicia el juego.'),
    'Tick the packs you want to use, then press Apply.': (
        'Отметьте наборы, которые хотите использовать, и нажмите «Применить».',
        'Kullanmak istediğiniz paketleri işaretleyin, sonra Uygula\'ya basın.',
        'حدّد الحزم التي تريد استخدامها ثم اضغط «تطبيق».',
        'Marca los paquetes que quieres usar y pulsa Aplicar.'),
    'Loading the pack list...': ('Загрузка списка наборов...', 'Paket listesi yükleniyor...',
                                 'جارٍ تحميل قائمة الحزم...', 'Cargando la lista de paquetes...'),
    'Apply': ('Применить', 'Uygula', 'تطبيق', 'Aplicar'),
    'Restore game files': ('Вернуть файлы игры', 'Oyun dosyalarını geri yükle', 'استعادة ملفات اللعبة',
                           'Restaurar archivos del juego'),
    'Every pack is signed by BSM and checked before anything is written. The game\'s own files are kept and can be put back at any time.': (
        'Каждый набор подписан BSM и проверяется до записи. Исходные файлы игры сохраняются, и их можно вернуть '
        'в любой момент.',
        'Her paket BSM tarafından imzalanır ve yazılmadan önce doğrulanır. Oyunun kendi dosyaları saklanır ve '
        'istediğiniz zaman geri konulabilir.',
        'كل حزمة موقّعة من BSM وتُفحص قبل كتابة أي شيء. تُحفظ ملفات اللعبة الأصلية ويمكن إعادتها في أي وقت.',
        'Cada paquete está firmado por BSM y se comprueba antes de escribir nada. Los archivos propios del '
        'juego se conservan y se pueden restaurar cuando quieras.'),
    'Put the original game files back?': ('Вернуть исходные файлы игры?',
                                          'Özgün oyun dosyaları geri konulsun mu?',
                                          'إعادة ملفات اللعبة الأصلية؟',
                                          '¿Restaurar los archivos originales del juego?'),
    'All packs are switched off.': ('Все наборы будут отключены.', 'Tüm paketler kapatılır.',
                                    'ستُوقَف كل الحزم.', 'Se desactivan todos los paquetes.'),
    'Restore': ('Вернуть', 'Geri yükle', 'استعادة', 'Restaurar'),
    'Game default': ('Как в игре', 'Oyunun varsayılanı', 'افتراضي اللعبة', 'Predeterminado del juego'),
    'Light': ('Светлый', 'Açık', 'فاتح', 'Claro'),
    'Dark': ('Тёмный', 'Koyu', 'داكن', 'Oscuro'),
})


# ==================================================================================================
# plugins/resources/plugin.py: BSM Resources: the plugin class (entry point the game loads).
# ==================================================================================================
# ba_meta export babase.Plugin
class BsmResources(babase.Plugin):
    """BSM Resources: BSM resource packs (stadium, goals, ball, grass) with one list of ticks."""

    def on_app_running(self) -> None:
        ctx = BsmContext(RESOURCES_ID, RESOURCES_VERSION, __file__)
        engine = ResourceEngine(ctx)
        _RES_ENGINE[0] = engine
        ctx.coexistence_notice()
        # A moment after start, so reading the game files does not slow the launch.
        babase.apptimer(3.0, engine.start)
        if not ctx.passive:
            engine.hook_connect()
            engine.touch_start()
            engine.quiet_start()
            offer_link(ctx)
            offer_family(ctx)
            babase.apptimer(47.0, lambda: check_for_update(ctx))
            self._update_timer = babase.AppTimer(6 * 3600.0, lambda: check_for_update(ctx), repeat=True)

    def has_settings_ui(self) -> bool:
        return True

    def show_settings_ui(self, source_widget=None) -> None:
        del source_widget       # we slide in as the next page, like the game's own Plugin Settings
        engine = _RES_ENGINE[0]
        if engine is None:
            bui.getsound('error').play()
            return
        if not engine.rows:
            engine.start()      # opened within the first seconds after launch
        open_plugin_window(lambda: ResourcesWindow(transition='in_right'))
