#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Site Mirror - faithful offline mirror of websites (real browser + local replay)
===============================================================================

What it does
------------
* CAPTURES with real Chromium (Playwright): executes JS, scrolls pages
  (lazy loading / parallax / IntersectionObserver) and records EVERY network
  response (HTML, CSS, JS, fonts, images, XHR/fetch, JSON, GET and POST).
* SITEMAP: reads robots.txt + sitemap.xml (nested indexes, .gz) and fills the
  URL list; additionally follows links found in the rendered DOM.
* REPLAYS locally with a small replay server (127.0.0.1 only) that serves
  exactly the recorded responses, including query strings and APIs.
* DOUBLE-CLICK: every mirror contains the launchers "Open_site.pyw / .bat /
  .command / .sh" (stdlib only, no Playwright): they start the replay server
  and open the browser. Additionally the "Library" tab of the GUI opens any
  mirror with a double-click.

Requirements
------------
Python >= 3.9 (tkinter included)   +   pip install playwright
                                  +   playwright install chromium
(the GUI has the "Install dependencies" button that does both)

Usage
-----
    python site_mirror.py                       # GUI
    python site_mirror.py https://example.org   # CLI (headless crawl)
    python site_mirror.py --serve FOLDER        # serve an existing mirror

Known limitations (inevitable for any static mirror)
----------------------------------------------------
Server-side logic (search, forms, login), WebSocket/SSE, DRM/HLS video,
URLs built dynamically at runtime by JS on uncaptured hosts, aggressive
anti-bot systems. Use only on sites you own or in compliance with ToS /
robots.txt / copyright.
"""
from __future__ import annotations

import argparse
import asyncio
import base64
import hashlib
import html as html_lib
import importlib.util
import json
import mimetypes
import os
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
import webbrowser
import zlib
from dataclasses import dataclass, field
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Callable, Optional
from urllib.parse import unquote, urlsplit, urlunsplit
import urllib.request
from urllib.robotparser import RobotFileParser

try:  # tkinter may be missing (headless server, console-mode launcher)
    import tkinter as tk
    from tkinter import filedialog, messagebox, scrolledtext, ttk
except Exception:  # pragma: no cover
    tk = None

APP_NAME = "Site Mirror"
ENGINE_FILE = "site_mirror.py"
MANIFEST_VERSION = 1

# Embedded application icon (64x64 PNG, base64)
ICON_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAFMElEQVR42u2br28jORTH30SRRgopCWnB"
    "kC4IDsmC/AcmF2mPbNmqBeHBBYPDA6ZatktupUY6mRQXtCQ4oEMKtmRISSSzAxv3HNfPfv4xSe+2Js1M"
    "54e/H7/3/PxjMthjKc7vHqjXPl59/LCPOmV7Fiw8bs/3ASRrWbRIBUA9Tgkja0G4aBuA/J0CRNay8DYA"
    "JAWRJRAvDg0AAPJQCFmiVhcW4SIBgNwCIo+xhixSvC8AKoScAMP01xtClsDkhQ+A5/XtJ9d7jgbjH54A"
    "8lCXyCLE20C8nKcI9gCig7DCoEDIEog3tj4mvFcMdo6rki0uLvlUPbd5XFNBYFZAhtANFI+2vi5cF0wp"
    "+j0SiHy25iI5EldyABDF+d2DDUIWKR5tdZfwqmRcJnYAUAAAXFxyZrtHtQzEGvTfTkvIPKI9Kj5EuBSr"
    "uoD+Pw8QLgho7+ByAYEEt2DxNnEKFOt1vWKw4xYKBKFZhbB0rQAA0HGYvrDASCpeB6G4iDNObOshXI1m"
    "Go5nHn6/c06KpwQ5Xfz1nN3L380GVv0eDOXxZMZHvtCkNSiWgLqBHg+6Iebv07dLEapoTeRKPdauYz6W"
    "o7gD2Q0yh+kLkxVQW78qGe/3oK+LduUBOoxmAw01MGoAjBagWgHVAoSeylL7d0y4z72ueKAGRs0KhGOM"
    "8a8FOHzfy++v5+ze1GpVyRZU8bpVSGtyAUXiARoLuoSW9xnCwvWc3U9mfFSVjOuCTaaOuYABVjGZ8ZF8"
    "vkeVhG202aU+hNr6zQZWVclWmOAIC1hUJVs0GwAAGHm4Qm57T8cQ/LxbXa3gtuJFjHgLkOLikk/luwIe"
    "s6OxOL976FAudrV+VbJFvwfD1KJtMPo9GGIQZD2VBAlt1E5sZWzd2D5ABFpCGgBSfEBgii4yIMZC6CD+"
    "74wDluhNztwCWtw4RiBCMGp0jgZN/m8ze3YK45/f2LPtoSdn/Kgtd5D1ovYG0THgEOavu8FeY8Ahg14b"
    "QbEDv3l5B/AO4B3A/rOvtkpIgO7GvnR0DANXv68X7frPtmvZeHf8sbypmXrualmP5PHypp6y8QD47Zpc"
    "l4yQCTqTIV8AauE1fEeTqvEA5l9On3yfOftaH//1falPjBinyTrbuTHbzInTFe6fYB0i3pYRhooHAJh/"
    "OX368/MfpkmQ1wBSJB6TGR/5QmgjHQ4p0TFAsYThyRk/oriDr/jZ13rl0frDVABeXOBoMP7xvL79tHlc"
    "GydFlFma1ckZn9oghLS8ryi13i6X7gL8WjSM3NQIygLngtcA7PR1dH8DZr/j/49XHz9QY0Au59qxzQuy"
    "yKkxXsOtHu0PJNjbBXJkMsFriNpsfrX4z2/sedvyaAJlOr+8qaeJYoC1d7MtjZFzAktm5pwdwrK3mG5Q"
    "5gI3q+ZvrPuTS2Mdqr9ogcXpCuqESeykRSqfd44FtKQIe9BLcUG4uOSs2UAj3YICIzEwow7q8nhuiAG5"
    "2i0SewdWlYxPZuj+ADAtnav5visGOLpJqwUY9wgRlsl34gElJmDxoOUYcAfIsrh1OIy4wqvVVXW7GsUd"
    "KMvcElYbsSBkkxTqBtvjXHUHLFM0QUCsQf/fcehoUGl968Duze8T1OcDKEUTDxCyT9ADwg4M352ilFkc"
    "3b0M22AAAjZJkkaDyjhBWLLEV3mC6hY+QGzxpI29wu+7xX0q8lt/L6BBcAn/f34xgkDwAfDf/2aI4BIY"
    "iBgAJsFBJp8UAGINewdwsO8GPUCkBJBEeHIABhCtAXiT3w4TYEQBaOvr8X8AwZkxtxYfs/oAAAAASUVO"
    "RK5CYII="
)

TRACKER_DOMAINS = (
    "google-analytics.com", "googletagmanager.com", "doubleclick.net",
    "googlesyndication.com", "googleadservices.com", "connect.facebook.net",
    "facebook.net", "hotjar.com", "clarity.ms", "segment.io", "segment.com",
    "mixpanel.com", "fullstory.com", "sentry.io", "bat.bing.com",
    "analytics.tiktok.com", "snap.licdn.com", "px.ads.linkedin.com",
    "plausible.io", "amplitude.com", "hs-analytics.net", "hotjar.io",
)
TRACKER_URL_RE = re.compile(
    r"^https?://([^/]*\.)?(" + "|".join(re.escape(d) for d in TRACKER_DOMAINS) + r")(:\d+)?(/|$)",
    re.I,
)
# Links to "downloadable" files: do not navigate with the browser, download directly
FILE_EXTS = {
    ".pdf", ".zip", ".rar", ".7z", ".gz", ".tgz", ".tar", ".bz2", ".xz",
    ".mp3", ".mp4", ".m4a", ".wav", ".ogg", ".webm", ".mov", ".avi", ".mkv",
    ".doc", ".docx", ".xls", ".xlsx", ".ppt", ".pptx", ".odt", ".ods",
    ".epub", ".mobi", ".apk", ".exe", ".msi", ".dmg", ".iso", ".deb", ".rpm",
    ".csv", ".bin",
}
WIN_RESERVED = {"CON", "PRN", "AUX", "NUL", *(f"COM{i}" for i in range(1, 10)),
                *(f"LPT{i}" for i in range(1, 10))}
_BAD_CHARS = re.compile(r'[<>:"|?*\\\x00-\x1f]')

# ============================================================================
# Utility
# ============================================================================


def strip_www(host: str) -> str:
    host = (host or "").lower()
    return host[4:] if host.startswith("www.") else host


def host_id(p) -> str:
    """Host identifier without www and with port if non-standard: 'example.org', 'localhost:8080'."""
    h = (p.hostname or "").lower()
    try:
        port = p.port
    except ValueError:
        port = None
    return strip_www(h + (f":{port}" if port and port not in (80, 443) else ""))


def safe_seg(seg: str, maxlen: int = 100) -> str:
    """Path segment valid on Windows/macOS/Linux."""
    seg = _BAD_CHARS.sub("_", seg).rstrip(" .")
    if not seg:
        seg = "_"
    if seg.split(".")[0].upper() in WIN_RESERVED:
        seg = "_" + seg
    if len(seg) > maxlen:
        stem, ext = os.path.splitext(seg)
        ext = ext[:12]
        seg = stem[: maxlen - len(ext) - 9] + "~" + hashlib.md5(seg.encode()).hexdigest()[:8] + ext
    return seg


def local_key(url: str, main: str) -> str:
    """Original URL -> local path (path+query) used by the replay.
    Main host: /path?q   -   Other hosts: /__ext/<host>/path?q"""
    p = urlsplit(url)
    path = p.path or "/"
    q = "?" + p.query if p.query else ""
    if host_id(p) == main:
        return path + q
    return f"/__ext/{p.netloc}{path}{q}"


def norm_url(u: str) -> Optional[str]:
    try:
        p = urlsplit(u.strip())
        if p.scheme not in ("http", "https") or not p.hostname:
            return None
        port = p.port
    except ValueError:
        return None
    netloc = p.hostname.lower() + (f":{port}" if port and port not in (80, 443) else "")
    return urlunsplit((p.scheme, netloc, p.path or "/", p.query, ""))


def text_kind(ct: str) -> Optional[str]:
    """Classify rewritable content-types: html | css | js (None = binary)."""
    t = (ct or "").split(";")[0].strip().lower()
    if not t:
        return None
    if t in ("text/html", "application/xhtml+xml"):
        return "html"
    if t == "text/css":
        return "css"
    if t == "image/svg+xml" or t.endswith("+xml") or t in ("text/xml", "application/xml"):
        return "html"
    if t.startswith("text/") or "javascript" in t or "ecmascript" in t or t.endswith("json"):
        return "js"
    return None


def ext_for(ct: str) -> str:
    t = (ct or "").split(";")[0].strip().lower()
    table = {
        "application/json": ".json", "application/ld+json": ".json",
        "text/html": ".html", "text/plain": ".txt", "text/css": ".css",
        "application/javascript": ".js", "text/javascript": ".js",
        "application/xml": ".xml", "text/xml": ".xml", "image/svg+xml": ".svg",
    }
    return table.get(t) or mimetypes.guess_extension(t) or ".bin"


def fmt_bytes(n: float) -> str:
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} GB"


def make_ua(browser_version: str) -> str:
    if sys.platform == "darwin":
        plat = "Macintosh; Intel Mac OS X 10_15_7"
    elif sys.platform.startswith("linux"):
        plat = "X11; Linux x86_64"
    else:
        plat = "Windows NT 10.0; Win64; x64"
    return (f"Mozilla/5.0 ({plat}) AppleWebKit/537.36 (KHTML, like Gecko) "
            f"Chrome/{browser_version} Safari/537.36")


def open_path(path: str) -> None:
    try:
        if sys.platform.startswith("win"):
            os.startfile(path)  # type: ignore[attr-defined]
        elif sys.platform == "darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
    except Exception:
        pass


def load_icon() -> Optional["tk.PhotoImage"]:
    """Load the embedded application icon."""
    if tk is None:
        return None
    try:
        data = base64.b64decode(ICON_B64)
        return tk.PhotoImage(data=data)
    except Exception:
        return None


# ============================================================================
# Sitemap (intentionally WITHOUT XML parser: regex on <loc>, immune to XXE/entity bombs)
# ============================================================================

_LOC_RE = re.compile(r"<loc>\s*(?:<!\[CDATA\[)?\s*(.*?)\s*(?:\]\]>)?\s*</loc>", re.S | re.I)
MAX_SITEMAP_BYTES = 64 * 1024 * 1024


def _maybe_gunzip(data: bytes) -> bytes:
    if data[:2] == b"\x1f\x8b":  # anti zip-bomb limit
        return zlib.decompressobj(16 + zlib.MAX_WBITS).decompress(data, MAX_SITEMAP_BYTES)
    return data


async def read_sitemaps(start_url: str, fetch: Callable, log: Callable[[str], None],
                        max_urls: int = 200_000) -> list:
    """Return the list of site URLs found in the sitemaps.
    Follows only nested sitemaps on the SAME host (no SSRF to other hosts)."""
    p = urlsplit(start_url)
    base = f"{p.scheme}://{p.netloc}"
    main = host_id(p)
    maps: list = []
    robots = await fetch(base + "/robots.txt")
    if robots:
        for line in robots.decode("utf-8", "replace").splitlines():
            if line.lower().startswith("sitemap:"):
                maps.append(line.split(":", 1)[1].strip())
    if not maps:
        maps = [base + x for x in ("/sitemap.xml", "/sitemap_index.xml", "/sitemap-index.xml",
                                   "/wp-sitemap.xml", "/sitemap.xml.gz")]
    todo = [(m, 0) for m in maps]
    seen, urls, dedup = set(), [], set()
    fetched = 0
    while todo and fetched < 500 and len(urls) < max_urls:
        sm, depth = todo.pop(0)
        sp = urlsplit(sm)
        if (sm in seen or depth > 4 or sp.scheme not in ("http", "https")
                or host_id(sp) != main):
            continue
        seen.add(sm)
        data = await fetch(sm)
        if not data:
            continue
        fetched += 1
        text = _maybe_gunzip(data).decode("utf-8", "replace")
        locs = [html_lib.unescape(x.strip()) for x in _LOC_RE.findall(text)]
        if not locs and not text.lstrip().startswith("<"):  # text sitemap
            locs = [ln.strip() for ln in text.splitlines() if ln.strip().startswith("http")]
        if re.search(r"<sitemapindex", text, re.I):
            todo.extend((loc, depth + 1) for loc in locs)
            log(f"Sitemap index: {sm} ({len(locs)} sub-sitemaps)")
        else:
            added = 0
            for loc in locs:
                n = norm_url(loc)
                if n and n not in dedup:
                    dedup.add(n)
                    urls.append(n)
                    added += 1
            log(f"Sitemap: {sm} -> {added} URLs")
    if not urls:
        log("No sitemap found (or empty).")
    return urls


def urllib_fetcher() -> Callable:
    async def fetch(url: str) -> Optional[bytes]:
        if not url.startswith(("http://", "https://")):  # no file:// & co.
            return None

        def _do() -> Optional[bytes]:
            req = urllib.request.Request(url, headers={
                "User-Agent": make_ua("124.0.0.0"), "Accept": "*/*"})
            try:
                with urllib.request.urlopen(req, timeout=20) as r:
                    return r.read(MAX_SITEMAP_BYTES)
            except Exception:
                return None
        return await asyncio.to_thread(_do)
    return fetch


# ============================================================================
# URL rewriting (captured origins -> local paths)
# ============================================================================

_INTEGRITY_RE = re.compile(r"""\s+integrity\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+)""", re.I)
_CSP_META_RE = re.compile(r"""<meta[^>]+http-equiv\s*=\s*["']?content-security-policy[^>]*>""", re.I)


class Rewriter:
    """Replace absolute origins with root-relative paths handled by the replay.
      https://main-host/x   ->  /x
      https://cdn.other.com/x.js  ->  /__ext/cdn.other.com/x.js
    Also covers the JSON-escaped form (https:\\/\\/host\\/x) and protocol-relative."""

    def __init__(self, main: str, ext_hosts: set, block_trackers: bool):
        self.main = main
        self.main_hosts = {main, "www." + main}
        hosts = self.main_hosts | {h.lower() for h in ext_hosts}
        alts = "|".join(re.escape(h) for h in sorted(hosts, key=len, reverse=True))
        if block_trackers:
            alts += r"|(?:[\w-]+\.)*(?:" + "|".join(re.escape(d) for d in TRACKER_DOMAINS) + ")"
        self.pat = re.compile(
            r"(?<![\w.\-])(?:https?:)?(?:\\?/){2}(?P<host>" + alts + r")"
            r"(?![\w\-]|\.\w|:\d)(?P<sl>\\?/)?", re.I)

    def _repl(self, m: "re.Match", kind: str) -> str:
        host = m.group("host").lower()
        sl = m.group("sl") or ""
        if host in self.main_hosts:
            if sl:
                return sl
            return "/" if kind in ("html", "css") else ""   # BASE_URL + "/api" -> "/api"
        return "/__ext/" + host + sl

    def rewrite(self, text: str, kind: str) -> str:
        out = self.pat.sub(lambda m: self._repl(m, kind), text)
        if kind == "html":
            out = _INTEGRITY_RE.sub("", out)      # SRI invalid after rewrite
            out = _CSP_META_RE.sub("", out)       # CSP would block local replay
        return out


# ============================================================================
# Crawler
# ============================================================================


@dataclass
class Config:
    start_url: str
    out_dir: str
    workers: int = 3
    max_pages: int = 500          # 0 = unlimited
    max_depth: int = 6
    delay: float = 0.5
    page_timeout: int = 45
    max_file_mb: int = 150
    use_sitemap: bool = True
    follow_links: bool = True
    include_subdomains: bool = False
    respect_robots: bool = True
    block_trackers: bool = True
    autoscroll: bool = True
    headless: bool = True
    manual_login: bool = False
    include_re: str = ""
    exclude_re: str = r"(?i)/(logout|signout|log-out)\b"
    seed_urls: list = field(default_factory=list)


JS_LINKS = """() => { const out = [];
  for (const a of document.querySelectorAll('a[href],area[href]')) {
    let h = a.href; if (h && typeof h !== 'string') h = h.baseVal || '';
    if (!h) continue; try { out.push(new URL(h, document.baseURI).href); } catch (e) {}
  } return out; }"""

JS_SCROLL = """async () => {
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  let last = -1, same = 0;
  for (let i = 0; i < 400; i++) {
    const h = document.documentElement.scrollHeight;
    window.scrollBy(0, Math.max(300, innerHeight * 0.8));
    await sleep(140);
    if (window.scrollY + innerHeight >= document.documentElement.scrollHeight - 2) {
      if (h === last) { if (++same >= 3) break; } else same = 0;
      last = h; await sleep(250);
    }
  }
  window.scrollTo(0, 0); await sleep(200);
}"""


class Crawler:
    def __init__(self, cfg: Config, emit: Callable):
        self.cfg = cfg
        self.emit = emit
        p = urlsplit(cfg.start_url)
        self.scheme = p.scheme
        self.start_netloc = p.netloc.lower()
        self.main = host_id(p)
        self.entries: dict = {}
        self.used: set = set()
        self.ext_hosts: set = set()
        self.seen: set = set()
        self.total = self.done = self.assets = self.bytes = 0
        self.failed: list = []
        self.pending: set = set()
        self.tasks: list = []
        self.loop: Optional[asyncio.AbstractEventLoop] = None
        self.resume_evt: Optional[asyncio.Event] = None
        self.login_evt = threading.Event()
        self._stop = False
        self._last_progress = 0.0
        self.robots: Optional[RobotFileParser] = None
        self.mirror_dir: Optional[Path] = None
        self.site_dir: Optional[Path] = None
        self.max_bytes = cfg.max_file_mb * 1024 * 1024
        self.include = re.compile(cfg.include_re) if cfg.include_re else None
        self.exclude = re.compile(cfg.exclude_re) if cfg.exclude_re else None

    # ---- control from GUI thread -------------------------------------------------
    def start(self) -> None:
        threading.Thread(target=self._thread_main, daemon=True).start()

    def stop(self) -> None:
        self._stop = True
        self.login_evt.set()
        if self.loop:
            self.loop.call_soon_threadsafe(lambda: [t.cancel() for t in self.tasks])
            self.loop.call_soon_threadsafe(self.resume_evt.set)

    def pause(self, paused: bool) -> None:
        if self.loop and self.resume_evt:
            self.loop.call_soon_threadsafe(self.resume_evt.clear if paused else self.resume_evt.set)

    def log(self, msg: str) -> None:
        self.emit("log", msg)

    # ---- main crawler thread ----------------------------------------------------
    def _thread_main(self) -> None:
        summary: dict = {"ok": False}
        try:
            asyncio.run(self._run())
            summary = self._finalize()
        except Exception as e:  # noqa: BLE001
            msg = str(e)
            if "Executable doesn't exist" in msg or "playwright install" in msg:
                msg = ("Chromium not installed: use 'Install dependencies' "
                       "(or: python -m playwright install chromium).")
            self.emit("log", f"ERROR: {msg}")
            if self.entries:
                try:
                    summary = self._finalize()
                except Exception as e2:  # noqa: BLE001
                    self.emit("log", f"ERROR during finalization: {e2}")
        self.emit("done", summary)

    async def _run(self) -> None:
        from playwright.async_api import async_playwright  # delayed import

        cfg = self.cfg
        self.loop = asyncio.get_running_loop()
        self.resume_evt = asyncio.Event()
        self.resume_evt.set()
        self.queue: asyncio.Queue = asyncio.Queue()
        ts = datetime.now().strftime("%Y%m%d-%H%M%S")
        self.mirror_dir = Path(cfg.out_dir).expanduser() / f"{safe_seg(self.main)}_{ts}"
        self.site_dir = self.mirror_dir / "site"
        self.site_dir.mkdir(parents=True, exist_ok=True)
        self.log(f"Mirror folder: {self.mirror_dir}")

        async with async_playwright() as pw:
            args = ["--disable-blink-features=AutomationControlled",
                    "--autoplay-policy=no-user-gesture-required"]
            if os.environ.get("SITEMIRROR_NO_SANDBOX"):
                args.append("--no-sandbox")
            browser = await pw.chromium.launch(
                headless=cfg.headless and not cfg.manual_login, args=args)
            self.ctx = await browser.new_context(
                user_agent=make_ua(browser.version), viewport={"width": 1440, "height": 900},
                ignore_https_errors=True, service_workers="block")
            self.ctx.on("response", lambda r: self._spawn(self._on_response(r)))
            if cfg.block_trackers:
                async def _abort(route):
                    await route.abort()
                await self.ctx.route(TRACKER_URL_RE, _abort)
            try:
                await self._crawl()
            finally:
                await self._drain(10)
                await self.ctx.close()
                await browser.close()

    async def _crawl(self) -> None:
        cfg = self.cfg
        base = f"{self.scheme}://{self.start_netloc}"

        async def fetch(url: str) -> Optional[bytes]:
            try:
                r = await self.ctx.request.get(url, timeout=20000)
                return await r.body() if r.status < 400 else None
            except Exception:
                return None

        if cfg.respect_robots:
            data = await fetch(base + "/robots.txt")
            if data:
                self.robots = RobotFileParser()
                self.robots.parse(data.decode("utf-8", "replace").splitlines())
                self.log("robots.txt loaded (will be respected).")

        if cfg.manual_login:
            page = await self.ctx.new_page()
            await page.goto(cfg.start_url, timeout=cfg.page_timeout * 1000)
            self.emit("need_login")
            while not self.login_evt.is_set() and not self._stop:
                await asyncio.sleep(0.3)
            await page.close()
            if self._stop:
                return

        seeds = [cfg.start_url] + list(cfg.seed_urls)
        if cfg.use_sitemap:
            self.log("Reading sitemap...")
            sm = await read_sitemaps(cfg.start_url, fetch, self.log)
            seeds += sm
            self.emit("sitemap", sm)
        for s in seeds:
            self._enqueue(s, 0)
        if self.total == 0:
            self.log("No URLs to download (check scope/filters).")
            return
        self.log(f"Queued: {self.total} URLs. Starting {cfg.workers} workers...")
        self.tasks = [asyncio.ensure_future(self._worker(i)) for i in range(max(1, min(8, cfg.workers)))]
        await asyncio.gather(*self.tasks, return_exceptions=True)

    # ---- scheduling -------------------------------------------------------------
    def _canon(self, url: str) -> Optional[str]:
        u = norm_url(url)
        if not u:
            return None
        p = urlsplit(u)
        if host_id(p) == self.main:   # unify http/https and www/apex
            u = urlunsplit((self.scheme, self.start_netloc, p.path, p.query, ""))
        return u

    def _in_scope(self, url: str) -> bool:
        p = urlsplit(url)
        host = host_id(p)
        if host == self.main:
            return True
        return self.cfg.include_subdomains and (p.hostname or "").endswith("." + self.main.split(":")[0])

    def _enqueue(self, url: str, depth: int) -> bool:
        u = self._canon(url)
        if not u or u in self.seen or not self._in_scope(u):
            return False
        if self.include and not self.include.search(u):
            return False
        if self.exclude and self.exclude.search(u):
            return False
        if self.cfg.max_pages and self.total >= self.cfg.max_pages:
            return False
        self.seen.add(u)
        self.total += 1
        self.queue.put_nowait((u, depth))
        self.emit("status", u, "queued")
        return True

    async def _worker(self, wid: int) -> None:
        page = await self.ctx.new_page()
        active_flag = False
        try:
            while not self._stop:
                await self.resume_evt.wait()
                try:
                    url, depth = await asyncio.wait_for(self.queue.get(), timeout=1.0)
                except asyncio.TimeoutError:
                    if self.queue.empty() and self._active == 0:
                        break
                    continue
                self._active += 1
                active_flag = True
                try:
                    await self._process(page, url, depth)
                except asyncio.CancelledError:
                    raise
                except Exception as e:  # noqa: BLE001
                    self._fail(url, f"error: {str(e).splitlines()[0][:120]}")
                finally:
                    self._active -= 1
                    active_flag = False
                    self.done += 1
                    self._progress(force=True)
                await asyncio.sleep(self.cfg.delay)
        finally:
            if active_flag:
                self._active -= 1
            try:
                await page.close()
            except Exception:
                pass

    _active = 0

    def _fail(self, url: str, reason: str) -> None:
        self.failed.append((url, reason))
        self.emit("status", url, reason)
        self.log(f"[!] {url} -> {reason}")

    async def _process(self, page, url: str, depth: int) -> None:
        cfg = self.cfg
        if self.robots and not self.robots.can_fetch("*", url):
            self._fail(url, "blocked by robots.txt")
            return
        self.emit("status", url, "in progress")
        if os.path.splitext(urlsplit(url).path)[1].lower() in FILE_EXTS:
            await self._fetch_direct(url)
            self.emit("status", url, "file ok")
            return
        to = cfg.page_timeout * 1000
        try:
            resp = await page.goto(url, wait_until="load", timeout=to)
        except Exception as e:  # noqa: BLE001
            if "Download is starting" in str(e):
                await self._fetch_direct(url)
                self.emit("status", url, "file ok")
                return
            if "Timeout" in str(e):
                resp = None       # slow page: continue with what we have
                self.log(f"[~] 'load' timeout on {url}, continuing anyway")
            else:
                raise
        try:
            await page.wait_for_load_state("networkidle", timeout=min(15000, to))
        except Exception:
            pass
        if cfg.autoscroll:
            try:
                await asyncio.wait_for(page.evaluate(JS_SCROLL), 90)
                await page.wait_for_load_state("networkidle", timeout=8000)
            except Exception:
                pass
        await asyncio.sleep(0.6)
        await self._drain(8)
        status = resp.status if resp else 0
        if status >= 400:
            self._fail(url, f"HTTP {status}")
            return
        if cfg.follow_links and depth < cfg.max_depth:
            try:
                links = await page.evaluate(JS_LINKS)
            except Exception:
                links = []
            for link in links:
                self._enqueue(link, depth + 1)
        self.emit("status", url, "ok")

    async def _fetch_direct(self, url: str) -> None:
        r = await self.ctx.request.get(url, timeout=self.cfg.page_timeout * 1000)
        headers = {k.lower(): v for k, v in r.headers.items()}
        cl = headers.get("content-length", "")
        if cl.isdigit() and int(cl) > self.max_bytes:
            raise RuntimeError(f"file exceeds limit ({fmt_bytes(int(cl))})")
        if r.status >= 400:
            raise RuntimeError(f"HTTP {r.status}")
        key = f"GET {local_key(r.url, self.main)}"
        if key not in self.entries:
            self._store(key, r.url, r.status, headers.get("content-type", ""), await r.body(), None)

    # ---- capture responses ---------------------------------------------------------
    def _spawn(self, coro) -> None:
        t = asyncio.ensure_future(coro)
        self.pending.add(t)
        t.add_done_callback(self.pending.discard)

    async def _drain(self, timeout: float) -> None:
        end = time.time() + timeout
        while self.pending and time.time() < end:
            await asyncio.sleep(0.05)

    async def _on_response(self, resp) -> None:
        try:
            req = resp.request
            method, url, status = req.method, resp.url, resp.status
            if method not in ("GET", "POST") or not url.startswith(("http://", "https://")):
                return
            if status in (206, 304) or status >= 400:
                return
            post_hash = None
            if method == "POST":
                post_hash = hashlib.sha1(req.post_data_buffer or b"").hexdigest()[:16]
            key = f"{method} {local_key(url, self.main)}" + (f"#{post_hash}" if post_hash else "")
            if key in self.entries:
                return
            headers = {k.lower(): v for k, v in resp.headers.items()}
            self._note_host(url)
            if 300 <= status < 400:
                self.entries[key] = {"f": None, "s": status, "t": "", "l": headers.get("location", "")}
                return
            cl = headers.get("content-length", "")
            if cl.isdigit() and int(cl) > self.max_bytes:
                self.log(f"[~] skipped (too large, {fmt_bytes(int(cl))}): {url[:100]}")
                return
            body = await resp.body()
            if len(body) > self.max_bytes:
                return
            self._store(key, url, status, headers.get("content-type", ""), body, post_hash)
        except Exception:
            pass    # body unavailable (interrupted navigation, etc.)

    def _note_host(self, url: str) -> None:
        p = urlsplit(url)
        if host_id(p) != self.main:
            self.ext_hosts.add(p.netloc.lower())

    # ---- save to disk -----------------------------------------------------
    def _blob_path(self, url: str, method: str, post_hash: Optional[str], ct: str) -> str:
        h = hashlib.sha1(f"{method} {url} {post_hash}".encode()).hexdigest()
        ext = os.path.splitext(urlsplit(url).path)[1]
        if not re.fullmatch(r"\.[A-Za-z0-9]{1,8}", ext or ""):
            ext = ext_for(ct)
        rel = f"__blobs/{h[:2]}/{h}{ext}"
        self.used.add(rel.lower())
        return rel

    def _alloc(self, url: str, ct: str, method: str, post_hash: Optional[str]) -> str:
        p = urlsplit(url)
        path = unquote(p.path) or "/"
        parts = [x for x in path.split("/") if x not in ("", ".", "..")]
        kind = text_kind(ct)
        if path.endswith("/") or not parts:
            parts.append("index.html" if kind == "html" or not ct else "index" + ext_for(ct))
        elif "." not in parts[-1]:
            if kind == "html":
                parts.append("index.html")
            else:
                parts[-1] += ext_for(ct)
        if p.query or post_hash:
            tag = hashlib.md5(f"{p.query}|{post_hash}".encode()).hexdigest()[:8]
            stem, ext = os.path.splitext(parts[-1])
            parts[-1] = f"{stem}__{tag}{ext}"
        parts = [safe_seg(x) for x in parts]
        if host_id(p) != self.main:
            parts = ["__ext", safe_seg(p.netloc.replace(":", "_"))] + parts
        rel = "/".join(parts)
        if (rel.lower() in self.used or (self.site_dir / rel).is_dir()
                or (os.name == "nt" and len(str(self.site_dir / rel)) > 240)):
            return self._blob_path(url, method, post_hash, ct)
        self.used.add(rel.lower())
        return rel

    def _store(self, key: str, url: str, status: int, ct: str, body: bytes,
               post_hash: Optional[str]) -> None:
        method = key.split(" ", 1)[0]
        rel = self._alloc(url, ct, method, post_hash)
        for attempt in (0, 1):
            fp = self.site_dir / rel
            try:
                fp.parent.mkdir(parents=True, exist_ok=True)
                if fp.is_dir():
                    raise IsADirectoryError(rel)
                fp.write_bytes(body)
                break
            except OSError:   # file/folder conflict or invalid path -> hash blob
                if attempt:
                    raise
                rel = self._blob_path(url, method, post_hash, ct)
        self.entries[key] = {"f": rel, "s": status, "t": ct, "l": None}
        self.assets += 1
        self.bytes += len(body)
        self._progress()

    def _progress(self, force: bool = False) -> None:
        now = time.time()
        if force or now - self._last_progress > 0.25:
            self._last_progress = now
            self.emit("progress", self.done, self.total, self.assets, self.bytes)

    # ---- finalization -----------------------------------------------------------
    def _finalize(self) -> dict:
        if not self.entries:
            shutil.rmtree(self.mirror_dir, ignore_errors=True)
            self.emit("log", "No resources downloaded: folder removed.")
            return {"ok": False}
        self.emit("log", "Rewriting URLs and generating launchers...")
        rw = Rewriter(self.main, self.ext_hosts, self.cfg.block_trackers)
        changed = 0
        for e in self.entries.values():
            kind = text_kind(e.get("t", ""))
            if not e.get("f") or not kind:
                continue
            fp = self.site_dir / e["f"]
            try:
                if fp.stat().st_size > 40 * 1024 * 1024:
                    continue
                raw = fp.read_bytes()
                txt = raw.decode("utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            new = rw.rewrite(txt, kind)
            if new != txt:
                fp.write_bytes(new.encode("utf-8"))
                changed += 1
        meta = {
            "version": MANIFEST_VERSION, "main_host": self.main, "start_url": self.cfg.start_url,
            "start_key": "GET " + local_key(self.cfg.start_url, self.main),
            "ext_hosts": sorted(self.ext_hosts),
            "created": datetime.now().isoformat(timespec="seconds"),
            "pages": self.done, "files": self.assets, "bytes": self.bytes,
            "failed": len(self.failed), "stopped": self._stop,
        }
        _atomic_write(self.mirror_dir / "manifest.json", json.dumps({"entries": self.entries}))
        _atomic_write(self.mirror_dir / "meta.json", json.dumps(meta, indent=1))
        if self.failed:
            (self.mirror_dir / "error_report.txt").write_text(
                "\n".join(f"{u}\t{r}" for u, r in self.failed), encoding="utf-8")
        write_launchers(self.mirror_dir)
        self.log(f"Done: {self.assets} resources ({fmt_bytes(self.bytes)}), "
                 f"{changed} files rewritten, {len(self.failed)} errors.")
        return {"ok": True, "dir": str(self.mirror_dir), **meta}


def _atomic_write(path: Path, text: str) -> None:
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


# ============================================================================
# Launcher (double-click)
# ============================================================================

LAUNCHER_PYW = '''# -*- coding: utf-8 -*-
# Double-click: start the local replay server and open the site in the browser.
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import site_mirror
site_mirror.launcher_main(here)
'''
LAUNCHER_BAT = '''@echo off
cd /d "%~dp0"
where pythonw >nul 2>nul && (start "" pythonw Open_site.pyw & exit /b)
where pyw >nul 2>nul && (start "" pyw Open_site.pyw & exit /b)
python Open_site.pyw
'''
LAUNCHER_SH = '''#!/bin/bash
cd "$(dirname "$0")"
exec python3 Open_site.pyw
'''


def write_launchers(mirror_dir: Path) -> None:
    mirror_dir = Path(mirror_dir)
    me = Path(__file__).resolve()
    dest = mirror_dir / ENGINE_FILE
    if me != dest.resolve():
        shutil.copy2(me, dest)
    files = {"Open_site.pyw": LAUNCHER_PYW, "Open_site.bat": LAUNCHER_BAT,
             "Open_site.command": LAUNCHER_SH, "open_site.sh": LAUNCHER_SH}
    for name, content in files.items():
        f = mirror_dir / name
        f.write_text(content, encoding="utf-8", newline="\n" if name.endswith(("sh", "command")) else None)
        if name.endswith(("sh", "command")):
            try:
                os.chmod(f, 0o755)
            except OSError:
                pass


# ============================================================================
# Replay server (stdlib only)
# ============================================================================


class MirrorStore:
    def __init__(self, folder):
        self.root = Path(folder).resolve()
        self.site = (self.root / "site").resolve()
        self.entries: dict = json.loads((self.root / "manifest.json").read_text("utf-8"))["entries"]
        self.meta: dict = json.loads((self.root / "meta.json").read_text("utf-8"))
        self.main: str = self.meta["main_host"]
        self.start_key: str = self.meta.get("start_key", "GET /")
        self.ext_hosts = set(self.meta.get("ext_hosts", []))
        self.by_unq: dict = {}
        self.by_path: dict = {}
        for k, e in self.entries.items():
            method, rest = k.split(" ", 1)
            rest = rest.split("#", 1)[0]
            self.by_unq.setdefault((method, unquote(rest)), e)
            self.by_path[(method, unquote(rest.split("?", 1)[0]))] = e

    def lookup(self, method: str, target: str, post_hash: Optional[str]) -> Optional[dict]:
        if post_hash:
            e = self.entries.get(f"{method} {target}#{post_hash}")
            if e:
                return e
        e = self.entries.get(f"{method} {target}") or self.by_unq.get((method, unquote(target)))
        if e:
            return e
        path = unquote(target.split("?", 1)[0])           # e.g. cache-buster ?v=123
        for cand in (path, path.rstrip("/") or "/", path if path.endswith("/") else path + "/"):
            e = self.by_path.get((method, cand))
            if e:
                return e
        return None

    def localize(self, location: str) -> str:
        if location.startswith(("http://", "https://")):
            p = urlsplit(location)
            if host_id(p) == self.main or p.netloc.lower() in self.ext_hosts:
                return local_key(location, self.main)
        return location

    def file_path(self, rel: str) -> Optional[Path]:
        fp = (self.site / rel).resolve()
        try:
            fp.relative_to(self.site)         # block path traversal from tampered manifests
        except ValueError:
            return None
        return fp


def _make_handler(store: MirrorStore, allowed_hosts: set, on_miss: Optional[Callable]):
    class H(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        server_version = "SiteMirror"

        def log_message(self, *a):  # silent
            pass

        def _simple(self, code: int, body: bytes = b"", ctype="text/plain; charset=utf-8", extra=None):
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            for k, v in (extra or {}).items():
                self.send_header(k, v)
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(body)

        def _dispatch(self, method: str):
            try:
                self._handle(method)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                pass
            except Exception as e:  # noqa: BLE001
                try:
                    self._simple(500, f"Replay error: {e}".encode())
                except Exception:
                    pass

        do_GET = lambda self: self._dispatch("GET")        # noqa: E731
        do_HEAD = lambda self: self._dispatch("HEAD")      # noqa: E731
        do_POST = lambda self: self._dispatch("POST")      # noqa: E731
        do_OPTIONS = lambda self: self._dispatch("OPTIONS")  # noqa: E731

        def _handle(self, method: str):
            # anti DNS-rebinding: accept only the expected local Host
            if (self.headers.get("Host") or "").lower() not in allowed_hosts:
                return self._simple(403, b"Forbidden host")
            if method == "OPTIONS":
                return self._simple(204, b"", extra={
                    "Access-Control-Allow-Origin": "*", "Access-Control-Allow-Headers": "*",
                    "Access-Control-Allow-Methods": "GET, POST, OPTIONS"})
            post_hash = None
            if method == "POST":
                n = int(self.headers.get("Content-Length") or 0)
                body = self.rfile.read(min(n, 32 * 1024 * 1024)) if n > 0 else b""
                post_hash = hashlib.sha1(body).hexdigest()[:16]
            m = "GET" if method == "HEAD" else method
            target = self.path
            e = store.lookup(m, target, post_hash)
            if e is None and m == "GET":     # SPA fallback: route without extension -> root document
                last = target.split("?", 1)[0].rsplit("/", 1)[-1]
                if "." not in last and "text/html" in (self.headers.get("Accept") or ""):
                    e = store.entries.get(store.start_key)
            if e is None:
                if on_miss:
                    on_miss(f"MISS {method} {target[:160]}")
                return self._simple(404, f"Not present in mirror: {target}".encode())
            status = int(e["s"])
            if 300 <= status < 400:
                return self._simple(status, b"", extra={"Location": store.localize(e.get("l") or "/")})
            fp = store.file_path(e["f"]) if e.get("f") else None
            if not fp or not fp.is_file():
                return self._simple(404, b"File missing in mirror")
            size = fp.stat().st_size
            ctype = e.get("t") or mimetypes.guess_type(fp.name)[0] or "application/octet-stream"
            start, end, code = 0, size - 1, status
            rng = self.headers.get("Range")
            if rng and status == 200:
                mm = re.match(r"bytes=(\d*)-(\d*)$", rng.strip())
                if mm:
                    s, e2 = mm.groups()
                    if s == "" and e2:
                        start = max(0, size - int(e2))
                    elif s:
                        start = int(s)
                        end = min(int(e2), size - 1) if e2 else size - 1
                    if start > end or start >= size:
                        return self._simple(416, b"", extra={"Content-Range": f"bytes */{size}"})
                    code = 206
            self.send_response(code)
            if code == 204:
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                return
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(end - start + 1))
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Access-Control-Allow-Origin", "*")
            if code == 206:
                self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
            self.end_headers()
            if method == "HEAD":
                return
            with open(fp, "rb") as f:
                f.seek(start)
                left = end - start + 1
                while left > 0:
                    chunk = f.read(min(65536, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
    return H


class _Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = os.name != "nt"   # on Windows SO_REUSEADDR allows port-hijacking


class ReplayServer:
    """Replay server on 127.0.0.1. Deterministic port per site (same origin =
    persistent localStorage/IndexedDB across sessions)."""

    def __init__(self, folder, on_log: Optional[Callable[[str], None]] = None):
        self.store = MirrorStore(folder)
        self.folder = str(Path(folder).resolve())
        base = 20000 + int(hashlib.md5(self.store.main.encode()).hexdigest(), 16) % 20000
        self.httpd = None
        self.port = 0
        for p in list(range(base, base + 25)) + [0]:
            try:
                allowed: set = set()
                self.httpd = _Server(("127.0.0.1", p), _make_handler(self.store, allowed, on_log))
                self.port = self.httpd.server_address[1]
                allowed.update({f"127.0.0.1:{self.port}", f"localhost:{self.port}"})
                break
            except OSError:
                continue
        if self.httpd is None:
            raise OSError("No local port available")
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.port}/"

    def start(self) -> "ReplayServer":
        self.thread.start()
        return self

    def stop(self) -> None:
        try:
            self.httpd.shutdown()
            self.httpd.server_close()
        except Exception:
            pass


def launcher_main(folder) -> None:
    """Entry point of the 'Open_site.*' launchers (double-click)."""
    srv = ReplayServer(folder, on_log=lambda m: print(m, file=sys.stderr)).start()
    webbrowser.open(srv.url)
    root = None
    if tk is not None:
        try:
            root = tk.Tk()
        except Exception:
            root = None
    if root is None:
        print(f"Mirror of {srv.store.main} active at {srv.url}  (Ctrl+C to exit)")
        try:
            while True:
                time.sleep(1)
        except KeyboardInterrupt:
            srv.stop()
        return
    # Apply icon and modern styling to the small launcher window
    icon = load_icon()
    if icon:
        try:
            root.iconphoto(True, icon)
        except Exception:
            pass
    root.title(f"Mirror - {srv.store.main}")
    root.resizable(False, False)
    try:
        style = ttk.Style()
        if "clam" in style.theme_names():
            style.theme_use("clam")
    except Exception:
        pass
    frm = ttk.Frame(root, padding=16)
    frm.pack(fill="both", expand=True)
    ttk.Label(frm, text=f"Offline mirror of  {srv.store.main}",
              font=("TkDefaultFont", 12, "bold")).pack(anchor="w")
    ttk.Label(frm, text=f"Local server active:  {srv.url}",
              foreground="#555").pack(anchor="w", pady=(6, 14))
    row = ttk.Frame(frm)
    row.pack(fill="x")
    ttk.Button(row, text="Open in browser", command=lambda: webbrowser.open(srv.url)).pack(side="left")

    def copy():
        root.clipboard_clear()
        root.clipboard_append(srv.url)
    ttk.Button(row, text="Copy URL", command=copy).pack(side="left", padx=8)

    def close():
        srv.stop()
        root.destroy()
    ttk.Button(row, text="Stop server", command=close).pack(side="right")
    ttk.Label(frm, text="Closing this window stops the server.",
              foreground="#888", font=("TkDefaultFont", 9)).pack(anchor="w", pady=(14, 0))
    root.protocol("WM_DELETE_WINDOW", close)
    root.mainloop()


# ============================================================================
# GUI
# ============================================================================


class App:
    def __init__(self):
        self.root = tk.Tk()
        self.root.title(f"{APP_NAME} — offline website mirror")
        self.root.geometry("1160x820")
        self.root.minsize(960, 680)
        self.q: queue.Queue = queue.Queue()
        self.crawler: Optional[Crawler] = None
        self.servers: dict = {}
        self.url_iid: dict = {}
        self.paused = False
        self._icon = load_icon()
        if self._icon:
            try:
                self.root.iconphoto(True, self._icon)
            except Exception:
                pass
        self._vars()
        self._setup_style()
        self._ui()
        self._refresh_library()
        self.root.after(100, self._poll)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _setup_style(self):
        """Apply a cleaner, more modern ttk look."""
        style = ttk.Style()
        # Prefer clam for consistent cross-platform appearance
        preferred = ("clam", "vista", "xpnative", "aqua", "default")
        for name in preferred:
            if name in style.theme_names():
                try:
                    style.theme_use(name)
                    break
                except Exception:
                    continue

        # Color palette
        bg = "#f5f7fa"
        accent = "#1a73e8"
        accent_hover = "#1557b0"
        success = "#1a7f37"
        danger = "#cf222e"
        muted = "#5f6368"
        card = "#ffffff"

        try:
            self.root.configure(bg=bg)
        except Exception:
            pass

        # General
        style.configure(".", background=bg, foreground="#202124")
        style.configure("TFrame", background=bg)
        style.configure("TLabelframe", background=bg, relief="solid", borderwidth=1)
        style.configure("TLabelframe.Label", background=bg, foreground="#202124",
                        font=("TkDefaultFont", 10, "bold"))
        style.configure("TLabel", background=bg, foreground="#202124")
        style.configure("TButton", padding=(10, 5), font=("TkDefaultFont", 9))
        style.map("TButton",
                  background=[("active", "#e8f0fe"), ("pressed", "#d2e3fc")])
        style.configure("Accent.TButton", background=accent, foreground="white",
                        padding=(12, 6), font=("TkDefaultFont", 9, "bold"))
        style.map("Accent.TButton",
                  background=[("active", accent_hover), ("pressed", "#0d47a1"),
                              ("disabled", "#a0c4f5")])
        style.configure("TCheckbutton", background=bg, foreground="#202124")
        style.configure("TEntry", fieldbackground=card, padding=4)
        style.configure("TSpinbox", fieldbackground=card, padding=2)
        style.configure("TNotebook", background=bg, borderwidth=0)
        style.configure("TNotebook.Tab", padding=(14, 6), font=("TkDefaultFont", 9))
        style.map("TNotebook.Tab",
                  background=[("selected", card)],
                  foreground=[("selected", accent)])
        style.configure("Treeview", background=card, fieldbackground=card,
                        foreground="#202124", rowheight=24, borderwidth=0)
        style.configure("Treeview.Heading", background="#e8eaed", foreground="#202124",
                        font=("TkDefaultFont", 9, "bold"), relief="flat")
        style.map("Treeview",
                  background=[("selected", "#d2e3fc")],
                  foreground=[("selected", "#202124")])
        style.configure("Horizontal.TProgressbar", troughcolor="#e8eaed",
                        background=accent, thickness=8)
        style.configure("Header.TLabel", font=("TkDefaultFont", 14, "bold"),
                        foreground="#202124", background=bg)
        style.configure("Subheader.TLabel", font=("TkDefaultFont", 9),
                        foreground=muted, background=bg)
        style.configure("Status.TLabel", font=("TkDefaultFont", 9),
                        foreground=muted, background=bg)

    # ---- variables ----------------------------------------------------------------
    def _vars(self):
        self.v_url = tk.StringVar(value="https://")
        self.v_out = tk.StringVar(value=str(Path.home() / "SiteMirror"))
        self.v_workers = tk.IntVar(value=3)
        self.v_maxpages = tk.IntVar(value=500)
        self.v_depth = tk.IntVar(value=6)
        self.v_delay = tk.DoubleVar(value=0.5)
        self.v_timeout = tk.IntVar(value=45)
        self.v_maxmb = tk.IntVar(value=150)
        self.v_sitemap = tk.BooleanVar(value=True)
        self.v_follow = tk.BooleanVar(value=True)
        self.v_subdom = tk.BooleanVar(value=False)
        self.v_robots = tk.BooleanVar(value=True)
        self.v_trackers = tk.BooleanVar(value=True)
        self.v_scroll = tk.BooleanVar(value=True)
        self.v_headed = tk.BooleanVar(value=False)
        self.v_login = tk.BooleanVar(value=False)
        self.v_include = tk.StringVar()
        self.v_exclude = tk.StringVar(value=Config.exclude_re)

    # ---- UI -----------------------------------------------------------------------
    def _ui(self):
        # Header bar
        header = ttk.Frame(self.root, padding=(12, 10, 12, 4))
        header.pack(fill="x")
        ttk.Label(header, text="Site Mirror", style="Header.TLabel").pack(side="left")
        ttk.Label(header, text="  Faithful offline mirrors of websites",
                  style="Subheader.TLabel").pack(side="left", padx=(4, 0))

        nb = ttk.Notebook(self.root)
        nb.pack(fill="both", expand=True, padx=10, pady=(2, 10))
        self.tab_dl = ttk.Frame(nb, padding=10)
        self.tab_lib = ttk.Frame(nb, padding=10)
        nb.add(self.tab_dl, text="  Download  ")
        nb.add(self.tab_lib, text="  Library (double-click to open)  ")
        self._ui_download(self.tab_dl)
        self._ui_library(self.tab_lib)

    def _ui_download(self, f):
        f.columnconfigure(0, weight=1)
        src = ttk.LabelFrame(f, text="Source", padding=10)
        src.grid(row=0, column=0, sticky="ew")
        src.columnconfigure(1, weight=1)
        ttk.Label(src, text="Start URL").grid(row=0, column=0, sticky="w")
        ttk.Entry(src, textvariable=self.v_url).grid(row=0, column=1, sticky="ew", padx=8)
        ttk.Button(src, text="Read sitemap", command=self._read_sitemap).grid(row=0, column=2)
        ttk.Label(src, text="Output folder").grid(row=1, column=0, sticky="w", pady=(8, 0))
        ttk.Entry(src, textvariable=self.v_out).grid(row=1, column=1, sticky="ew", padx=8, pady=(8, 0))
        ttk.Button(src, text="Browse…", command=self._browse_out).grid(row=1, column=2, pady=(8, 0))

        opt = ttk.LabelFrame(f, text="Options", padding=10)
        opt.grid(row=1, column=0, sticky="ew", pady=8)
        spins = [("Workers", self.v_workers, 1, 8, 1), ("Max pages (0=unlim.)", self.v_maxpages, 0, 100000, 50),
                 ("Depth", self.v_depth, 0, 50, 1), ("Delay (s)", self.v_delay, 0, 30, 0.1),
                 ("Page timeout (s)", self.v_timeout, 10, 300, 5), ("Max file (MB)", self.v_maxmb, 1, 2000, 10)]
        for i, (lab, var, lo, hi, inc) in enumerate(spins):
            r, c = divmod(i, 3)
            ttk.Label(opt, text=lab).grid(row=r, column=c * 2, sticky="e", padx=(10, 4), pady=3)
            ttk.Spinbox(opt, from_=lo, to=hi, increment=inc, textvariable=var, width=8).grid(
                row=r, column=c * 2 + 1, sticky="w")
        checks = [("Use sitemap", self.v_sitemap), ("Follow links", self.v_follow),
                  ("Include subdomains", self.v_subdom), ("Respect robots.txt", self.v_robots),
                  ("Block trackers/analytics", self.v_trackers), ("Auto-scroll (lazy/parallax)", self.v_scroll),
                  ("Show browser", self.v_headed), ("Manual login before crawl", self.v_login)]
        cf = ttk.Frame(opt)
        cf.grid(row=2, column=0, columnspan=12, sticky="w", pady=(10, 0))
        for i, (lab, var) in enumerate(checks):
            ttk.Checkbutton(cf, text=lab, variable=var).grid(row=i // 4, column=i % 4, sticky="w", padx=10, pady=2)
        rf = ttk.Frame(opt)
        rf.grid(row=3, column=0, columnspan=12, sticky="ew", pady=(10, 0))
        rf.columnconfigure(1, weight=1)
        rf.columnconfigure(3, weight=1)
        ttk.Label(rf, text="Include (regex)").grid(row=0, column=0, sticky="w", padx=(10, 4))
        ttk.Entry(rf, textvariable=self.v_include).grid(row=0, column=1, sticky="ew")
        ttk.Label(rf, text="Exclude (regex)").grid(row=0, column=2, sticky="w", padx=(14, 4))
        ttk.Entry(rf, textvariable=self.v_exclude).grid(row=0, column=3, sticky="ew")

        bar = ttk.Frame(f)
        bar.grid(row=2, column=0, sticky="ew", pady=(4, 0))
        self.b_start = ttk.Button(bar, text="Start download", style="Accent.TButton", command=self._start)
        self.b_pause = ttk.Button(bar, text="Pause", command=self._pause, state="disabled")
        self.b_stop = ttk.Button(bar, text="Stop", command=self._stop, state="disabled")
        self.b_start.pack(side="left")
        self.b_pause.pack(side="left", padx=8)
        self.b_stop.pack(side="left")
        ttk.Button(bar, text="Install dependencies", command=self._install_deps).pack(side="right")

        self.pb = ttk.Progressbar(f, mode="determinate", style="Horizontal.TProgressbar")
        self.pb.grid(row=3, column=0, sticky="ew", pady=(10, 2))
        self.lbl = ttk.Label(f, text="Ready.", style="Status.TLabel")
        self.lbl.grid(row=4, column=0, sticky="w")

        pw = ttk.PanedWindow(f, orient="vertical")
        pw.grid(row=5, column=0, sticky="nsew", pady=(8, 0))
        f.rowconfigure(5, weight=1)
        uf = ttk.LabelFrame(pw, text="URL list (sitemap + discovered links)", padding=6)
        pw.add(uf, weight=3)
        uf.columnconfigure(0, weight=1)
        uf.rowconfigure(0, weight=1)
        self.tree = ttk.Treeview(uf, columns=("url", "status"), show="headings", selectmode="extended")
        self.tree.heading("url", text="URL")
        self.tree.heading("status", text="Status")
        self.tree.column("url", width=780)
        self.tree.column("status", width=200, anchor="w")
        self.tree.tag_configure("ok", foreground="#1a7f37")
        self.tree.tag_configure("err", foreground="#cf222e")
        sb = ttk.Scrollbar(uf, command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.grid(row=0, column=0, sticky="nsew")
        sb.grid(row=0, column=1, sticky="ns")
        self.tree.bind("<Delete>", lambda e: self._rm_selected())
        ub = ttk.Frame(uf)
        ub.grid(row=1, column=0, columnspan=2, sticky="w", pady=(6, 0))
        for text, cmd in (("Import list…", self._import_urls), ("Export list…", self._export_urls),
                          ("Remove selection", self._rm_selected), ("Clear", self._clear_urls)):
            ttk.Button(ub, text=text, command=cmd).pack(side="left", padx=(0, 6))
        lf = ttk.LabelFrame(pw, text="Log", padding=6)
        pw.add(lf, weight=2)
        self.log_w = scrolledtext.ScrolledText(lf, height=8, state="disabled",
                                               font=("TkFixedFont", 9),
                                               bg="#ffffff", fg="#202124",
                                               insertbackground="#202124",
                                               relief="flat", borderwidth=0)
        self.log_w.pack(fill="both", expand=True)

    def _ui_library(self, f):
        f.columnconfigure(0, weight=1)
        f.rowconfigure(1, weight=1)
        top = ttk.Frame(f)
        top.grid(row=0, column=0, sticky="ew")
        ttk.Label(top, text="Folder:").pack(side="left")
        ttk.Entry(top, textvariable=self.v_out).pack(side="left", fill="x", expand=True, padx=8)
        ttk.Button(top, text="Refresh", command=self._refresh_library).pack(side="left")
        cols = ("site", "date", "pages", "files", "size", "status")
        self.lib = ttk.Treeview(f, columns=cols, show="headings", selectmode="browse")
        for c, t, w in (("site", "Site", 280), ("date", "Created", 160), ("pages", "Pages", 70),
                        ("files", "Files", 80), ("size", "Size", 100), ("status", "Server", 220)):
            self.lib.heading(c, text=t)
            self.lib.column(c, width=w, anchor="w")
        self.lib.grid(row=1, column=0, sticky="nsew", pady=8)
        self.lib.bind("<Double-1>", lambda e: self._open_selected())
        self.lib.bind("<Return>", lambda e: self._open_selected())
        bf = ttk.Frame(f)
        bf.grid(row=2, column=0, sticky="w")
        for text, cmd in (("Open in browser", self._open_selected), ("Stop server", self._stop_selected),
                          ("Open folder", self._folder_selected), ("Delete…", self._delete_selected)):
            ttk.Button(bf, text=text, command=cmd).pack(side="left", padx=(0, 8))
        ttk.Label(f, foreground="#5f6368", wraplength=920, text=(
            "Every mirror also contains Open_site.pyw / .bat / .command: double-click directly from "
            "File Explorer / Finder, without opening this app (only Python is required, not Playwright). "
            "The server listens only on 127.0.0.1.")).grid(row=3, column=0, sticky="w", pady=(12, 0))

    # ---- GUI helpers --------------------------------------------------------------
    def _log(self, msg: str):
        w = self.log_w
        w.configure(state="normal")
        w.insert("end", f"[{time.strftime('%H:%M:%S')}] {msg}\n")
        if int(w.index("end-1c").split(".")[0]) > 5000:
            w.delete("1.0", "1000.0")
        w.see("end")
        w.configure(state="disabled")

    def _browse_out(self):
        d = filedialog.askdirectory(initialdir=self.v_out.get() or str(Path.home()))
        if d:
            self.v_out.set(d)
            self._refresh_library()

    def _norm_start(self) -> Optional[str]:
        u = self.v_url.get().strip()
        if u and "://" not in u:
            u = "https://" + u
        n = norm_url(u)
        if not n:
            messagebox.showerror(APP_NAME, "Invalid start URL.")
            return None
        self.v_url.set(n)
        return n

    def _urls_in_tree(self) -> list:
        return [self.tree.set(i, "url") for i in self.tree.get_children()]

    def _set_status(self, url: str, text: str):
        iid = self.url_iid.get(url)
        if iid is None:
            if len(self.url_iid) > 60000:
                return
            iid = self.tree.insert("", "end", values=(url, text))
            self.url_iid[url] = iid
        tag = "ok" if text in ("ok", "file ok") else ("err" if text not in ("queued", "in progress") else "")
        self.tree.item(iid, values=(url, text), tags=(tag,) if tag else ())

    def _add_urls(self, urls, status="queued"):
        for u in urls:
            if u not in self.url_iid:
                self._set_status(u, status)

    def _import_urls(self):
        p = filedialog.askopenfilename(filetypes=[("Text", "*.txt *.lst *.csv"), ("All", "*.*")])
        if p:
            urls = [norm_url(x) for x in Path(p).read_text("utf-8", "replace").splitlines()]
            self._add_urls([u for u in urls if u])

    def _export_urls(self):
        p = filedialog.asksaveasfilename(defaultextension=".txt", filetypes=[("Text", "*.txt")])
        if p:
            Path(p).write_text("\n".join(self._urls_in_tree()), encoding="utf-8")

    def _rm_selected(self):
        for iid in self.tree.selection():
            self.url_iid.pop(self.tree.set(iid, "url"), None)
            self.tree.delete(iid)

    def _clear_urls(self):
        self.tree.delete(*self.tree.get_children())
        self.url_iid.clear()

    # ---- sitemap / deps -----------------------------------------------------------
    def _read_sitemap(self):
        url = self._norm_start()
        if not url:
            return
        self._log("Reading sitemap...")

        def work():
            try:
                urls = asyncio.run(read_sitemaps(url, urllib_fetcher(), lambda m: self.q.put(("log", m))))
                self.q.put(("sitemap", urls))
            except Exception as e:  # noqa: BLE001
                self.q.put(("log", f"Error reading sitemap: {e}"))
        threading.Thread(target=work, daemon=True).start()

    def _install_deps(self):
        self._log("Installing dependencies (this may take a few minutes)...")

        def work():
            flags = 0x08000000 if os.name == "nt" else 0
            for cmd in ([sys.executable, "-m", "pip", "install", "--upgrade", "playwright"],
                        [sys.executable, "-m", "playwright", "install", "chromium"]):
                self.q.put(("log", "$ " + " ".join(cmd)))
                try:
                    pr = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                          text=True, bufsize=1, creationflags=flags)
                    for line in pr.stdout:  # type: ignore[union-attr]
                        if line.strip():
                            self.q.put(("log", line.rstrip()[:200]))
                    pr.wait()
                    if pr.returncode:
                        self.q.put(("log", f"Command failed (exit {pr.returncode}). On Linux you may need: "
                                           "sudo python -m playwright install-deps chromium"))
                        return
                except Exception as e:  # noqa: BLE001
                    self.q.put(("log", f"Error: {e}"))
                    return
            self.q.put(("log", "Dependencies ready."))
        threading.Thread(target=work, daemon=True).start()

    # ---- crawl --------------------------------------------------------------------
    def _config(self) -> Optional[Config]:
        url = self._norm_start()
        if not url:
            return None
        for name, pat in (("Include", self.v_include.get()), ("Exclude", self.v_exclude.get())):
            try:
                re.compile(pat)
            except re.error as e:
                messagebox.showerror(APP_NAME, f"Invalid '{name}' regex: {e}")
                return None

        def num(var, default, cast=int):
            try:
                return cast(var.get())
            except (tk.TclError, ValueError):
                return default
        return Config(
            start_url=url, out_dir=self.v_out.get().strip() or str(Path.home() / "SiteMirror"),
            workers=num(self.v_workers, 3), max_pages=num(self.v_maxpages, 500), max_depth=num(self.v_depth, 6),
            delay=num(self.v_delay, 0.5, float), page_timeout=num(self.v_timeout, 45), max_file_mb=num(self.v_maxmb, 150),
            use_sitemap=self.v_sitemap.get(), follow_links=self.v_follow.get(), include_subdomains=self.v_subdom.get(),
            respect_robots=self.v_robots.get(), block_trackers=self.v_trackers.get(), autoscroll=self.v_scroll.get(),
            headless=not self.v_headed.get(), manual_login=self.v_login.get(),
            include_re=self.v_include.get(), exclude_re=self.v_exclude.get(), seed_urls=self._urls_in_tree())

    def _start(self):
        if importlib.util.find_spec("playwright") is None:
            if messagebox.askyesno(APP_NAME, "Playwright is not installed. Install it now (+ Chromium)?"):
                self._install_deps()
            return
        cfg = self._config()
        if not cfg:
            return
        for iid in self.tree.get_children():
            self.tree.item(iid, values=(self.tree.set(iid, "url"), "queued"), tags=())
        self.pb.configure(value=0, maximum=1)
        self.crawler = Crawler(cfg, lambda *a: self.q.put(a))
        self.paused = False
        self.b_start.configure(state="disabled")
        self.b_pause.configure(state="normal", text="Pause")
        self.b_stop.configure(state="normal")
        self._log(f"Starting crawl of {cfg.start_url}")
        self.crawler.start()

    def _pause(self):
        if not self.crawler:
            return
        self.paused = not self.paused
        self.crawler.pause(self.paused)
        self.b_pause.configure(text="Resume" if self.paused else "Pause")
        self._log("Paused." if self.paused else "Resumed.")

    def _stop(self):
        if self.crawler:
            self._log("Stop requested (partial mirror will still be saved)...")
            self.crawler.stop()
            self.b_stop.configure(state="disabled")

    # ---- event pump ---------------------------------------------------------------
    def _poll(self):
        try:
            for _ in range(400):
                self._handle(*self.q.get_nowait())
        except queue.Empty:
            pass
        self.root.after(100, self._poll)

    def _handle(self, kind: str, *a):
        if kind == "log":
            self._log(a[0])
        elif kind == "status":
            self._set_status(a[0], a[1])
        elif kind == "sitemap":
            self._add_urls(a[0])
            self._log(f"Sitemap: {len(a[0])} URLs added to the list.")
        elif kind == "progress":
            done, total, assets, nbytes = a
            self.pb.configure(maximum=max(total, 1), value=done)
            self.lbl.configure(text=f"Pages {done}/{total}  |  Resources {assets}  |  {fmt_bytes(nbytes)}")
        elif kind == "need_login":
            messagebox.showinfo(APP_NAME, "The browser has opened: perform the login in the Chromium window, "
                                          "then press OK to start the crawl.")
            if self.crawler:
                self.crawler.login_evt.set()
        elif kind == "done":
            s = a[0]
            self.b_start.configure(state="normal")
            self.b_pause.configure(state="disabled", text="Pause")
            self.b_stop.configure(state="disabled")
            self._refresh_library()
            if s.get("ok"):
                self.lbl.configure(text=f"Completed: {s['files']} resources, {fmt_bytes(s['bytes'])}, "
                                        f"{s['failed']} errors")
                if messagebox.askyesno(APP_NAME, f"Mirror saved to:\n{s['dir']}\n\nOpen it now in the browser?"):
                    self._open_folder_mirror(Path(s["dir"]))

    # ---- library -----------------------------------------------------------------
    def _mirrors(self) -> list:
        root = Path(self.v_out.get()).expanduser()
        out = []
        if root.is_dir():
            for d in sorted(root.iterdir(), reverse=True):
                mp = d / "meta.json"
                if mp.is_file() and (d / "manifest.json").is_file():
                    try:
                        out.append((d, json.loads(mp.read_text("utf-8"))))
                    except (OSError, ValueError):
                        pass
        return out

    def _refresh_library(self):
        self.lib.delete(*self.lib.get_children())
        for d, m in self._mirrors():
            srv = self.servers.get(str(d))
            self.lib.insert("", "end", iid=str(d), values=(
                m.get("main_host", d.name), m.get("created", "").replace("T", " "), m.get("pages", ""),
                m.get("files", ""), fmt_bytes(m.get("bytes", 0)), srv.url if srv else ""))

    def _sel_dir(self) -> Optional[Path]:
        sel = self.lib.selection()
        return Path(sel[0]) if sel else None

    def _open_folder_mirror(self, d: Path):
        key = str(d.resolve())
        srv = self.servers.get(key) or self.servers.get(str(d))
        try:
            if not srv:
                srv = ReplayServer(d, on_log=lambda m: self.q.put(("log", m))).start()
                self.servers[str(d)] = srv
                self._log(f"Server started: {srv.url}  ({d.name})")
            webbrowser.open(srv.url)
            self._refresh_library()
        except Exception as e:  # noqa: BLE001
            messagebox.showerror(APP_NAME, f"Unable to open the mirror:\n{e}")

    def _open_selected(self):
        d = self._sel_dir()
        if d:
            self._open_folder_mirror(d)

    def _stop_selected(self):
        d = self._sel_dir()
        srv = self.servers.pop(str(d), None) if d else None
        if srv:
            srv.stop()
            self._log("Server stopped.")
            self._refresh_library()

    def _folder_selected(self):
        d = self._sel_dir()
        if d:
            open_path(str(d))

    def _delete_selected(self):
        d = self._sel_dir()
        if d and messagebox.askyesno(APP_NAME, f"Permanently delete the mirror?\n{d}"):
            srv = self.servers.pop(str(d), None)
            if srv:
                srv.stop()
            shutil.rmtree(d, ignore_errors=True)
            self._refresh_library()

    def _on_close(self):
        if self.crawler and self.b_stop.instate(["!disabled"]):
            if not messagebox.askyesno(APP_NAME, "A download is in progress. Interrupt and exit?"):
                return
            self.crawler.stop()
        for s in self.servers.values():
            s.stop()
        self.root.destroy()

    def run(self):
        self.root.mainloop()


# ============================================================================
# CLI
# ============================================================================


def run_cli(a) -> int:
    cfg = Config(
        start_url=norm_url(a.url if "://" in a.url else "https://" + a.url) or a.url, out_dir=a.out,
        workers=a.workers, max_pages=a.max_pages, max_depth=a.depth, delay=a.delay,
        use_sitemap=not a.no_sitemap, respect_robots=not a.no_robots, headless=not a.headed,
        include_subdomains=a.subdomains, block_trackers=not a.keep_trackers, autoscroll=not a.no_scroll)
    done = threading.Event()
    result: dict = {}

    def emit(kind, *args):
        if kind == "log":
            print(args[0], flush=True)
        elif kind == "progress":
            print(f"\r  pages {args[0]}/{args[1]}  resources {args[2]}  {fmt_bytes(args[3])}      ", end="", flush=True)
        elif kind == "done":
            result.update(args[0])
            done.set()
    Crawler(cfg, emit).start()
    done.wait()
    print()
    if result.get("ok"):
        print(f"Mirror: {result['dir']}\nOpen with:  python {ENGINE_FILE} --serve \"{result['dir']}\"")
        return 0
    return 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=APP_NAME)
    ap.add_argument("url", nargs="?", help="URL to download (headless CLI). Without arguments: GUI.")
    ap.add_argument("--serve", metavar="FOLDER", help="serve an existing mirror and open the browser")
    ap.add_argument("--out", default=str(Path.home() / "SiteMirror"))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--max-pages", type=int, default=500)
    ap.add_argument("--depth", type=int, default=6)
    ap.add_argument("--delay", type=float, default=0.5)
    ap.add_argument("--no-sitemap", action="store_true")
    ap.add_argument("--no-robots", action="store_true", help="ignore robots.txt (at your own risk)")
    ap.add_argument("--no-scroll", action="store_true")
    ap.add_argument("--subdomains", action="store_true")
    ap.add_argument("--keep-trackers", action="store_true")
    ap.add_argument("--headed", action="store_true")
    a = ap.parse_args(argv)
    if a.serve:
        launcher_main(a.serve)
        return 0
    if a.url:
        return run_cli(a)
    if tk is None:
        print("tkinter not available: use the CLI (python site_mirror.py URL).")
        return 1
    App().run()
    return 0


if __name__ == "__main__":
    sys.exit(main())
