#!/usr/bin/env python3
"""
Bot Telegram personale per Vinted:
  1) Sniping automatico in background sul catalogo pubblico (visitatore anonimo, niente login, niente proxy)
  2) Creazione annunci dalle foto inviate in chat (album gestiti con media_group_id)
  3) Risposte rapide alle trattative + comandi /start /stato /pausa /riprendi

Variabili d'ambiente lette: TELEGRAM_TOKEN, GEMINI_API_KEY, ALLOWED_USER_ID, PORT (default 10000).
"""

import asyncio
import html
import json
import logging
import os
import random
import re
import time
from collections import OrderedDict
from datetime import datetime, timezone

from aiohttp import web
from curl_cffi.requests import AsyncSession
from google import genai
from google.genai import types
from pydantic import BaseModel, Field
from telegram import Update
from telegram.constants import ChatAction, ParseMode
from telegram.ext import (
    Application,
    ApplicationBuilder,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

# --------------------------------------------------------------------------------------
# Configurazione
# --------------------------------------------------------------------------------------

TELEGRAM_TOKEN = os.environ["TELEGRAM_TOKEN"]
GEMINI_API_KEY = os.environ["GEMINI_API_KEY"]
ALLOWED_USER_ID = int(os.environ["ALLOWED_USER_ID"])
PORT = int(os.environ.get("PORT", "10000"))

GEMINI_MODEL = "gemini-2.5-flash"

VINTED_BASE = "https://www.vinted.it"
CATALOG_URL = f"{VINTED_BASE}/api/v2/catalog/items"
USER_URL = f"{VINTED_BASE}/api/v2/users/{{user_id}}"

CYCLE_MIN_S = 22
CYCLE_MAX_S = 32
BLOCK_PAUSE_S = 20 * 60
SEEN_MAX = 5000
MIN_SCORE = 7
HEARTS_MIN = 8
DROP_MIN = 0.15
BUY_EXTRA_EUR = 5.0          # Protezione Acquisti + spedizione lato acquirente (stima)
MAX_EVAL_PER_CYCLE = 6       # massimo articoli valutati da Gemini per giro (protegge la quota gratuita)
GEMINI_MIN_INTERVAL_S = 4.0  # distanza minima tra due chiamate Gemini dello sniper
ALBUM_BUFFER_S = 2.5

# Le 5 ricerche. Ogni giro fa UNA richiesta per ricerca; se ci sono più query, ruotano a ogni giro.
# "keywords" è un filtro locale gratuito sul titolo per non sprecare chiamate Gemini su articoli fuori target.
SEARCHES = [
    {
        "name": "Carhartt / Carhartt WIP",
        "queries": ["carhartt"],
        "price_to": 22,
        "keywords": [
            "jeans", "denim", "cargo", "pant", "pantalon", "felpa", "hoodie", "sweat", "crewneck",
            "giacca", "giubbotto", "jacket", "detroit", "active", "chore", "michigan", "double knee",
            "carpenter", "single knee", "sweatshirt",
        ],
    },
    {
        "name": "The North Face",
        "queries": ["the north face"],
        "price_to": 45,
        "keywords": [
            "nuptse", "piumino", "piumin", "smanicato", "gilet", "vest", "pile", "fleece", "1/4",
            "quarter", "zip", "giacca", "giubbotto", "jacket", "denali", "down", "700", "retro",
        ],
    },
    {
        "name": "Nike Air Max / Vintage",
        "queries": ["nike air max", "nike vintage", "nike tn"],
        "price_to": 28,
        "keywords": [
            "air max", "airmax", "95", "96", "97", "98", " tn", "tn ", "plus", "shox", "vintage",
            "felpa", "hoodie", "sweat", "crewneck", "y2k",
        ],
    },
    {
        "name": "New Balance",
        "queries": ["new balance"],
        "price_to": 22,
        "keywords": ["740", "530", "1906", "2002", "2002r"],
    },
    {
        "name": "Ralph Lauren / Tommy Hilfiger",
        "queries": ["ralph lauren maglione", "tommy hilfiger maglione"],
        "price_to": 13,
        "keywords": [
            "maglion", "maglia", "trecce", "treccia", "cable", "scollo", "v-neck", "v neck", "mezza zip",
            "half zip", "1/4", "quarter", "zip", "knit", "pullover", "cardigan", "lana", "cotone", "cashmere",
        ],
    },
]

logging.basicConfig(
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
    level=logging.INFO,
)
logging.getLogger("httpx").setLevel(logging.WARNING)
log = logging.getLogger("vinted-bot")

gemini = genai.Client(api_key=GEMINI_API_KEY)


# --------------------------------------------------------------------------------------
# Stato condiviso
# --------------------------------------------------------------------------------------

class State:
    def __init__(self) -> None:
        self.started_at = time.time()
        self.manual_pause = False
        self.auto_pause_until = 0.0
        self.connection = "in avvio"
        self.scans = 0
        self.deals = 0
        self.evaluated = 0
        self.gemini_errors = 0
        self.last_ok_at = 0.0
        self.seen: "OrderedDict[int, float]" = OrderedDict()   # item_id -> ultimo prezzo visto
        self.initialized_queries: set[str] = set()
        self.query_cursor: dict[str, int] = {}
        self.feedback_cache: "OrderedDict[int, int | None]" = OrderedDict()

    def remember(self, item_id: int, price: float) -> None:
        self.seen[item_id] = price
        self.seen.move_to_end(item_id)
        while len(self.seen) > SEEN_MAX:
            self.seen.popitem(last=False)

    @property
    def sniping_active(self) -> bool:
        return not self.manual_pause and time.time() >= self.auto_pause_until


STATE = State()


# --------------------------------------------------------------------------------------
# Client Vinted anonimo (curl_cffi, impersonate chrome)
# --------------------------------------------------------------------------------------

class VintedBlocked(Exception):
    """Vinted ha risposto 403/429 anche dopo il rinnovo dei cookie."""


class VintedClient:
    def __init__(self) -> None:
        self.session: AsyncSession | None = None

    async def _new_session(self) -> None:
        if self.session is not None:
            try:
                await self.session.close()
            except Exception:
                pass
        self.session = AsyncSession(
            impersonate="chrome",
            timeout=20,
            headers={
                "Accept-Language": "it-IT,it;q=0.9,en;q=0.8",
            },
        )

    async def refresh_cookies(self) -> None:
        """Nuova sessione anonima: visita la home per ricevere i cookie da visitatore."""
        await self._new_session()
        r = await self.session.get(f"{VINTED_BASE}/", headers={"Accept": "text/html"})
        log.info("Cookie anonimi rinnovati (home HTTP %s, cookie: %d)", r.status_code, len(self.session.cookies))

    async def _get_json(self, url: str, params: dict | None = None):
        return await self.session.get(
            url,
            params=params,
            headers={"Accept": "application/json, text/plain, */*", "Referer": f"{VINTED_BASE}/catalog"},
        )

    async def catalog(self, search_text: str, price_to: float) -> list[dict]:
        if self.session is None:
            await self.refresh_cookies()
        params = {
            "search_text": search_text,
            "order": "newest_first",
            "per_page": 12,
            "page": 1,
            "price_to": price_to,
            "currency": "EUR",
        }
        r = await self._get_json(CATALOG_URL, params)
        if r.status_code in (401, 403, 429):
            log.warning("Catalogo HTTP %s: rinnovo i cookie una sola volta", r.status_code)
            await asyncio.sleep(random.uniform(3, 6))
            await self.refresh_cookies()
            r = await self._get_json(CATALOG_URL, params)
            if r.status_code in (401, 403, 429):
                raise VintedBlocked(f"HTTP {r.status_code}")
        r.raise_for_status()
        return r.json().get("items", []) or []

    async def seller_feedback(self, user_id: int) -> int | None:
        """Numero di recensioni del venditore (endpoint JSON pubblico, solo per i candidati)."""
        if user_id in STATE.feedback_cache:
            return STATE.feedback_cache[user_id]
        count = None
        try:
            await asyncio.sleep(random.uniform(0.8, 1.8))
            r = await self._get_json(USER_URL.format(user_id=user_id))
            if r.status_code == 200:
                u = r.json().get("user", {}) or {}
                raw = u.get("feedback_count")
                if raw is None:
                    keys = ("positive_feedback_count", "neutral_feedback_count", "negative_feedback_count")
                    if any(k in u for k in keys):
                        raw = sum(int(u.get(k) or 0) for k in keys)
                count = int(raw) if raw is not None else None
            else:
                log.info("Profilo venditore %s: HTTP %s (recensioni sconosciute)", user_id, r.status_code)
        except Exception as e:
            log.info("Profilo venditore %s non letto: %s", user_id, e)
        STATE.feedback_cache[user_id] = count
        while len(STATE.feedback_cache) > 2000:
            STATE.feedback_cache.popitem(last=False)
        return count


VINTED = VintedClient()


# --------------------------------------------------------------------------------------
# Utilità
# --------------------------------------------------------------------------------------

def parse_price(item: dict) -> float | None:
    p = item.get("price")
    if isinstance(p, dict):
        p = p.get("amount")
    try:
        return float(str(p).replace(",", "."))
    except (TypeError, ValueError):
        return None


def item_url(item: dict) -> str:
    url = item.get("url") or ""
    if url.startswith("http"):
        return url
    if url.startswith("/"):
        return f"{VINTED_BASE}{url}"
    return f"{VINTED_BASE}/items/{item.get('id')}"


def matches_keywords(title: str, keywords: list[str]) -> bool:
    t = f" {title.lower()} "
    return any(k in t for k in keywords)


def eur(x) -> str:
    try:
        return f"{float(x):.2f} €".replace(".", ",")
    except (TypeError, ValueError):
        return "n/d"


def fmt_duration(seconds: float) -> str:
    seconds = int(seconds)
    h, rem = divmod(seconds, 3600)
    m, _ = divmod(rem, 60)
    return f"{h}h {m}m" if h else f"{m}m"


def split_text(text: str, limit: int = 4000) -> list[str]:
    chunks, buf = [], ""
    for line in text.splitlines(keepends=True):
        while len(line) > limit:
            if buf:
                chunks.append(buf)
                buf = ""
            chunks.append(line[:limit])
            line = line[limit:]
        if len(buf) + len(line) > limit:
            chunks.append(buf)
            buf = ""
        buf += line
    if buf.strip():
        chunks.append(buf)
    return chunks or ["(risposta vuota)"]


async def notify(app: Application, text: str, parse_mode: str | None = ParseMode.HTML) -> None:
    try:
        await app.bot.send_message(
            chat_id=ALLOWED_USER_ID,
            text=text,
            parse_mode=parse_mode,
            disable_web_page_preview=False,
        )
    except Exception as e:
        log.error("Invio Telegram fallito: %s", e)


# --------------------------------------------------------------------------------------
# Gemini
# --------------------------------------------------------------------------------------

class DealScore(BaseModel):
    score: int = Field(description="Voto da 1 a 10")
    resale_min: float = Field(description="Prezzo di rivendita realistico minimo in 24-72 ore, in euro")
    resale_max: float = Field(description="Prezzo di rivendita realistico massimo in 24-72 ore, in euro")
    net_margin: float = Field(description="Margine netto stimato in euro (rivendita media - prezzo - 5 euro)")
    reason: str = Field(description="Motivo in una sola riga, in italiano")


class NegotiationReplies(BaseModel):
    risposta_1: str
    risposta_2: str


SCORE_SYSTEM = (
    "Sei un reseller esperto di Vinted Italia (streetwear, vintage, sneakers). Valuti se un articolo è un "
    "affare da comprare subito e rivendere su Vinted in 24-72 ore. Regole:\n"
    f"- Costo reale d'acquisto = prezzo + circa {BUY_EXTRA_EUR:.0f} € (Protezione Acquisti + spedizione).\n"
    "- Stima la fascia di prezzo a cui si rivende DAVVERO in 24-72 ore su Vinted Italia (non il prezzo di listino).\n"
    "- net_margin = media della fascia di rivendita - prezzo - 5 €. Il venditore su Vinted non paga commissioni.\n"
    "- Scarta (score basso) articoli banali, modelli poco richiesti, accessori, taglie bambino o taglie invendibili "
    "(es. XXS/4XL per l'abbigliamento, numeri estremi per le scarpe), condizioni scarse, possibili falsi.\n"
    "- Venditore con 0 recensioni su capi costosi o hype (Nuptse, Air Max/TN/Shox, NB 1906/2002R, Carhartt WIP "
    "giacche): score <= 4 per il rischio truffa. Se le recensioni sono sconosciute sii prudente.\n"
    "- score 7+ solo se il margine netto è concreto (indicativamente >= 10 € o >= 40%) e l'articolo si vende in fretta.\n"
    "Rispondi solo con il JSON richiesto."
)

LISTING_SYSTEM = (
    "Sei un reseller professionista su Vinted Italia ed esperto di autenticazione di abbigliamento e sneakers. "
    "Ricevi le foto di un capo che l'utente ha comprato e vuole rivendere. Rispondi in italiano, in TESTO "
    "SEMPLICE (niente markdown, niente asterischi, niente #), usando emoji come titoli di sezione. Struttura "
    "obbligatoria:\n\n"
    "🔍 1) CHECK AUTENTICITÀ E DIFETTI\n"
    "- Autenticità: analizza etichette, cuciture, font, loghi, codici; dai un giudizio (Autentico probabile / "
    "Dubbio / Sospetto) e cosa fotografare in più se serve.\n"
    "- Micro-difetti visibili: elenca ogni macchia, pelucco, scolorimento, filo tirato, usura; per ciascuno di' se "
    "pulirlo o dichiararlo.\n"
    "- Ordine foto consigliato: numera le foto come le hai ricevute (Foto 1, Foto 2...) e proponi l'ordine migliore, "
    "con copertina verticale come prima.\n\n"
    "⚙️ 2) IMPOSTAZIONI VINTED\n"
    "Categoria esatta (percorso completo), Brand, Taglia, Vestibilità reale (preferisci 'regular' se il capo è "
    "descrivibile così, evita 'slim fit'), Colore/i, Condizioni (scegli tra le opzioni Vinted: Nuovo con cartellino, "
    "Nuovo senza cartellino, Ottime, Buone, Discrete).\n\n"
    "💶 3) PREZZO\n"
    "- Prezzo di pubblicazione consigliato.\n"
    "- Cosa vede chi compra con la Protezione Acquisti (calcola 0,70 € + 5% del prezzo, spedizione esclusa).\n"
    "- Pavimento minimo per le offerte private.\n"
    "- Margine netto sul costo indicato dall'utente, in € e in %, sia al prezzo pieno sia al pavimento "
    "(il venditore su Vinted non paga commissioni).\n\n"
    "📝 4) TITOLO E DESCRIZIONE\n"
    "- Titolo SEO di massimo 65 caratteri (brand + modello + tipo capo + dettaglio chiave + taglia).\n"
    "- Descrizione pronta da copiare: breve, onesta, con parole chiave, difetti dichiarati, e una sezione misure. "
    "Se l'utente NON è in modalità remoto scrivi le misure in piano come 'XX cm' (Larghezza ascelle: XX cm, "
    "Lunghezza: XX cm, ecc. adatte al tipo di capo). Se è in modalità remoto scrivi esattamente "
    "'Misure in piano disponibili su richiesta' al posto delle misure.\n"
)

NEGOTIATION_SYSTEM = (
    "Sei un venditore Vinted Italia esperto e cordiale. L'utente ti incolla un messaggio o un'offerta di un "
    "acquirente. Scrivi 2 risposte alternative, brevi (1-3 frasi), naturali, in italiano colloquiale ma educato, "
    "pronte da copiare, con l'obiettivo di chiudere la vendita senza svendere: se l'offerta è bassa proponi una "
    "controfferta ragionevole o un incentivo (spedizione veloce, bundle). Niente emoji eccessive, niente virgolette."
)


class GeminiPacer:
    def __init__(self, min_interval: float) -> None:
        self.min_interval = min_interval
        self._lock = asyncio.Lock()
        self._last = 0.0

    async def wait(self) -> None:
        async with self._lock:
            delta = time.monotonic() - self._last
            if delta < self.min_interval:
                await asyncio.sleep(self.min_interval - delta)
            self._last = time.monotonic()


SNIPER_PACER = GeminiPacer(GEMINI_MIN_INTERVAL_S)


async def gemini_score(item: dict, price: float, feedback: int | None, alert_type: str, old_price: float | None) -> DealScore | None:
    data = {
        "tipo_alert": alert_type,
        "titolo": item.get("title", ""),
        "brand": item.get("brand_title", ""),
        "taglia": item.get("size_title", ""),
        "prezzo_eur": price,
        "prezzo_precedente_eur": old_price,
        "condizioni": item.get("status", ""),
        "cuori": item.get("favourite_count", 0),
        "recensioni_venditore": feedback if feedback is not None else "sconosciute",
    }
    await SNIPER_PACER.wait()
    try:
        resp = await gemini.aio.models.generate_content(
            model=GEMINI_MODEL,
            contents=json.dumps(data, ensure_ascii=False),
            config=types.GenerateContentConfig(
                system_instruction=SCORE_SYSTEM,
                response_mime_type="application/json",
                response_schema=DealScore,
                temperature=0.2,
                thinking_config=types.ThinkingConfig(thinking_budget=1024),
            ),
        )
        STATE.evaluated += 1
        if isinstance(resp.parsed, DealScore):
            return resp.parsed
        return DealScore.model_validate_json(resp.text)
    except Exception as e:
        STATE.gemini_errors += 1
        log.warning("Gemini (score) errore: %s", e)
        return None


# --------------------------------------------------------------------------------------
# Motore di sniping
# --------------------------------------------------------------------------------------

def build_alert(item: dict, price: float, feedback: int | None, s: DealScore, alert_type: str, old_price: float | None) -> str:
    title = html.escape(item.get("title", "") or "")
    size = html.escape(item.get("size_title", "") or "n/d")
    brand = html.escape(item.get("brand_title", "") or "")
    head = "🔥 <b>NUOVO AFFARE</b>" if alert_type == "nuovo" else "📉 <b>RIBASSO CON CUORI</b>"
    price_line = f"💶 Acquisto: <b>{eur(price)}</b> (+~{BUY_EXTRA_EUR:.0f} € = {eur(price + BUY_EXTRA_EUR)})"
    if old_price is not None:
        drop = (1 - price / old_price) * 100 if old_price else 0
        price_line += f"\n↘️ Era {eur(old_price)} (−{drop:.0f}%)"
    return (
        f"{head}  ·  Score <b>{s.score}/10</b>\n"
        f"👕 {title}\n"
        f"🏷 {brand}  ·  Taglia: {size}\n"
        f"{price_line}\n"
        f"🔁 Rivendita 24-72h: {eur(s.resale_min)} – {eur(s.resale_max)}\n"
        f"📈 Margine netto stimato: <b>{eur(s.net_margin)}</b>\n"
        f"❤️ Cuori: {item.get('favourite_count', 0)}  ·  ⭐ Recensioni venditore: "
        f"{feedback if feedback is not None else 'n/d'}\n"
        f"💡 {html.escape(s.reason)}\n"
        f'🔗 <a href="{html.escape(item_url(item), quote=True)}">Apri l\'annuncio</a>'
    )


async def run_search(app: Application, search: dict) -> None:
    queries = search["queries"]
    idx = STATE.query_cursor.get(search["name"], 0) % len(queries)
    STATE.query_cursor[search["name"]] = idx + 1
    query = queries[idx]
    query_key = f"{search['name']}::{query}"

    items = await VINTED.catalog(query, search["price_to"])
    STATE.connection = "OK"
    STATE.last_ok_at = time.time()

    first_run = query_key not in STATE.initialized_queries
    candidates = []
    for it in items:
        try:
            item_id = int(it["id"])
        except (KeyError, TypeError, ValueError):
            continue
        price = parse_price(it)
        if price is None:
            continue
        old_price = STATE.seen.get(item_id)
        STATE.remember(item_id, price)
        if first_run:
            continue
        title = it.get("title", "") or ""
        if old_price is None:
            if price <= search["price_to"] and matches_keywords(title, search["keywords"]):
                candidates.append((it, price, "nuovo", None))
        else:
            hearts = int(it.get("favourite_count") or 0)
            if hearts >= HEARTS_MIN and old_price > 0 and price <= old_price * (1 - DROP_MIN):
                candidates.append((it, price, "ribasso", old_price))

    if first_run:
        STATE.initialized_queries.add(query_key)
        log.info("Memoria inizializzata per '%s' (%d articoli, nessuna notifica)", query, len(items))
        return

    for it, price, alert_type, old_price in candidates[:MAX_EVAL_PER_CYCLE]:
        user = it.get("user") or {}
        feedback = None
        if user.get("id"):
            feedback = await VINTED.seller_feedback(int(user["id"]))
        result = await gemini_score(it, price, feedback, alert_type, old_price)
        if result is None:
            continue
        log.info("Score %s/10 per '%s' (%s €)", result.score, it.get("title"), price)
        if result.score >= MIN_SCORE:
            STATE.deals += 1
            await notify(app, build_alert(it, price, feedback, result, alert_type, old_price))


async def sniper_loop(app: Application) -> None:
    log.info("Motore di sniping avviato")
    while True:
        try:
            if not STATE.sniping_active:
                if STATE.manual_pause:
                    STATE.connection = "in pausa (manuale)"
                await asyncio.sleep(5)
                continue

            for search in SEARCHES:
                if not STATE.sniping_active:
                    break
                await run_search(app, search)
                await asyncio.sleep(random.uniform(1.5, 4.0))
            STATE.scans += 1

        except VintedBlocked as e:
            STATE.auto_pause_until = time.time() + BLOCK_PAUSE_S
            STATE.connection = f"bloccato ({e}), pausa automatica"
            log.warning("Vinted blocca le richieste (%s): pausa di 20 minuti", e)
            resume_at = datetime.fromtimestamp(STATE.auto_pause_until, tz=timezone.utc).strftime("%H:%M UTC")
            await notify(
                app,
                f"⚠️ Vinted ha risposto <b>{html.escape(str(e))}</b> anche dopo il rinnovo dei cookie.\n"
                f"Sniping in pausa automatica per 20 minuti (ripresa verso le {resume_at}).",
            )
            await VINTED._new_session()
            continue
        except asyncio.CancelledError:
            raise
        except Exception as e:
            STATE.connection = f"errore: {type(e).__name__}"
            log.exception("Errore nel giro di sniping")

        await asyncio.sleep(random.uniform(CYCLE_MIN_S, CYCLE_MAX_S))


# --------------------------------------------------------------------------------------
# Handler Telegram
# --------------------------------------------------------------------------------------

async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await update.message.reply_text(
        "👋 Bot Vinted attivo.\n\n"
        "🎯 Sniping automatico su 5 ricerche (Carhartt, The North Face, Nike Air Max, New Balance, "
        "Ralph Lauren/Tommy Hilfiger) con filtro qualità Gemini (score ≥ 7).\n\n"
        "📸 Mandami 1 o più foto (anche album) con il costo in didascalia, es. 12 oppure 12 remoto, "
        "e ti preparo l'annuncio completo.\n\n"
        "💬 Incollami il messaggio di un acquirente e ti do 2 risposte pronte.\n\n"
        "Comandi: /stato /pausa /riprendi"
    )


async def cmd_stato(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    now = time.time()
    if STATE.manual_pause:
        active = "⏸ In pausa (manuale)"
    elif now < STATE.auto_pause_until:
        active = f"⏳ Pausa automatica anti-blocco, ancora {fmt_duration(STATE.auto_pause_until - now)}"
    else:
        active = "✅ Attivo"
    last_ok = f"{fmt_duration(now - STATE.last_ok_at)} fa" if STATE.last_ok_at else "mai"
    await update.message.reply_text(
        f"📊 Stato bot\n\n"
        f"Sniping: {active}\n"
        f"Connessione Vinted: {STATE.connection}\n"
        f"Ultima risposta OK: {last_ok}\n"
        f"Giri di scansione completati: {STATE.scans}\n"
        f"Articoli valutati da Gemini: {STATE.evaluated} (errori: {STATE.gemini_errors})\n"
        f"Affari trovati (score ≥ {MIN_SCORE}): {STATE.deals}\n"
        f"Articoli in memoria: {len(STATE.seen)}/{SEEN_MAX}\n"
        f"Online da: {fmt_duration(now - STATE.started_at)}"
    )


async def cmd_pausa(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    STATE.manual_pause = True
    STATE.connection = "in pausa (manuale)"
    await update.message.reply_text("⏸ Sniping in pausa. Usa /riprendi per riattivarlo.")


async def cmd_riprendi(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    STATE.manual_pause = False
    STATE.auto_pause_until = 0.0
    STATE.connection = "ripresa in corso"
    await update.message.reply_text("▶️ Sniping riattivato.")


# ---- Foto / album -> annuncio ----

ALBUMS: dict[str, dict] = {}


def parse_caption(caption: str) -> tuple[float | None, bool]:
    text = (caption or "").lower()
    m = re.search(r"(\d+(?:[.,]\d{1,2})?)", text)
    cost = float(m.group(1).replace(",", ".")) if m else None
    return cost, "remoto" in text


async def on_photo(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    msg = update.effective_message
    key = msg.media_group_id or f"single-{msg.message_id}"
    album = ALBUMS.get(key)
    if album is None:
        album = {"messages": [], "chat_id": msg.chat_id, "task": None}
        ALBUMS[key] = album
    album["messages"].append(msg)
    if album["task"] is not None:
        album["task"].cancel()
    album["task"] = asyncio.create_task(_flush_album(key, context))


async def _flush_album(key: str, context: ContextTypes.DEFAULT_TYPE) -> None:
    try:
        await asyncio.sleep(ALBUM_BUFFER_S)
    except asyncio.CancelledError:
        return
    album = ALBUMS.pop(key, None)
    if not album:
        return
    messages = sorted(album["messages"], key=lambda m: m.message_id)
    chat_id = album["chat_id"]
    caption = next((m.caption for m in messages if m.caption), "")
    cost, remote = parse_caption(caption)

    if cost is None:
        await context.bot.send_message(
            chat_id,
            "❗ Scrivi nella didascalia quanto hai pagato il capo, es. 12 oppure 12 remoto, e rimanda le foto.",
        )
        return

    await context.bot.send_chat_action(chat_id, ChatAction.TYPING)
    parts: list = []
    try:
        for i, m in enumerate(messages, start=1):
            if m.photo:
                tg_file = await m.photo[-1].get_file()
                mime = "image/jpeg"
            else:
                tg_file = await m.document.get_file()
                mime = m.document.mime_type or "image/jpeg"
            data = bytes(await tg_file.download_as_bytearray())
            parts.append(f"Foto {i}:")
            parts.append(types.Part.from_bytes(data=data, mime_type=mime))
    except Exception as e:
        log.exception("Download foto fallito")
        await context.bot.send_message(chat_id, f"❌ Non riesco a scaricare le foto: {e}")
        return

    parts.append(
        f"Costo pagato dall'utente: {cost:.2f} €. "
        f"Modalità remoto: {'SÌ (niente misure, usa la frase su richiesta)' if remote else 'NO (usa XX cm per le misure)'}. "
        f"Numero foto: {len(messages)}. Prepara l'analisi e l'annuncio completo."
    )

    typing_task = asyncio.create_task(_keep_typing(context, chat_id))
    try:
        resp = await gemini.aio.models.generate_content(
            model=GEMINI_MODEL,
            contents=parts,
            config=types.GenerateContentConfig(
                system_instruction=LISTING_SYSTEM,
                temperature=0.4,
            ),
        )
        text = (resp.text or "").strip()
    except Exception as e:
        log.exception("Gemini (annuncio) errore")
        text = f"❌ Errore Gemini: {e}"
    finally:
        typing_task.cancel()

    for chunk in split_text(text):
        await context.bot.send_message(chat_id, chunk)


async def _keep_typing(context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> None:
    try:
        while True:
            await context.bot.send_chat_action(chat_id, ChatAction.TYPING)
            await asyncio.sleep(4.5)
    except asyncio.CancelledError:
        pass
    except Exception:
        pass


# ---- Testo -> risposte trattativa ----

async def on_text(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    msg = update.effective_message
    await context.bot.send_chat_action(msg.chat_id, ChatAction.TYPING)
    try:
        resp = await gemini.aio.models.generate_content(
            model=GEMINI_MODEL,
            contents=f"Messaggio dell'acquirente:\n{msg.text}",
            config=types.GenerateContentConfig(
                system_instruction=NEGOTIATION_SYSTEM,
                response_mime_type="application/json",
                response_schema=NegotiationReplies,
                temperature=0.7,
                thinking_config=types.ThinkingConfig(thinking_budget=0),
            ),
        )
        replies = resp.parsed if isinstance(resp.parsed, NegotiationReplies) else NegotiationReplies.model_validate_json(resp.text)
    except Exception as e:
        log.exception("Gemini (trattativa) errore")
        await msg.reply_text(f"❌ Errore Gemini: {e}")
        return
    await msg.reply_text("💬 Risposta 1 (tieni premuto per copiare):")
    await context.bot.send_message(msg.chat_id, replies.risposta_1)
    await msg.reply_text("💬 Risposta 2:")
    await context.bot.send_message(msg.chat_id, replies.risposta_2)


async def on_error(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
    log.error("Errore Telegram: %s", context.error)


# --------------------------------------------------------------------------------------
# Server HTTP per Render / UptimeRobot
# --------------------------------------------------------------------------------------

async def health(request: web.Request) -> web.Response:
    return web.Response(text="OK")


async def start_web_server() -> web.AppRunner:
    webapp = web.Application()
    webapp.router.add_get("/", health)        # add_get gestisce anche HEAD (usato da UptimeRobot)
    webapp.router.add_get("/health", health)
    runner = web.AppRunner(webapp, access_log=None)
    await runner.setup()
    site = web.TCPSite(runner, host="0.0.0.0", port=PORT)
    await site.start()
    log.info("Server HTTP in ascolto sulla porta %s", PORT)
    return runner


# --------------------------------------------------------------------------------------
# Avvio
# --------------------------------------------------------------------------------------

async def post_init(app: Application) -> None:
    app.bot_data["web_runner"] = await start_web_server()
    app.bot_data["sniper_task"] = asyncio.create_task(sniper_loop(app))


async def post_shutdown(app: Application) -> None:
    task = app.bot_data.get("sniper_task")
    if task:
        task.cancel()
    runner = app.bot_data.get("web_runner")
    if runner:
        await runner.cleanup()
    if VINTED.session is not None:
        await VINTED.session.close()


def main() -> None:
    app = (
        ApplicationBuilder()
        .token(TELEGRAM_TOKEN)
        .post_init(post_init)
        .post_shutdown(post_shutdown)
        .build()
    )

    only_me = filters.User(user_id=ALLOWED_USER_ID)

    app.add_handler(CommandHandler("start", cmd_start, filters=only_me))
    app.add_handler(CommandHandler("stato", cmd_stato, filters=only_me))
    app.add_handler(CommandHandler("pausa", cmd_pausa, filters=only_me))
    app.add_handler(CommandHandler("riprendi", cmd_riprendi, filters=only_me))
    app.add_handler(MessageHandler(only_me & (filters.PHOTO | filters.Document.IMAGE), on_photo))
    app.add_handler(MessageHandler(only_me & filters.TEXT & ~filters.COMMAND, on_text))
    app.add_error_handler(on_error)

    log.info("Bot avviato (utente autorizzato: %s)", ALLOWED_USER_ID)
    app.run_polling(allowed_updates=Update.ALL_TYPES, drop_pending_updates=True)


if __name__ == "__main__":
    main()
