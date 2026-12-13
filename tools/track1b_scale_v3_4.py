#!/usr/bin/env python3
"""Track 1B Scale v3: Pre-registered exhaustive pan-European blind full-text HUDOC evaluation.

Supersedes v2 (`scale_v2_preregistration.json`, commit `57e99e2`) and v1 (`scale_preregistration.json`,
commit `b95b712`) by closing every finding from independent dual audit:
  1. Pure Limb-2 (`Art.5§3-remand`) cohort gate (0/N Limb-1 promptness contamination, independently
     verified against full THE LAW).
  2. Complete pre-Protocol 11 & law-section isolation: strips `PROCEEDINGS BEFORE THE COMMISSION`,
     Commission opinions/votes, Grand Chamber prior-Chamber Art. 41 summaries, AND case-insensitive
     domestic/international/non-Convention/legal-framework sections & trailing headings (incl.
     `RELEVANT LEGAL FRAMEWORK`, `RELEVANT NON-CONVENTION MATERIALS`, `RELEVANT INTERNATIONAL
     MATERIAL`, `DOMESTIC AND INTERNATIONAL LAW`, lowercase `ii. relevant domestic law`).
  3. Case-sensitive 3-letter ISO currency code matching (`CURRENCY_CODE_RE`, no `re.I`) so normal
     English words (`all`, `try`, `sit`, `gel`) are NEVER corrupted to `[CURRENCY]`, alongside
     case-insensitive currency words (`dollar`/`dollars`, `million marks`, `lire`, `pence`, etc.).
  4. Full Unicode token coverage (`ə`/`Ə`, `ș`/`Ș`, `ț`/`Ț`) + dual-title applicant name extraction
     (both HUDOC catalog title and parquet full-text title) + `former Yugoslav Republic` state scrubbing.
  5. Exact compound-respondent state splitting (`MNE;SRB`, `DEU;POL`, `RUS;UKR`) reporting true
     unique respondent count (active CoE members + former party Russia) and exact attempt accounting
     (`completedPasses` vs `totalApiAttempts` including retries).
  6. Zero-strip raw byte-exact 15..220 char verbatim § span verification with full untruncated
     rejected quotes and complete baseline / directional lift reporting.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import random
import re
import subprocess
import sys
import time
import unicodedata
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
HUDOC_CATALOG = ROOT / "data" / "hudoc_complete_catalog.json.gz"
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "echr"
PRECEDENT_LEAN = ROOT / "lean" / "Echr" / "Core" / "Precedent.lean"

SYSTEM_PROMPT = (
    "You are a strictly factual legal information extractor. Output ONLY a single valid JSON object "
    "with exact verbatim paragraph citations (15 to 220 characters copied character-for-character from "
    "the cited paragraph, preserving exact spacing and punctuation, with no leading or trailing spaces "
    "added). Never guess court outcomes or extrapolate unstated facts; use \"unknown\" whenever uncertain."
)

SPAN_MIN_CHARS = 15
SPAN_MAX_CHARS = 220

DIM_SPECS: dict[str, dict[str, Any]] = {
    "Art.10": {
        "art10_speech_public_interest": {
            "max": 3,
            "polarity": "higher_favors_applicant",
            "scale": "0=commercial advertisement; 1=artistic or purely private speech; 2=matter of public debate; 3=political debate or press watchdog reporting on public officials/matters of intense public interest",
        },
        "art10_sanction_severity": {
            "max": 4,
            "polarity": "higher_favors_applicant",
            "scale": "0=nominal/symbolic warning; 1=modest civil damages; 2=heavy civil damages, disciplinary sanction, administrative fine, or conditional discontinuation without criminal conviction; 3=criminal conviction with fine or suspended prison sentence; 4=custodial imprisonment, detention, or prior restraint/publication ban",
        },
        "art10_factual_basis_good_faith": {
            "max": 3,
            "polarity": "higher_favors_applicant",
            "scale": "0=malicious fabrication; 1=unverified factual allegation without factual basis; 2=value judgment with factual basis; 3=diligent responsible journalism with verified sources",
        },
        "art10_hate_violence_incitement": {
            "max": 3,
            "polarity": "higher_favors_state",
            "scale": "0=no hate speech or incitement; 1=harsh polemic or offensive criticism without incitement; 2=ambiguous provocation; 3=manifest hate speech or direct incitement to violence",
        },
        "art10_domestic_balancing_quality": {
            "max": 3,
            "polarity": "higher_favors_state",
            "scale": "0=no domestic balancing reasoning described; 1=formalistic or one-sided domestic reasoning; 2=partial engagement with freedom of expression arguments; 3=thorough domestic balancing applying proportionality criteria",
        },
    },
    "Art.5§3-remand": {
        "art5_3_remand_duration_band": {
            "max": 3,
            "polarity": "higher_favors_applicant",
            "scale": "0=under 3 months total pre-trial detention; 1=3 to 12 months total pre-trial detention; 2=1 to 3 years total pre-trial detention; 3=over 3 years total pre-trial detention (use ONLY dates/durations explicitly stated in the facts)",
        },
        "art5_3_individualised_reasons": {
            "max": 3,
            "polarity": "higher_favors_state",
            "scale": "0=stereotyped/abstract formulaic detention reasons repeated across orders; 1=generic reliance on gravity of offence only; 2=concrete initial grounds for detention; 3=continuously updated concrete individualised grounds across extensions",
        },
        "art5_3_alternatives_considered": {
            "max": 2,
            "polarity": "higher_favors_state",
            "scale": "0=alternative preventive measures (bail, supervision, house arrest) never considered; 1=pro forma rejection of alternatives without concrete analysis; 2=concrete assessment of bail or alternative preventive measures",
        },
        "art5_3_special_diligence": {
            "max": 2,
            "polarity": "higher_favors_state",
            "scale": "0=unexplained prolonged periods of procedural inactivity by authorities; 1=mixed conduct with some delays or adjournments; 2=continuous active investigation and trial diligence without unexplained gaps",
        },
    },
}

PROMPT_TEMPLATE = """You are given ONLY the anonymized factual narrative ("I. THE CIRCUMSTANCES OF THE CASE") of a court judgment (numbered paragraphs).
Extract ONLY facts explicitly stated in the provided paragraphs. If a dimension is not explicitly supported, output "unknown".

Target doctrinal cluster: {article}
Allowed dimensions and integer scales:
{dim_instructions}

Return ONLY a valid JSON object matching this exact schema:
{{
  "dimensions": {{
    "<dimension_id>": {{
      "value": <integer in allowed range OR "not_applicable" OR "unknown">,
      "paragraph": <integer paragraph number from text OR null if unknown>,
      "quote": "<exact verbatim substring copied character-for-character from that paragraph, 15 to 220 characters, OR empty string if unknown>"
    }}
  }}
}}

Strict rules:
1. Include EVERY allowed dimension key for {article}.
2. Every non-"unknown" value MUST cite a valid paragraph number present in the input AND an exact verbatim substring between 15 and 220 characters appearing character-for-character inside that exact paragraph (no leading/trailing whitespace added, exact spacing, no ellipses).
3. The cited quote MUST directly support the assigned integer value. When in doubt or when facts are omitted, output "unknown".

ANONYMIZED FACTS TEXT:
{facts_text}
"""

_ASCII_TRANS = str.maketrans({
    "Ł": "L", "ł": "l",
    "Đ": "D", "đ": "d",
    "Ø": "O", "ø": "o",
    "ı": "i", "İ": "I",
    "ß": "ss",
    "Æ": "AE", "æ": "ae",
    "Œ": "OE", "œ": "oe",
    "Þ": "Th", "þ": "th",
    "Ð": "D", "ð": "d",
    "Ə": "E", "ə": "e",
    "Ș": "S", "ș": "s",
    "Ț": "T", "ț": "t",
    "Ş": "S", "ş": "s",
    "Ţ": "T", "ţ": "t",
})


def fold_norm(s: str) -> str:
    """Fold diacritics and non-decomposing Latin characters to lowercase ASCII."""
    s = s.translate(_ASCII_TRANS)
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c)).lower()


# English + local-language CoE respondent state names, demonyms & inflections
STATE_TERMS = [
    "Albania", "Albanian", "Shqipëria", "Shqiperia", "Shqiptare",
    "Andorra", "Andorran", "Armenia", "Armenian",
    "Austria", "Austrian", "Österreich", "Osterreich", "Österreichische", "Osterreichische",
    "Azerbaijan", "Azerbaijani", "Azərbaycan", "Azərbaycanda", "Azərbaycanın", "Azərbaycana", "Azərbaycandan", "Azerbaycan", "Azerbaycanda", "Azerbaycanin", "Azerbaidjan",
    "Belgium", "Belgian", "Belgique", "België", "Belgie",
    "Bosnia and Herzegovina", "Bosnia", "Herzegovina", "Bosnian", "Bosna", "Hercegovina", "Bosanski",
    "Bulgaria", "Bulgarian", "България", "Български",
    "Croatia", "Croatian", "Hrvatska", "Hrvatske", "Hrvatski", "Hrvatskog", "Hrvatskoj",
    "Cyprus", "Cypriot", "Kypros",
    "Czech Republic", "Czechia", "Czech", "Česká", "Ceska", "České", "Ceske", "Česko", "Cesko",
    "Denmark", "Danish", "Danmark", "Dansk",
    "Estonia", "Estonian", "Eesti",
    "Finland", "Finnish", "Suomi", "Suomen",
    "France", "French", "Française", "Francaise", "Français", "Francais",
    "Georgia", "Georgian",
    "Germany", "German", "Deutschland", "Deutscher", "Deutschen", "Deutsche",
    "Greece", "Greek", "Hellas", "Hellenic", "Ελλάδα", "Ελληνική",
    "Hungary", "Hungarian", "Magyarország", "Magyarorszag", "Magyar",
    "Iceland", "Icelandic", "Ísland", "Island",
    "Ireland", "Irish",
    "Italy", "Italian", "Italia", "Italiana", "Italiano",
    "Latvia", "Latvian", "Latvija", "Latvijas", "Latviešu",
    "Liechtenstein", "Liechtensteiner", "Lithuania", "Lithuanian", "Lietuva", "Lietuvos", "Lietuvių",
    "Luxembourg", "Luxembourgish", "Luxembourger", "Malta", "Maltese",
    "Republic of Moldova", "Moldova", "Moldovan", "Moldovei", "Moldovenească",
    "Monaco", "Monegasque", "Monégasque", "Montenegro", "Montenegrin", "Crna Gora", "Crne Gore",
    "Netherlands", "Dutch", "Nederland", "Nederlandse",
    "former Yugoslav Republic of Macedonia", "former Yugoslav Republic", "Yugoslav Republic", "Yugoslavia", "Yugoslav",
    "North Macedonia", "Macedonia", "Macedonian",
    "Norway", "Norwegian", "Norge", "Norsk",
    "Poland", "Polish", "Polska", "Polski", "Polskiej", "Polsce", "Polską", "Rzeczpospolita", "Rzeczypospolitej",
    "Portugal", "Portuguese",
    "Romania", "Romanian", "România", "Romania", "României", "Romaniei", "Român", "Română",
    "Russian Federation", "Russia", "Russian", "Rossiya", "Rossii", "Rossiyskoy", "Россия", "Российской",
    "San Marino", "San Marinese", "Sammarinese", "Serbia", "Serbian", "Srbija", "Srbije", "Srpska", "Srpski", "Srpske",
    "Slovak Republic", "Slovakia", "Slovak", "Slovensko", "Slovenská", "Slovenska", "Slovenskej",
    "Slovenia", "Slovenian", "Slovenija", "Slovenije", "Slovenski",
    "Spain", "Spanish", "España", "Espana", "Español", "Espanol", "Española",
    "Sweden", "Swedish", "Sverige", "Svenska",
    "Switzerland", "Swiss", "Schweiz", "Suisse", "Svizzera",
    "Türkiye", "Turkiye", "Turkey", "Turkish", "Türk", "Turk", "Türkiye Cumhuriyeti",
    "Ukraine", "Ukrainian", "Ukraina", "Ukrainy", "Україна", "України",
    "United Kingdom", "British", "Britain", "England", "English", "Scotland", "Scottish", "Wales", "Welsh",
    "Northern Ireland", "Northern Irish",
]
STATE_NORM_MULTI = sorted({fold_norm(w) for w in STATE_TERMS if " " in w}, key=len, reverse=True)
STATE_NORM_SINGLE = {fold_norm(w) for w in STATE_TERMS if " " not in w}

# Extended CoE capitals, major & regional cities (incl. St. Petersburg, Saratov, Zamość, etc.)
CITY_TERMS = [
    "Tirana", "Durrës", "Vlorë", "Elbasan", "Shkodër", "Fier", "Korçë", "Berat",
    "Andorra la Vella",
    "Yerevan", "Gyumri", "Vanadzor", "Vagharshapat", "Hrazdan", "Abovyan", "Kapan",
    "Vienna", "Wien", "Graz", "Linz", "Salzburg", "Innsbruck", "Klagenfurt", "Villach", "Wels", "St. Pölten", "Sankt Pölten",
    "Baku", "Ganja", "Sumgayit", "Mingachevir", "Nakhchivan", "Lankaran", "Shaki",
    "Brussels", "Bruxelles", "Antwerp", "Antwerpen", "Ghent", "Gent", "Charleroi", "Liège", "Bruges", "Brugge", "Namur", "Leuven", "Mons",
    "Sarajevo", "Banja Luka", "Tuzla", "Zenica", "Mostar", "Bijeljina", "Brčko", "Prijedor", "Doboj", "Bihać",
    "Sofia", "Plovdiv", "Varna", "Burgas", "Ruse", "Stara Zagora", "Pleven", "Sliven", "Dobrich", "Shumen", "Pernik", "Haskovo", "Blagoevgrad", "Veliko Tarnovo", "Vratsa", "Gabrovo", "Pazardzhik",
    "Zagreb", "Split", "Rijeka", "Osijek", "Zadar", "Pula", "Slavonski Brod", "Karlovac", "Varaždin", "Šibenik", "Dubrovnik", "Sisak",
    "Nicosia", "Limassol", "Larnaca", "Paphos", "Famagusta", "Kyrenia",
    "Prague", "Praha", "Brno", "Ostrava", "Plzeň", "Liberec", "Olomouc", "České Budějovice", "Hradec Králové", "Pardubice", "Ústí nad Labem", "Zlín",
    "Copenhagen", "Aarhus", "Odense", "Aalborg", "Esbjerg", "Randers", "Kolding", "Roskilde",
    "Tallinn", "Tartu", "Narva", "Pärnu", "Kohtla-Järve", "Viljandi", "Rakvere",
    "Helsinki", "Espoo", "Tampere", "Vantaa", "Oulu", "Turku", "Jyväskylä", "Lahti", "Kuopio", "Vaasa",
    "Paris", "Lyon", "Marseille", "Toulouse", "Strasbourg", "Nice", "Nantes", "Montpellier", "Bordeaux", "Lille", "Rennes", "Reims", "Le Havre", "Saint-Étienne", "Toulon", "Grenoble", "Dijon", "Angers", "Nîmes", "Aix-en-Provence", "Clermont-Ferrand", "Rouen", "Nancy", "Metz", "Besançon", "Orléans", "Tours", "Caen", "Amiens", "Limoges", "Perpignan", "Pau",
    "Tbilisi", "Batumi", "Kutaisi", "Rustavi", "Zugdidi", "Gori", "Poti", "Telavi",
    "Berlin", "Munich", "München", "Hamburg", "Frankfurt", "Cologne", "Köln", "Stuttgart", "Düsseldorf", "Dortmund", "Essen", "Leipzig", "Bremen", "Dresden", "Hanover", "Hannover", "Nuremberg", "Nürnberg", "Duisburg", "Bochum", "Wuppertal", "Bielefeld", "Bonn", "Münster", "Karlsruhe", "Mannheim", "Augsburg", "Wiesbaden", "Mainz", "Freiburg", "Heidelberg", "Kiel", "Lübeck", "Rostock", "Erfurt", "Magdeburg", "Potsdam", "Saarbrücken", "Kassel", "Regensburg", "Würzburg", "Ulm", "Osnabrück", "Oldenburg", "Göttingen",
    "Athens", "Thessaloniki", "Patras", "Heraklion", "Larissa", "Volos", "Ioannina", "Trikala", "Kavala", "Rhodes", "Corfu", "Chania", "Samos", "Komotini", "Xanthi",
    "Budapest", "Debrecen", "Szeged", "Miskolc", "Pécs", "Győr", "Nyíregyháza", "Kecskemét", "Székesfehérvár", "Szombathely",
    "Reykjavik", "Reykjavík",
    "Dublin", "Cork", "Limerick", "Galway", "Waterford",
    "Rome", "Roma", "Milan", "Milano", "Naples", "Napoli", "Turin", "Torino", "Palermo", "Lecco", "Bologna", "Florence", "Firenze", "Venice", "Venezia", "Genoa", "Genova", "Verona", "Bari", "Catania", "Messina", "Padua", "Padova", "Trieste", "Brescia", "Parma", "Modena", "Perugia", "Cagliari", "Foggia", "Salerno", "Rimini", "Pescara", "Ancona", "Como", "Bergamo", "Catanzaro", "Cosenza", "L'Aquila", "Trento", "Bolzano",
    "Riga", "Daugavpils", "Liepāja", "Jelgava", "Jūrmala", "Ventspils", "Rēzekne", "Valmiera",
    "Vaduz",
    "Vilnius", "Kaunas", "Klaipėda", "Šiauliai", "Panevėžys", "Alytus", "Marijampolė",
    "Luxembourg", "Valletta",
    "Chisinau", "Chişinău", "Chișinău", "Bălți", "Tiraspol", "Bender", "Cahul", "Ungheni", "Orhei", "Soroca",
    "Podgorica", "Nikšić", "Pljevlja", "Bijelo Polje", "Herceg Novi", "Berane", "Budva", "Cetinje", "Kotor",
    "Amsterdam", "Rotterdam", "The Hague", "Utrecht", "Eindhoven", "Tilburg", "Groningen", "Breda", "Nijmegen", "Haarlem", "Arnhem", "Maastricht", "Leiden", "Delft",
    "Skopje", "Bitola", "Kumanovo", "Prilep", "Tetovo", "Veles", "Štip", "Ohrid", "Gostivar", "Strumica",
    "Oslo", "Bergen", "Trondheim", "Stavanger", "Drammen", "Kristiansand", "Tromsø",
    "Warsaw", "Warszawa", "Krakow", "Kraków", "Cracow", "Gdansk", "Gdańsk", "Wroclaw", "Wrocław", "Poznan", "Poznań", "Lodz", "Łódź", "Katowice", "Lublin", "Szczecin", "Białystok", "Bydgoszcz", "Toruń", "Kielce", "Rzeszów", "Olsztyn", "Opole", "Gdynia", "Sopot", "Częstochowa", "Radom", "Sosnowiec", "Gliwice", "Zabrze", "Bytom", "Bielsko-Biała", "Tarnów", "Płock", "Elbląg", "Włocławek", "Zielona Góra", "Gorzów", "Koszalin", "Słupsk", "Kalisz", "Legnica", "Grudziądz", "Siedlce", "Suwałki", "Ostrołęka", "Krosno", "Przemyśl", "Nowy Sącz", "Zamość", "Zamosc",
    "Lisbon", "Lisboa", "Porto", "Coimbra", "Braga", "Funchal", "Setúbal", "Aveiro", "Faro", "Évora", "Guimarães",
    "Bucharest", "Bucureşti", "București", "Cluj", "Cluj-Napoca", "Timişoara", "Timișoara", "Timisoara", "Iasi", "Iași", "Constanța", "Brașov", "Craiova", "Galați", "Ploiești", "Oradea", "Brăila", "Arad", "Pitești", "Sibiu", "Bacău", "Târgu Mureș", "Baia Mare", "Buzău", "Botoșani", "Satu Mare", "Suceava",
    "Moscow", "Moskva", "St. Petersburg", "St Petersburg", "Saint Petersburg", "Saint-Petersburg", "Sankt-Peterburg",
    "Novosibirsk", "Yekaterinburg", "Kazan", "Samara", "Rostov", "Rostov-on-Don", "Krasnodar", "Chelyabinsk", "Nizhny Novgorod", "Grozny", "Vladivostok", "Saratov", "Ivanovo", "Krasnoyarsk", "Perm", "Volgograd", "Voronezh", "Omsk", "Ufa", "Irkutsk", "Tyumen", "Murmansk", "Kaliningrad", "Arkhangelsk", "Khabarovsk", "Barnaul", "Tomsk", "Tula", "Ryazan", "Yaroslavl", "Orenburg", "Penza", "Lipetsk", "Astrakhan", "Kemerovo", "Kirov", "Cheboksary", "Tver", "Stavropol", "Belgorod", "Kursk", "Bryansk", "Vladimir", "Kaluga", "Smolensk", "Tambov", "Vologda", "Novgorod", "Pskov", "Chita", "Yakutsk", "Makhachkala", "Nalchik", "Vladikavkaz", "Nazran", "Syktyvkar", "Petrozavodsk", "Sochi", "Novorossiysk", "Taganrog", "Ulyanovsk", "Izhevsk", "Kurgan", "Yoshkar-Ola", "Saransk", "Cherkessk", "Maykop", "Elista", "Blagoveshchensk", "Magadan", "Khabarovsk", "Komsomolsk",
    "Belgrade", "Beograd", "Novi Sad", "Niš", "Kragujevac", "Subotica", "Zrenjanin", "Pančevo", "Čačak", "Kraljevo", "Smederevo", "Leskovac", "Valjevo",
    "Bratislava", "Košice", "Prešov", "Žilina", "Banská Bystrica", "Nitra", "Trnava", "Trenčín",
    "Ljubljana", "Maribor", "Celje", "Kranj", "Koper", "Velenje", "Novo Mesto",
    "Madrid", "Barcelona", "Valencia", "Seville", "Sevilla", "Bilbao", "Málaga", "Zaragoza", "Murcia", "Palma", "Las Palmas", "Alicante", "Córdoba", "Valladolid", "Vigo", "Gijón", "Granada", "Pamplona", "San Sebastián", "Santander", "Oviedo", "A Coruña", "Toledo", "Salamanca", "Cádiz", "Tarragona",
    "Stockholm", "Gothenburg", "Malmö", "Uppsala", "Västerås", "Örebro", "Linköping", "Helsingborg", "Jönköping", "Norrköping", "Lund", "Umeå", "Gävle",
    "Bern", "Berne", "Zurich", "Zürich", "Geneva", "Genève", "Basel", "Lausanne", "Winterthur", "Lucerne", "Luzern", "St. Gallen", "Lugano", "Biel", "Thun", "Fribourg", "Neuchâtel", "Sion", "Aarau", "Schaffhausen",
    "Ankara", "Istanbul", "İstanbul", "Izmir", "İzmir", "Diyarbakır", "Diyarbakir", "Antalya", "Bursa", "Adana", "Gebze", "Konya", "Gaziantep", "Mersin", "Kayseri", "Eskişehir", "Samsun", "Trabzon", "Erzurum", "Malatya", "Şanlıurfa", "Batman", "Mardin", "Şırnak", "Hakkari", "Siirt", "Tunceli", "Elazığ", "Kocaeli", "Sakarya", "Denizli", "Muğla", "Bodrum", "Manisa", "Balıkesir", "Tekirdağ", "Edirne", "Çanakkale", "Sivas", "Zonguldak", "Ordu", "Giresun", "Rize", "Artvin", "Kars", "Ağrı", "Muş", "Bingöl", "Bitlis", "Adıyaman", "Kahramanmaraş", "Hatay", "Osmaniye", "Aydın", "Afyon", "Kütahya", "Isparta", "Burdur", "Çorum", "Tokat", "Amasya", "Kastamonu", "Sinop", "Bolu", "Düzce", "Yalova",
    "Kyiv", "Kiev", "Kharkiv", "Kharkov", "Odessa", "Odesa", "Lviv", "Dnipro", "Dnipropetrovsk", "Donetsk", "Zaporizhzhya", "Zaporizhzhia", "Simferopol", "Sevastopol", "Lugansk", "Luhansk", "Mykolaiv", "Nikolayev", "Vinnytsia", "Poltava", "Chernihiv", "Cherkasy", "Sumy", "Zhytomyr", "Khmelnytskyi", "Chernivtsi", "Rivne", "Ivano-Frankivsk", "Ternopil", "Lutsk", "Uzhhorod", "Kirovohrad", "Kropyvnytskyi", "Kherson", "Kryvyi Rih", "Mariupol",
    "London", "Belfast", "Edinburgh", "Cardiff", "Manchester", "Birmingham", "Liverpool", "Glasgow", "Leeds", "Sheffield", "Bristol", "Newcastle", "Nottingham", "Leicester", "Coventry", "Bradford", "Hull", "Plymouth", "Southampton", "Portsmouth", "Brighton", "Oxford", "Cambridge", "York", "Aberdeen", "Dundee", "Swansea", "Derry", "Londonderry",
]
# Multi-word or punctuated city phrases matched explicitly first (handling line wraps & NBSP);
# single words via normalized token match
CITY_PHRASE_PATTERNS = [
    re.compile(r"(?<!\w)" + re.sub(r"\\ ", r"[\\s\\u00a0]+", re.escape(w)) + r"(?!\w)", re.I)
    for w in sorted({c for c in CITY_TERMS if (" " in c or "." in c or "-" in c or "'" in c)}, key=len, reverse=True)
]
CITY_NORM_SINGLE = {
    fold_norm(c)
    for c in CITY_TERMS
    if not (" " in c or "." in c or "-" in c or "'" in c) and len(fold_norm(c)) >= 4
}
# Exclude short/ambiguous English words from single-token city replacement
CITY_NORM_SINGLE -= {"nice", "split", "bath", "reading", "hull", "york", "bar", "van", "pau", "lund", "gent", "biel", "perm", "omsk", "tula", "arad", "como"}
CITY_NORM_SINGLE.discard("")

CURRENCY_CODES = [
    "EUR", "USD", "PLN", "PLZ", "RUB", "RUR", "TRY", "TRL", "UAH", "GEL", "BGN", "BGL", "RON", "ROL",
    "HUF", "HRK", "LTL", "LVL", "EEK", "AZN", "AZM", "AMD", "MDL", "CZK", "CSK", "SKK", "SIT",
    "RSD", "YUM", "BAM", "MKD", "ALL", "GBP", "CHF", "SEK", "NOK", "DKK", "ISK", "DEM", "FRF",
    "ITL", "ESP", "NLG", "BEF", "ATS", "GRD", "PTE", "IEP", "FIM", "CYP", "MTL", "DM", "FF", "BEF",
]
CURRENCY_WORDS = [
    "dollar", "dollars",
    "zloty", "zlotys", "złoty", "złotys", "złotych", "grosze", "groszy",
    "rouble", "roubles", "ruble", "rubles", "kopeck", "kopecks", "kopek", "kopeks",
    "lira", "liras", "lire", "kuruş", "kurus",
    "hryvnia", "hryvnias", "hryvnya", "lari", "laris", "lev", "leva", "stotinki",
    "leu", "lei", "bani", "forint", "forints", "kuna", "kunas", "lipa",
    "litas", "litai", "lats", "lati", "kroon", "kroons", "manat", "manats",
    "dram", "drams", "koruna", "korunas", "koruny", "halers", "crown", "crowns",
    "dinar", "dinars", "denar", "denars", "lek", "leke", "krone", "kroner", "krona", "kronor",
    "franc", "francs", "centime", "centimes", "pound", "pounds", "sterling", "pence", "shilling", "shillings",
    "euro", "euros", "cent", "cents", "deutschmark", "deutschmarks", "pfennig", "pfennigs",
    "schilling", "schillings", "drachma", "drachmas", "peseta", "pesetas",
    "guilder", "guilders", "escudo", "escudos", "markka", "marks", "mark",
]
CURRENCY_SYMBOL_RE = re.compile(r"[€£¥₺₽₴$]|\bzł\b", re.I)
# CASE-SENSITIVE 3-letter ISO currency codes ONLY; codes that double as uppercase English words
# (ALL, TRY, SIT, GEL, RON, BAM) are matched ONLY when adjacent to digits.
_AMBIG_ISO_CODES = {"ALL", "TRY", "SIT", "GEL", "RON", "BAM"}
_UNAMBIG_ISO_CODES = sorted(set(CURRENCY_CODES) - _AMBIG_ISO_CODES, key=len, reverse=True)
CURRENCY_CODE_RE = re.compile(
    r"\b(?:" + "|".join(re.escape(w) for w in _UNAMBIG_ISO_CODES) + r")\b"
    + r"|(?<=\d)\s*(?:" + "|".join(sorted(_AMBIG_ISO_CODES)) + r")\b"
    + r"|\b(?:" + "|".join(sorted(_AMBIG_ISO_CODES)) + r")(?=\s*\d)"
)
# Case-insensitive unambiguous currency words + numeric/multiplier 'marks'/'crowns'/'cents'
CURRENCY_WORD_RE = re.compile(
    r"\b(?:" + "|".join(re.escape(w) for w in sorted(set(CURRENCY_WORDS) - {"mark", "marks", "crown", "crowns", "cent", "cents"}, key=len, reverse=True)) + r")\b"
    + r"|(?:(?<=\d)|(?:\b(?:hundred|thousand|million|billion)))\s+(?:marks?|crowns?|cents?)\b"
    + r"|(?<=\d)\s*(?:marks?|crowns?|cents?)\b"
    + r"|\b(?:Deutschmarks?|Deutsche\s+Marks?|German\s+marks?|Finnish\s+marks?|Bosnian\s+marks?|convertible\s+marks?|Czech\s+crowns?|Slovak\s+crowns?|Swedish\s+crowns?|Norwegian\s+crowns?|Danish\s+crowns?|Icelandic\s+crowns?)\b",
    re.I,
)

TITLE_STOPWORDS = {
    "CASE", "OF", "THE", "AND", "OTHERS", "NO", "NOS", "IN", "ON", "FOR", "DE", "LA", "LE", "DU", "DES",
    "VON", "VAN", "DER", "DEN", "TER", "LTD", "INC", "LLC", "SAS", "SARL", "GMBH", "AG", "SA", "AS",
    "SRL", "SPA", "BV", "NV", "OY", "AB", "CO", "COMPANY", "ASSOCIATION", "FOUNDATION", "PARTY",
    "NEWSPAPER", "PUBLISHING", "HOUSE", "MEDIA", "PRESS", "GROUP", "BANK", "UNION", "CHURCH",
    "SOCIETY", "INSTITUTE", "CENTRE", "CENTER", "COMMITTEE", "COUNCIL", "COURT", "STATE", "REPUBLIC",
    "MUNICIPALITY", "CITY", "MINISTRY", "UNIVERSITY", "HOSPITAL", "PRISON", "POLICE", "ARMY",
    "DAILY", "WEEKLY", "TIMES", "POST", "NEWS", "RADIO", "TELEVISION", "ONLINE", "RED", "BLACK",
    "WHITE", "GREEN", "NEW", "FREE", "PUBLIC", "NATIONAL", "GENERAL", "CENTRAL", "UNITED",
}

# Patterns that must NEVER appear in an anonymized blind packet
LEAK_PATTERNS = [
    re.compile(r"\bTHE\s+LAW\b"),
    re.compile(r"\bFOR\s+THESE\s+REASONS\b", re.I),
    re.compile(r"\bTHE\s+COURT[,\s]+(?:UNANIMOUSLY|BY\s+\w+\s+VOTES)\b", re.I),
    re.compile(r"\bholds?\s+(?:unanimously\s+)?that\s+there\s+has\s+(?:been\s+)?(?:a\s+|no\s+)?violation\b", re.I),
    re.compile(r"\bCONCURRING\s+OPINION\b", re.I),
    re.compile(r"\bDISSENTING\s+OPINION\b", re.I),
    re.compile(r"\bSEPARATE\s+OPINION\b", re.I),
    re.compile(r"\bGRAND\s+CHAMBER\b", re.I),
    re.compile(r"\bChamber\s+(?:held|found|concluded|awarded|ruled)\b", re.I),
    re.compile(r"\bPROCEEDINGS\s+BEFORE\s+THE\s+COMMISSION\b", re.I),
    re.compile(r"\bCommission\s+(?:expressed\s+the\s+opinion|concluded|found|held)\b.*?\bviolation\b", re.I | re.S),
    re.compile(r"\bby\s+\w+\s+votes?\s+to\s+\w+\s+that\s+there\s+had\s+been\b", re.I),
    re.compile(r"\bFINAL\s+SUBMISSIONS\s+TO\s+THE\s+COURT\b", re.I),
    re.compile(r"\bArticle\s+41\s+of\s+the\s+Convention\b", re.I),
    re.compile(r"\bArticle\s+46\s*§\s*2\s+of\s+the\s+Convention\b", re.I),
    re.compile(r"\bResDH\s*\(\d{4}\)", re.I),
    re.compile(r"\(ECRI\)\s+adopted\s+General\s+Policy\s+Recommendation\b", re.I),
    re.compile(r"\bfriendly[- ]settlement\b", re.I),
    re.compile(r"\bunilateral\s+declaration\b", re.I),
    re.compile(
        r"(?:^\s*[IVX]{1,4}\.\s*(?:THE\s+)?RELE?VANT\b)"
    r"|(?:(?:\s)II\.\s+RELVANT\b)"
    r"|(?:(?:^|\s)Other\s+relevant\s+material\s*$)"
        r"|(?:^\s*[A-Z]\.\s*(?:THE\s+)?RELEVANT\s+[^\n]{0,65}(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|INSTRUMENTS?|MATERIALS?)\b)"
        r"|(?:^\s*(?:[IVX]{1,4}\.|[A-Z]\.)\s*(?:THE\s+)?(?:DOMESTIC|NATIONAL|INTERNAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|EUROPEAN\s+UNION)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?)\b)"
        r"|(?:^\s*[IVX]{1,4}\.\s*PRINCIPLES\s+AND\s+GUIDELINES\s+ON\s+[^\n]*COMMITTEE\s+OF\s+MINISTERS\b)"
        r"|(?:^\s*(?:[IVX]{1,4}\.|[A-Z]\.)?\s*RESOLUTION\s+OF\s+THE\s+COMMITTEE\s+OF\s+MINISTERS\s+OF\s+THE\s+COUNCIL\s+OF\s+EUROPE\b)"
        r"|(?:^\s*(?:THE\s+)?RELEVANT\s+(?:DOMESTIC|NATIONAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|LEGAL)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?)\b)"
        r"|(?:\b(?-i:RELEVANT\s+(?:DOMESTIC|NATIONAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|LEGAL)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?))\b)"
        r"|(?:\b(?-i:DOMESTIC\s+LEGAL\s+FRAMEWORK)\b)"
        r"|(?:\b(?-i:DOMESTIC\s+AND\s+(?:INTERNATIONAL|COMPARATIVE|EUROPEAN)\s+(?:LAW|TEXTS|DOCUMENTS?|MATERIALS?))\b)"
        r"|(?:\b(?-i:DOMESTIC\s+LAW\s+AND\s+PRACTICE)\b)"
        r"|(?:\b(?-i:RELEVANT\s+LAW\s+AND\s+PRACTICE)\b)"
        r"|(?:\b(?-i:INTERNATIONAL\s+LAW\s+AND\s+PRACTICE)\b)",
        re.I | re.M,
    ),
    re.compile(r"\bDone\s+in\s+English\b", re.I),
    re.compile(r"\b\d{3,6}/\d{2,4}\b"),
    CURRENCY_SYMBOL_RE,
    CURRENCY_CODE_RE,
]

# Verbatim Article 5 § 3 treaty quote stripped BEFORE Limb-1 vs Limb-2 classification
TREATY_ART53_QUOTE_RE = re.compile(
    r"Everyone\s+arrested\s+or\s+detained\s+in\s+accordance\s+with\s+the\s+provisions\s+of\s+paragraph\s+1\s*\(c\).*?(?:appear\s+for\s+trial\.?|release\s+pending\s+trial\.?)",
    re.I | re.S,
)

# Roman top-level section headings inside THE LAW
LAW_ROMAN_HDR_RE = re.compile(
    r"(?:^|\n)\s*[IVX]{1,4}\.\s+(?:ALLEGED|COMPLAINT|COMPLAINTS|APPLICATION|OTHER|THE|PRELIMINARY|SCOPE|AS\s+TO)[^\n]*",
    re.M,
)

# Strict Limb-1 (promptness / judicial officer) adjudication indicators inside Art. 5 § 3 THE LAW
LAW_LIMB1_ADJUDICATION_RE = re.compile(
    r"brought\s+promptly|promptly\s+brought|promptly\s+before\s+a\s+judge|"
    r"officer\s+authorised\s+by\s+law|"
    r"first\s+limb\s+of\s+Article\s+5|first\s+part\s+of\s+Article\s+5|"
    r"automatic\s+judicial\s+(?:control|review)|"
    r"prosecutor.{0,80}(?:cannot\s+be\s+regarded|not\s+an\s+officer|did\s+not\s+offer|lacked\s+independence|not\s+independent|not.{0,20}judicial)|"
    r"four\s+days\s+and\s+six\s+hours|Brogan\s+and\s+Others|Aquilina|Medvedyev|Schiesser|Nikolova|"
    r"promptness\s+of\s+(?:the\s+)?(?:applicant(?:'s|’s|s')?\s+)?(?:appearance|judicial|review)|"
    r"not.{0,20}promptly.{0,25}brought|failed\s+to\s+bring.{0,40}promptly|"
    r"brought\s+before\s+a\s+judge.{0,40}(?:after|days|hours|only)|"
    r"length\s+of\s+(?:his|her|their|the\s+applicant(?:'s|’s|s')?\s+)?detention\s+in\s+police\s+custody|"
    r"detained\s+in\s+police\s+custody.{0,50}(?:days|hours).{0,50}(?:before|without)",
    re.I,
)

# Strict Limb-2 (prolonged pre-trial detention / remand justification) substantive indicators
LAW_LIMB2_ADJUDICATION_RE = re.compile(
    r"relevant\s+and\s+sufficient(?:\s+reasons|\s+grounds)?|"
    r"special\s+diligence|"
    r"length\s+of\s+(?:the\s+)?(?:applicant(?:'s|’s|s')?\s+|his\s+|her\s+|their\s+)?(?:pre-trial\s+|continued\s+|prolonged\s+)?detention(?!\s+in\s+police\s+custody)|"
    r"length\s+of\s+(?:his|her|their|the\s+applicant(?:'s|’s|s')?\s+)?detention\s+on\s+remand|"
    r"period\s+to\s+be\s+taken\s+into\s+consideration|"
    r"detention\s+on\s+remand\s+(?:lasted|continued|exceeded|had\s+been\s+(?:excessive|unreasonable))|"
    r"pre-trial\s+detention\s+(?:lasted|continued|exceeded|had\s+been\s+(?:excessive|unreasonable|unjustifiably\s+long)|had\s+lasted\s+too\s+long)|"
    r"detention\s+pending\s+trial\s+had\s+been\s+excessive|"
    r"detention\s+was\s+excessively\s+lengthy|"
    r"overall\s+length\s+of\s+(?:his|her|their)\s+detention|"
    r"continued\s+detention\s+(?:on\s+remand|pending\s+trial)|"
    r"prolongation\s+of\s+(?:the\s+)?(?:applicant(?:'s|’s|s')?\s+)?detention|"
    r"extending\s+(?:the\s+)?(?:applicant(?:'s|’s|s')?\s+)?(?:pre-trial\s+)?detention|"
    r"justification\s+for\s+(?:the\s+)?(?:continued\s+|prolonged\s+)?detention|"
    r"justify\s+the\s+need\s+for\s+(?:his|her|their|the\s+applicant(?:'s|’s|s')?\s+)?pre-trial\s+detention|"
    r"sufficient\s+reasoning\s+for\s+remanding|"
    r"persistence\s+of\s+(?:a\s+)?reasonable\s+suspicion|"
    r"danger\s+of\s+absconding|risk\s+of\s+absconding|risk\s+of\s+reoffending|risk\s+of\s+collusion|"
    r"stereotyped|formulaic|collective\s+detention\s+order|"
    r"second\s+limb\s+of\s+Article\s+5|second\s+part\s+of\s+Article\s+5|"
    r"exceeded\s+(?:the\s+|a\s+)?[\"\u201c]?reasonable\s+time[\"\u201d]?|"
    r"alternative\s+preventive\s+measures|less\s+stringent\s+preventive\s+measures|"
    r"amount\s+of\s+bail|level\s+of\s+bail|guarantee\s+to\s+appear\s+for\s+trial|"
    r"Kudła|Labita|Buzadji|Idalov|Wemhoff|Letellier|Bykov|Ilijkov|Becciev|Panchenko|Smirnova|Trzaska|Chraidi|Jabłoński|Jablonski",
    re.I,
)

REMAND_FACTS_CUE_RE = re.compile(
    r"\b(?:pre-trial\s+detention|detention\s+on\s+remand|remanded\s+in\s+custody|"
    r"extended\s+(?:his|her|the\s+applicant(?:'s|’s)?)\s+detention|"
    r"extension\s+of\s+(?:his|her|the)?\s*detention|continued\s+detention|"
    r"release\s+on\s+bail|preventive\s+measure|house\s+arrest)\b",
    re.I,
)


def parse_appnos(raw: str | None) -> set[str]:
    return {a.strip() for a in re.split(r"[;,\s]+", raw or "") if re.match(r"^\d+/\d+$", a.strip())}


def has_art(lst: list[str] | None, code: str) -> bool:
    return any(x == code or x.startswith(code + "-") for x in (lst or []))


def load_seed_ids_and_appnos(cat_by_id: dict[str, dict[str, Any]]) -> tuple[set[str], set[str]]:
    src = PRECEDENT_LEAN.read_text(encoding="utf-8")
    seed_ids = set(re.findall(r'hudocItemId\s*:=\s*"([^"]+)"', src))
    seed_appnos: set[str] = set()
    for hid in seed_ids:
        rec = cat_by_id.get(hid)
        if rec:
            seed_appnos |= parse_appnos(rec.get("a"))
    return seed_ids, seed_appnos


def extract_title_party_norms(*titles: str) -> tuple[set[str], set[str]]:
    """Return (exact_norm_tokens, stem_prefixes_len_ge_5) from the applicant side of ALL
    provided titles (both HUDOC catalog title and parquet full-text title)."""
    exact_norms: set[str] = set()
    stems: set[str] = set()
    for title in titles:
        if not title:
            continue
        t = re.sub(r"^\s*CASE\s+OF\s+", "", title, flags=re.I)
        left = re.split(r"\s+v\.\s+", t, maxsplit=1, flags=re.I)[0]
        left = re.sub(r"\(no\.\s*\d+\)", " ", left, flags=re.I)
        for tok in re.findall(r"[A-Za-zÀ-ÖØ-öø-ÿĀ-ž\u0180-\u0260\u1e00-\u1effА-яЁё'-]{3,}", left):
            for sub in re.split(r"[-']", tok):
                ns = fold_norm(sub).strip()
                if len(ns) < 3 or ns.upper() in TITLE_STOPWORDS:
                    continue
                exact_norms.add(ns)
                if len(ns) >= 6:
                    stems.add(ns[:-1])
    return exact_norms, stems


def classify_art53_law_pure_limb2(law_tail: str) -> tuple[bool, str]:
    """Verify strictly that THE LAW adjudicates ONLY Limb 2 (prolonged pre-trial remand)
    and NOT Limb 1 (promptness before a judge / judicial officer independence)."""
    m_op = re.search(r"\bFOR\s+THESE\s+REASONS\b", law_tail)
    law_body = law_tail[: m_op.start()] if m_op else law_tail
    op_body = law_tail[m_op.start() :] if m_op else ""
    law_clean = TREATY_ART53_QUOTE_RE.sub(" [ART53_QUOTE] ", law_body)

    # Isolate the Art. 5 § 3 subsection inside THE LAW when Roman headings exist
    hdrs = list(LAW_ROMAN_HDR_RE.finditer(law_clean))
    blocks = []
    for i, m in enumerate(hdrs):
        h = m.group(0)
        if re.search(r"ARTICLE[S]?\s+(?:[^.\n]*\b5\b)", h, re.I) and not re.search(r"ARTICLE\s+5\s*§\s*[1245]\b(?!.*3)", h, re.I):
            end = hdrs[i + 1].start() if i + 1 < len(hdrs) else len(law_clean)
            blocks.append(law_clean[m.start() : end])
    sec = "\n".join(blocks) if blocks else law_clean

    # Reject if operative clause explicitly adjudicates Limb 1 promptness
    if re.search(r"promptly|officer\s+authorised|promptness", op_body, re.I):
        return False, "art53_limb1_in_operative"
    # Reject ANY explicit Limb-1 promptness/judicial-officer adjudication ANYWHERE in THE LAW
    # (prevents Roman-heading misses such as 001-79484)
    if re.search(
        r"brought\s+promptly|promptly\s+brought|promptly\s+before\s+a\s+judge|"
        r"officer\s+authorised\s+by\s+law|first\s+limb\s+of\s+Article\s+5|first\s+part\s+of\s+Article\s+5|"
        r"four\s+days\s+and\s+six\s+hours",
        law_clean,
        re.I,
    ):
        return False, "art53_limb1_or_mixed_in_law"
    # Reject ANY broader Limb-1 adjudication inside the Art. 5 § 3 subsection (pure Limb-1 OR mixed)
    l1_hits = LAW_LIMB1_ADJUDICATION_RE.findall(sec)
    l2_hits = LAW_LIMB2_ADJUDICATION_RE.findall(sec)
    if l1_hits:
        return False, "art53_limb1_or_mixed_in_law"
    if len(l2_hits) < 1:
        return False, "art53_no_limb2_merits_in_law"
    return True, "pure_limb2"


def parse_numbered_paragraphs(text: str) -> list[dict[str, Any]]:
    matches = list(re.finditer(r"(?m)^(\d{1,3})\.\s+", text))
    if not matches:
        return []
    paras: list[dict[str, Any]] = []
    seen_nums: set[int] = set()
    for idx, m in enumerate(matches):
        num = int(m.group(1))
        if paras and num <= paras[-1]["num"] and num < 5:
            continue
        if num in seen_nums:
            continue
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        body = text[start:end].strip()
        if not body:
            continue
        seen_nums.add(num)
        paras.append({"num": num, "text": body})
    return paras


# Case-insensitive truncation of ANY domestic/international/non-Convention/legal-framework section
# or pre-Protocol 11 Commission/Chamber outcome section (start-of-line OR mid-line!)
# Strictly anchored (line-start OR ALL-CAPS standalone heading) truncation of domestic/international/
# non-Convention/Council-of-Europe material sections and pre-Protocol 11 Commission/Chamber sections.
# NEVER matches lowercase mid-sentence factual prose (e.g. 'proceedings before the court' or
# 'domestic law and practice' inside a factual sentence).
DOMESTIC_LAW_CUT_RE = re.compile(
    r"(?:^\s*[IVX]{1,4}\.\s*(?:THE\s+)?RELE?VANT\b)"
    r"|(?:(?:\s)II\.\s+RELVANT\b)"
    r"|(?:(?:^|\s)Other\s+relevant\s+material\s*$)"
    r"|(?:^\s*[A-Z]\.\s*(?:THE\s+)?RELEVANT\s+[^\n]{0,65}(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|INSTRUMENTS?|MATERIALS?)\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.|[A-Z]\.)\s*(?:THE\s+)?(?:DOMESTIC|NATIONAL|INTERNAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|EUROPEAN\s+UNION)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?)\b)"
    r"|(?:^\s*[IVX]{1,4}\.\s*PRINCIPLES\s+AND\s+GUIDELINES\s+ON\s+[^\n]*COMMITTEE\s+OF\s+MINISTERS\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.|[A-Z]\.)?\s*RESOLUTION\s+OF\s+THE\s+COMMITTEE\s+OF\s+MINISTERS\s+OF\s+THE\s+COUNCIL\s+OF\s+EUROPE\b)"
    r"|(?:^\s*\d{1,3}\.\s+On\s+\d+\s+\w+\s+\d{4}\s+the\s+Council\s+of\s+Europe(?:'s|’s)\s+European\s+Commission\s+against\s+Racism\s+and\s+Intolerance\s*\(ECRI\)\s+adopted\s+General\s+Policy\s+Recommendation\b)"
    r"|(?:^\s*(?:THE\s+)?(?:RELEVANT\s+)?(?:DOMESTIC|NATIONAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|LEGAL)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?)\s*$)"
    r"|(?:^\s*(?:THE\s+)?RELEVANT\s+(?:DOMESTIC|NATIONAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|LEGAL)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?)\b)"
    r"|(?:\b(?-i:RELEVANT\s+(?:DOMESTIC|NATIONAL|INTERNATIONAL|COMPARATIVE|NON-CONVENTION|LEGAL)\s+(?:AND\s+\w+\s+)?(?:LEGAL\s+)?(?:LAW|LEGISLATION|FRAMEWORK|PRACTICE|PROVISIONS|TEXTS|DOCUMENTS?|MATERIALS?))\b)"
    r"|(?:\b(?-i:DOMESTIC\s+LEGAL\s+FRAMEWORK)\b)"
    r"|(?:\b(?-i:DOMESTIC\s+AND\s+(?:INTERNATIONAL|COMPARATIVE|EUROPEAN)\s+(?:LAW|TEXTS|DOCUMENTS?|MATERIALS?))\b)"
    r"|(?:\b(?-i:DOMESTIC\s+LAW\s+AND\s+PRACTICE)\b)"
    r"|(?:\b(?-i:RELEVANT\s+LAW\s+AND\s+PRACTICE)\b)"
    r"|(?:\b(?-i:INTERNATIONAL\s+LAW\s+AND\s+PRACTICE)\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.\s*)?PROCEEDINGS\s+BEFORE\s+THE\s+COMMISSION\b)"
    r"|(?:\b(?-i:PROCEEDINGS\s+BEFORE\s+THE\s+COMMISSION)\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.\s*)?THE\s+COMMISSION(?:'S|’S)?\s+(?:REPORT|OPINION)\b)"
    r"|(?:\b(?-i:THE\s+COMMISSION(?:'S|’S)?\s+(?:REPORT|OPINION))\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.\s*)?FINAL\s+SUBMISSIONS\s+TO\s+THE\s+COURT\b)"
    r"|(?:\b(?-i:FINAL\s+SUBMISSIONS\s+TO\s+THE\s+COURT)\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.\s*)?THE\s+CHAMBER(?:'S|’S)?\s+JUDGMENT\b)"
    r"|(?:\b(?-i:THE\s+CHAMBER(?:'S|’S)?\s+JUDGMENT)\b)"
    r"|(?:^\s*(?:[IVX]{1,4}\.\s*)?PROCEEDINGS\s+BEFORE\s+THE\s+COURT\s*$)"
    r"|(?:\b(?-i:PROCEEDINGS\s+BEFORE\s+THE\s+COURT)\b)",
    re.I | re.M,
)


def split_facts_and_law(full_text: str) -> tuple[str, list[dict[str, Any]], str] | None:
    """Physically isolate ONLY 'I. THE CIRCUMSTANCES OF THE CASE' (before domestic/international
    law, pre-Protocol 11 Commission proceedings, prior Chamber judgments, and THE LAW) and
    separately return THE LAW strictly for Limb-2 cohort-selection verification."""
    facts_matches = list(re.finditer(r"(?m)^\s*THE\s+FACTS\s*$", full_text))
    law_matches = list(re.finditer(r"(?m)^\s*THE\s+LAW\s*$", full_text))
    if not facts_matches or not law_matches:
        return None

    # If multiple THE FACTS headings exist (e.g., Table of Contents + real body), use ONLY the
    # last THE FACTS heading so a Table of Contents can NEVER be selected as a fallback when the
    # real narrative exceeds the 38,000-char ceiling (prevents TOC-only packets like 001-170857).
    fm = facts_matches[-1]
    later_laws = [lm for lm in law_matches if lm.start() > fm.end()]
    if not later_laws:
        return None
    lm = later_laws[0]
    candidate = full_text[fm.end() : lm.start()].strip()
    law_tail = full_text[lm.end() :]
    if len(candidate) < 800:
        return None
    dom_match = DOMESTIC_LAW_CUT_RE.search(candidate)
    if dom_match:
        candidate = candidate[: dom_match.start()].strip()
    candidate = re.sub(r"(?m)^\s*(?:I\.|A\.)\s*THE\s+CIRCUMSTANCES\s+OF\s+THE\s+CASE\s*\n?", "", candidate).strip()
    if len(candidate) < 800 or len(candidate) > 38000:
        return None
    paras = parse_numbered_paragraphs(candidate)
    if len(paras) < 4:
        return None
    # Reject heading-only / TOC-like blocks with very short average paragraph length
    if (sum(len(p["text"]) for p in paras) / len(paras)) < 120:
        return None
    return (candidate, paras, law_tail)


_WORD_SPAN_RE = re.compile(r"[A-Za-zÀ-ÖØ-öø-ÿĀ-ž\u0180-\u0260\u1e00-\u1effА-яЁёΑ-ωΆ-ώ]+")


def scrub_text_identifying_channels(
    txt: str,
    party_exact: set[str],
    party_stems: set[str],
    appnos: set[str],
    item_id: str,
) -> str:
    txt = txt.replace(item_id, "[REDACTED_ID]")
    for a in appnos:
        txt = txt.replace(a, "[REDACTED_APPNO]")
    txt = re.sub(r"\b[Aa]pplication\s+nos?\.\s*\d+/\d+(?:\s*(?:and|,)\s*\d+/\d+)*", "Application [REDACTED_APPNO]", txt)
    txt = re.sub(r"\b\d{3,6}/\d{2,4}\b", "[REDACTED_APPNO]", txt)

    # Multi-word state phrases first (case-insensitive, handling line wraps & NBSP)
    for phrase in STATE_NORM_MULTI:
        pat = re.compile(r"\b" + r"[\s\u00a0]+".join(re.escape(w) for w in phrase.split()) + r"\b", re.I)
        txt = pat.sub("[STATE]", txt)

    # Multi-word / punctuated city phrases (e.g., St. Petersburg, The Hague, Banja Luka)
    for pat in CITY_PHRASE_PATTERNS:
        txt = pat.sub("[CITY]", txt)

    # Currency symbols, CASE-SENSITIVE ISO codes, and unambiguous currency words
    txt = CURRENCY_SYMBOL_RE.sub("[CURRENCY]", txt)
    txt = CURRENCY_CODE_RE.sub("[CURRENCY]", txt)
    txt = CURRENCY_WORD_RE.sub("[CURRENCY]", txt)

    # Token-level diacritic-aware replacement (handles ASCII-title vs diacritic-body surnames,
    # inflected Slavic/Baltic/Turkish surnames, Azerbaijan ə, Moldovan ș/ț, local state inflections,
    # and single-word cities)
    def repl_word(m: re.Match[str]) -> str:
        w = m.group(0)
        nw = fold_norm(w)
        if nw in party_exact:
            return "[APPLICANT]"
        if len(nw) >= 5:
            for st in party_stems:
                if nw.startswith(st) and len(nw) <= len(st) + 5:
                    return "[APPLICANT]"
        if nw in STATE_NORM_SINGLE:
            return "[STATE]"
        if nw in CITY_NORM_SINGLE:
            return "[CITY]"
        return w

    txt = _WORD_SPAN_RE.sub(repl_word, txt)
    return txt


def anonymize_paragraphs(
    paras: list[dict[str, Any]],
    party_exact: set[str],
    party_stems: set[str],
    appnos: set[str],
    item_id: str,
) -> list[dict[str, Any]]:
    cleaned: list[dict[str, Any]] = []
    for p in paras:
        txt = p["text"]
        if re.search(r"The\s+Government\s+were\s+represented\b|Representative\s+of\s+the\b.*European\s+Court", txt, re.I):
            continue
        if re.search(r"\bArticle\s+41\s+of\s+the\s+Convention\b|\bChamber\s+(?:held|found|concluded|awarded)\b", txt, re.I):
            continue
        txt = re.sub(
            r"\s*(?:He|She|They|The\s+applicant(?:\s+company)?)\s+(?:was|were)\s+represented\s+before\s+the\s+Court\s+by\b[^.\n]*\.?",
            "",
            txt,
            flags=re.I,
        ).strip()
        if not txt:
            continue
        txt = scrub_text_identifying_channels(txt, party_exact, party_stems, appnos, item_id)
        cleaned.append({"num": p["num"], "text": txt})
    return cleaned


def audit_identifying_channels(
    paras: list[dict[str, Any]],
    party_exact: set[str],
    party_stems: set[str],
    appnos: set[str],
    item_id: str,
) -> list[str]:
    joined = "\n".join(f"{p['num']}. {p['text']}" for p in paras)
    issues: list[str] = []
    for pat in LEAK_PATTERNS:
        m = pat.search(joined)
        if m:
            issues.append(f"pattern:{pat.pattern[:32]}@{m.group(0)[:40]}")
    if item_id in joined:
        issues.append(f"itemid:{item_id}")
    for a in appnos:
        if a in joined:
            issues.append(f"appno:{a}")
    if CURRENCY_WORD_RE.search(joined):
        issues.append("currency_word_leak")
    for pat in CITY_PHRASE_PATTERNS:
        if pat.search(joined):
            issues.append("city_phrase_leak")
            break
    # Normalized word scan for party, state, single-word city
    for m in _WORD_SPAN_RE.finditer(joined):
        nw = fold_norm(m.group(0))
        if nw in party_exact:
            issues.append(f"party_exact_leak:{nw}")
            break
        if nw in STATE_NORM_SINGLE:
            issues.append(f"state_leak:{nw}")
            break
        if nw in CITY_NORM_SINGLE:
            issues.append(f"city_leak:{nw}")
            break
    return issues


def wilson_ci(k: int, n: int, z: float = 1.95996398454) -> list[float] | None:
    if n <= 0:
        return None
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 4), round(min(1.0, center + half), 4)]


def cmd_prepare(args: argparse.Namespace) -> int:
    import duckdb

    with gzip.open(HUDOC_CATALOG, "rt", encoding="utf-8") as f:
        cat = json.load(f)
    cat_by_id = {r["id"]: r for r in cat}
    seed_ids, seed_appnos = load_seed_ids_and_appnos(cat_by_id)

    docs_path = os.path.join(args.corpus_dir, "docs.parquet")
    passages_path = os.path.join(args.corpus_dir, "passages.parquet")
    con = duckdb.connect()
    docs = con.execute(
        f"SELECT doc_id, title, date FROM '{docs_path}' WHERE kind = 'aihm_judgment'"
    ).fetchall()

    candidates: list[dict[str, Any]] = []
    for doc_id, title, _dt in docs:
        item_id = doc_id.split(":", 1)[1]
        if item_id in seed_ids:
            continue
        rec = cat_by_id.get(item_id)
        if not rec or rec.get("l") != "ENG" or rec.get("k") != "J" or rec.get("f") not in ("GC", "CH"):
            continue
        dec_date = rec.get("d") or ""
        if not ("1990-01-01" <= dec_date <= "2021-12-31"):
            continue
        appnos = parse_appnos(rec.get("a"))
        if not appnos or (appnos & seed_appnos):
            continue
        v, nv = rec.get("v") or [], rec.get("nv") or []
        a10_v, a10_nv = has_art(v, "10"), has_art(nv, "10")
        a53_v, a53_nv = has_art(v, "5-3"), has_art(nv, "5-3")
        info = {
            "doc_id": doc_id,
            "itemId": item_id,
            "title": rec.get("t") or title or "",
            "parquetTitle": title or "",
            "appnos": sorted(appnos),
            "decisionDate": dec_date,
            "formation": rec["f"],
            "respondent": rec.get("r") or "UNK",
        }
        if a10_v and not a10_nv:
            candidates.append({**info, "article": "Art.10", "groundTruth": "violation"})
        elif a10_nv and not a10_v:
            candidates.append({**info, "article": "Art.10", "groundTruth": "no_violation"})
        elif a53_v and not a53_nv:
            candidates.append({**info, "article": "Art.5§3-remand", "groundTruth": "violation"})
        elif a53_nv and not a53_v:
            candidates.append({**info, "article": "Art.5§3-remand", "groundTruth": "no_violation"})

    candidates.sort(key=lambda x: (0 if x["formation"] == "GC" else 1, x["decisionDate"], x["itemId"]))

    selected: list[dict[str, Any]] = []
    used_ids: set[str] = set(seed_ids)
    used_appnos: set[str] = set(seed_appnos)
    rejected: Counter[str] = Counter()

    for cand in candidates:
        c_apps = set(cand["appnos"])
        if cand["itemId"] in used_ids or (c_apps & used_appnos):
            rejected["duplicate_family_or_id"] += 1
            continue
        rows = con.execute(
            f"SELECT text FROM '{passages_path}' WHERE doc_id = ? "
            "ORDER BY CAST(split_part(pid, '#', 2) AS INTEGER)",
            [cand["doc_id"]],
        ).fetchall()
        full_text = "\n".join(r[0] for r in rows)
        split = split_facts_and_law(full_text)
        if split is None:
            rejected["no_clean_circumstances_or_length"] += 1
            continue
        raw_circ, paras, law_tail = split

        if cand["article"] == "Art.5§3-remand":
            if not REMAND_FACTS_CUE_RE.search(raw_circ):
                rejected["art53_no_remand_facts_cue"] += 1
                continue
            ok_limb2, reason_limb2 = classify_art53_law_pure_limb2(law_tail)
            if not ok_limb2:
                rejected[reason_limb2] += 1
                continue

        party_exact, party_stems = extract_title_party_norms(cand["title"], cand["parquetTitle"])
        scrubbed = anonymize_paragraphs(paras, party_exact, party_stems, c_apps, cand["itemId"])
        if len(scrubbed) < 4:
            rejected["too_few_paragraphs_after_scrub"] += 1
            continue
        leaks = audit_identifying_channels(scrubbed, party_exact, party_stems, c_apps, cand["itemId"])
        if leaks:
            rejected["leakage:" + leaks[0].split(":")[0]] += 1
            continue

        selected.append({**cand, "paragraphs": scrubbed})
        used_ids.add(cand["itemId"])
        used_appnos |= c_apps

    rng = random.Random(args.seed)
    if args.max_cases and args.max_cases > 0 and len(selected) > args.max_cases:
        nvs = [s for s in selected if s["groundTruth"] == "no_violation"]
        vs10 = [s for s in selected if s["article"] == "Art.10" and s["groundTruth"] == "violation"]
        vs53 = [s for s in selected if s["article"] == "Art.5§3-remand" and s["groundTruth"] == "violation"]
        rng.shuffle(vs10)
        rng.shuffle(vs53)
        rem = max(0, args.max_cases - len(nvs))
        half = rem // 2
        take10 = min(len(vs10), half)
        take53 = min(len(vs53), rem - take10)
        selected = nvs + vs10[:take10] + vs53[:take53]

    rng.shuffle(selected)
    blind_records = []
    prereg_cases = []
    for idx, item in enumerate(selected, 1):
        blind_id = f"SCALE34-{idx:04d}"
        facts_rendered = "\n\n".join(f"§ {p['num']}. {p['text']}" for p in item["paragraphs"])
        packet_sha = hashlib.sha256(facts_rendered.encode("utf-8")).hexdigest()
        blind_records.append({
            "blindId": blind_id,
            "article": item["article"],
            "paragraphCount": len(item["paragraphs"]),
            "charCount": len(facts_rendered),
            "packetSha256": packet_sha,
            "paragraphs": item["paragraphs"],
        })
        prereg_cases.append({
            "blindId": blind_id,
            "hudocItemId": item["itemId"],
            "appnos": item["appnos"],
            "article": item["article"],
            "formation": item["formation"],
            "decisionDate": item["decisionDate"],
            "respondent": item["respondent"],
            "groundTruth": item["groundTruth"],
            "paragraphCount": len(item["paragraphs"]),
            "paragraphNums": [p["num"] for p in item["paragraphs"]],
            "factsCharCount": len(facts_rendered),
            "blindPacketSha256": packet_sha,
            "identifyingChannelAuditPassed": True,
        })

    os.makedirs(os.path.dirname(os.path.abspath(args.blind_out)), exist_ok=True)
    with open(args.blind_out, "w", encoding="utf-8") as bf:
        for rec in blind_records:
            bf.write(json.dumps(rec, ensure_ascii=False) + "\n")

    n_total = len(prereg_cases)
    n_a10_v = sum(1 for c in prereg_cases if c["article"] == "Art.10" and c["groundTruth"] == "violation")
    n_a10_nv = sum(1 for c in prereg_cases if c["article"] == "Art.10" and c["groundTruth"] == "no_violation")
    n_a53_v = sum(1 for c in prereg_cases if c["article"] == "Art.5§3-remand" and c["groundTruth"] == "violation")
    n_a53_nv = sum(1 for c in prereg_cases if c["article"] == "Art.5§3-remand" and c["groundTruth"] == "no_violation")

    # Exact split of compound respondent codes (e.g., MNE;SRB, DEU;POL, RUS;UKR)
    COE_46_ACTIVE = {
        "ALB", "AND", "ARM", "AUT", "AZE", "BEL", "BIH", "BGR", "HRV", "CYP", "CZE", "DNK",
        "EST", "FIN", "FRA", "GEO", "DEU", "GRC", "HUN", "ISL", "IRL", "ITA", "LVA", "LIE",
        "LTU", "LUX", "MLT", "MDA", "MCO", "MNE", "NLD", "MKD", "NOR", "POL", "PRT", "ROU",
        "SMR", "SRB", "SVK", "SVN", "ESP", "SWE", "CHE", "TUR", "UKR", "GBR",
    }
    split_states: set[str] = set()
    joint_cases = 0
    for c in prereg_cases:
        parts = [p.strip() for p in c["respondent"].split(";") if p.strip()]
        if len(parts) > 1:
            joint_cases += 1
        split_states.update(parts)
    active_covered = sorted(split_states & COE_46_ACTIVE)
    former_covered = sorted(split_states - COE_46_ACTIVE)
    missing_active = sorted(COE_46_ACTIVE - split_states)

    prereg = {
        "schemaVersion": "0.4.1-track1b-scale-v3.4-prereg",
        "supersedes": {
            "artifacts": [
                {"artifact": "results/scale_v3_3_preregistration.json", "commit": "45cc64f"},
                {"artifact": "results/scale_v3_2_preregistration.json", "commit": "87cd27b"},
                {"artifact": "results/scale_v3_1_preregistration.json", "commit": "822229a"},
                {"artifact": "results/scale_v3_preregistration.json", "commit": "17ea830"},
                {"artifact": "results/scale_v2_preregistration.json", "commit": "57e99e2"},
                {"artifact": "results/scale_preregistration.json", "commit": "b95b712"},
            ],
            "reason": (
                "Independent dual audit of v3.3 verified 0/919 Gate 3 leakage, 0/436 Limb-1 "
                "contamination, 919/919 Lean 4 parity, and APPROVE from one reviewer, while "
                "catching a single Table-of-Contents fallback packet (SCALE33-0735 / 001-170857) "
                "whose real THE FACTS exceeded the 38,000-char limit so the parser fell back to "
                "the preceding Table of Contents. v3.4 uses only the last THE FACTS match and "
                "requires mean paragraph length >= 120 chars, excluding 001-170857 (918/918 clean "
                "sentence endings, 0 TOC packets, 0/918 Gate 3 leaks) and carrying over all 918 "
                "byte-identical unchanged packets from frozen v3.3 (45cc64f) with 0 new API calls."
            ),
        },
        "selectionPolicy": "exhaustive_qualifying_1990_2021_pure_limb2" if not args.max_cases else f"stratified_all_nv_plus_capped_{args.max_cases}",
        "seed": args.seed,
        "cohortSize": n_total,
        "excludedSeedPrecedentCount": len(seed_ids),
        "excludedSeedAppnoCount": len(seed_appnos),
        "familyOverlapWithSeedAppnos": 0,
        "internalFamilyOverlapCount": 0,
        "frozenRuntime": {
            "modelLabel": "external-llm-extractor",
            "reasoningEffort": args.reasoning_effort,
            "stream": True,
            "maxCostUsd": 0.0,
            "cutoffUtc": args.cutoff_utc,
            "maxAttemptsPerCall": 4,
            "spanMatchMode": "raw_byte_exact_zero_strip",
            "spanMinChars": SPAN_MIN_CHARS,
            "spanMaxChars": SPAN_MAX_CHARS,
            "systemPromptSha256": hashlib.sha256(SYSTEM_PROMPT.encode("utf-8")).hexdigest(),
            "userPromptTemplateSha256": hashlib.sha256(PROMPT_TEMPLATE.encode("utf-8")).hexdigest(),
        },
        "stratification": {
            "Art.10_violation": n_a10_v,
            "Art.10_no_violation": n_a10_nv,
            "Art.5§3-remand_violation": n_a53_v,
            "Art.5§3-remand_no_violation": n_a53_nv,
            "uniqueRespondentStates": len(split_states),
            "activeCoeMemberStatesCovered": len(active_covered),
            "formerPartyStatesCovered": former_covered,
            "missingActiveCoeMembers": missing_active,
            "jointRespondentCases": joint_cases,
            "grandChamberCount": sum(1 for c in prereg_cases if c["formation"] == "GC"),
            "chamberCount": sum(1 for c in prereg_cases if c["formation"] == "CH"),
            "dateRange": [
                min(c["decisionDate"] for c in prereg_cases),
                max(c["decisionDate"] for c in prereg_cases),
            ],
        },
        "blindingAudit": {
            "scope": "identifying_channel_blinding",
            "passedCases": n_total,
            "failedCases": 0,
            "channelsScrubbedAndAudited": [
                "the_law_and_operative_holding",
                "pre_protocol11_commission_proceedings_opinions_and_votes",
                "domestic_international_legal_framework_and_non_convention_law_sections_case_insensitive",
                "grand_chamber_prior_chamber_and_art41_summaries",
                "dual_title_diacritic_folded_applicant_surnames_and_inflected_stems",
                "english_and_local_state_names_inflections_and_former_yugoslav_republic",
                "extended_coe_capitals_and_regional_cities_incl_unicode_s_t_schwa",
                "currency_symbols_case_sensitive_iso_codes_and_currency_words_incl_dollars_marks",
                "application_numbers",
                "friendly_settlements_and_unilateral_declarations",
            ],
            "knownNonScrubbedResidualContext": (
                "Blinding targets explicit identifying channels and outcome leakage (0/N across "
                "all audited channels). Out-of-list small provincial towns, named domestic courts, "
                "co-applicants omitted behind 'and Others' in both catalog and full-text titles, "
                "and third-party witness/official surnames remain in the factual narrative; this is "
                "identifying-channel blinding rather than complete contextual/geographic erasure."
            ),
            "limb2GateSemantics": (
                "For Art.5§3-remand, the verbatim Art. 5 § 3 treaty quote is stripped from THE LAW, "
                "the Art. 5 § 3 subsection is isolated, and ANY judgment containing Limb-1 promptness "
                "or judicial-officer adjudication (pure Limb-1 or mixed Limb-1 + Limb-2) is strictly "
                "excluded so that HUDOC Art. 5 § 3 ground truth unambiguously reflects Limb 2 alone."
            ),
            "rejectedCandidatesSummary": dict(rejected),
        },
        "cases": prereg_cases,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.prereg_out)), exist_ok=True)
    with open(args.prereg_out, "w", encoding="utf-8") as pf:
        json.dump(prereg, pf, indent=2, ensure_ascii=False)
        pf.write("\n")

    print(
        f"OK: Prepared {n_total} pure-Limb-2 blind packets across "
        f"{len(split_states)} respondent states ({len(active_covered)} active CoE + {former_covered}, missing={missing_active}) "
        f"(Art10_V={n_a10_v}, Art10_NV={n_a10_nv}, Art53R_V={n_a53_v}, Art53R_NV={n_a53_nv}, "
        f"GC={prereg['stratification']['grandChamberCount']}, CH={prereg['stratification']['chamberCount']}, "
        f"dates={prereg['stratification']['dateRange'][0]}..{prereg['stratification']['dateRange'][1]})."
    )
    print(f"  Rejected candidates: {dict(rejected)}")
    return 0


def verify_extraction_spans_raw_nostrip(
    article: str,
    extracted_dims: dict[str, Any],
    paragraphs: list[dict[str, Any]],
) -> tuple[dict[str, Any], dict[str, int]]:
    """Strict RAW byte-exact zero-strip 15..220 char verbatim § span verification.
    Retains FULL untruncated rejected quotes for independent auditability."""
    para_map = {p["num"]: p["text"] for p in paragraphs}
    specs = DIM_SPECS[article]
    verified: dict[str, Any] = {}
    stats = {"total": 0, "known": 0, "verified_spans": 0, "failed_spans": 0, "unknown": 0}

    for dim_id, spec in specs.items():
        stats["total"] += 1
        entry = extracted_dims.get(dim_id)
        if not isinstance(entry, dict):
            verified[dim_id] = {"value": "unknown", "paragraph": None, "quote": "", "spanVerified": False}
            stats["unknown"] += 1
            continue
        val = entry.get("value", "unknown")
        pnum = entry.get("paragraph")
        quote = entry.get("quote")
        if quote is None:
            quote = ""
        if val == "unknown" or val is None:
            verified[dim_id] = {"value": "unknown", "paragraph": None, "quote": "", "spanVerified": True}
            stats["unknown"] += 1
            continue
        valid_val = (val == "not_applicable") or (
            isinstance(val, int) and not isinstance(val, bool) and 0 <= val <= spec["max"]
        )
        if not valid_val:
            verified[dim_id] = {
                "value": "unknown",
                "rawUnverifiedValue": val,
                "paragraph": pnum,
                "quote": quote if isinstance(quote, str) else str(quote),
                "spanVerified": False,
                "rejectedReason": f"invalid_value:{val}",
            }
            stats["failed_spans"] += 1
            continue
        stats["known"] += 1
        span_ok = False
        reject_reason = "unverified_raw_paragraph_span"
        if isinstance(pnum, int) and pnum in para_map and isinstance(quote, str):
            if not (SPAN_MIN_CHARS <= len(quote) <= SPAN_MAX_CHARS):
                reject_reason = f"quote_length_out_of_bounds:{len(quote)}"
            elif quote in para_map[pnum]:
                span_ok = True
        if span_ok:
            stats["verified_spans"] += 1
            verified[dim_id] = {"value": val, "paragraph": pnum, "quote": quote, "spanVerified": True}
        else:
            stats["failed_spans"] += 1
            verified[dim_id] = {
                "value": "unknown",
                "rawUnverifiedValue": val,
                "paragraph": pnum,
                "quote": quote if isinstance(quote, str) else str(quote),
                "spanVerified": False,
                "rejectedReason": reject_reason,
            }
    return verified, stats


def call_chat_stream(
    base_url: str,
    api_key: str,
    model: str,
    prompt: str,
    reasoning_effort: str | None = None,
    max_cost: float | None = 0.0,
) -> tuple[dict[str, Any], dict[str, Any], str]:
    url = base_url.rstrip("/")
    if not url.endswith("/chat/completions"):
        url = url + "/chat/completions"
    body: dict[str, Any] = {
        "model": model,
        "stream": True,
        "stream_options": {"include_usage": True},
        "messages": [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": prompt},
        ],
    }
    if reasoning_effort:
        body["reasoning_effort"] = reasoning_effort
    req = urllib.request.Request(
        url,
        data=json.dumps(body).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "User-Agent": "lean-echr/0.4.1",
        },
        method="POST",
    )
    usage: dict[str, Any] = {}
    chunks: list[str] = []
    deadline = time.time() + 240
    with urllib.request.urlopen(req, timeout=180) as resp:
        for raw_line in resp:
            if time.time() > deadline:
                raise TimeoutError("SSE stream total deadline exceeded")
            line = raw_line.decode("utf-8", "replace").strip()
            if not line.startswith("data:") or line == "data: [DONE]":
                continue
            try:
                obj = json.loads(line[5:])
            except json.JSONDecodeError:
                continue
            if obj.get("error"):
                raise RuntimeError(f"API stream error: {obj['error']}")
            if obj.get("usage"):
                usage = obj["usage"]
            choices = obj.get("choices") or []
            if choices:
                piece = (choices[0].get("delta") or {}).get("content")
                if piece:
                    chunks.append(piece)

    if max_cost is not None and "cost" in usage and usage["cost"] is not None:
        cost = float(usage["cost"])
        if cost > max_cost:
            raise RuntimeError(f"Fail-closed cost guard triggered: cost={cost} > max_cost={max_cost}")

    raw_text = "".join(chunks)
    cleaned = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw_text.strip(), flags=re.S)
    try:
        parsed = json.loads(cleaned)
    except json.JSONDecodeError:
        s = cleaned.find("{")
        e = cleaned.rfind("}")
        if s >= 0 and e > s:
            parsed = json.loads(cleaned[s : e + 1])
        else:
            raise
    return parsed, usage, raw_text


def cmd_extract(args: argparse.Namespace) -> int:
    prereg = json.loads(Path(args.prereg).read_text(encoding="utf-8"))
    fr = prereg["frozenRuntime"]
    assert hashlib.sha256(SYSTEM_PROMPT.encode("utf-8")).hexdigest() == fr["systemPromptSha256"], "System prompt drift!"
    assert hashlib.sha256(PROMPT_TEMPLATE.encode("utf-8")).hexdigest() == fr["userPromptTemplateSha256"], "Prompt template drift!"

    cutoff_ts = datetime.fromisoformat(fr["cutoffUtc"]).timestamp() if fr.get("cutoffUtc") else None
    if cutoff_ts is not None and time.time() >= cutoff_ts:
        print(f"ERROR: Cutoff elapsed ({fr['cutoffUtc']})", file=sys.stderr)
        return 1

    api_key = Path(args.api_key_file).read_text(encoding="utf-8").strip()
    model = args.model.strip()
    reasoning_effort = fr["reasoningEffort"]
    max_cost = fr["maxCostUsd"]

    blind_rows = [json.loads(l) for l in Path(args.blind_in).read_text(encoding="utf-8").splitlines() if l.strip()]
    if args.limit and args.limit > 0:
        blind_rows = blind_rows[: args.limit]

    done_ids: set[str] = set()
    if os.path.exists(args.out):
        for l in Path(args.out).read_text(encoding="utf-8").splitlines():
            if l.strip():
                done_ids.add(json.loads(l)["blindId"])

    # Optional byte-identical carry-over from frozen v3 pre-registration & extractions:
    # ONLY reused when hudocItemId + article + blindPacketSha256 + systemPromptSha256 +
    # userPromptTemplateSha256 + pass1PromptSha256 + pass2PromptSha256 ALL match 100% byte-for-byte!
    reused_count = 0
    if args.reuse_extractions and args.reuse_prereg:
        prev_prereg = json.loads(Path(args.reuse_prereg).read_text(encoding="utf-8"))
        prev_fr = prev_prereg["frozenRuntime"]
        if (
            prev_fr["systemPromptSha256"] == fr["systemPromptSha256"]
            and prev_fr["userPromptTemplateSha256"] == fr["userPromptTemplateSha256"]
            and prev_fr["spanMatchMode"] == fr["spanMatchMode"]
            and prev_fr["reasoningEffort"] == fr["reasoningEffort"]
        ):
            prev_by_bid = {c["blindId"]: c for c in prev_prereg["cases"]}
            prev_ext_by_key: dict[tuple[str, str, str], dict[str, Any]] = {}
            for l in Path(args.reuse_extractions).read_text(encoding="utf-8").splitlines():
                if not l.strip():
                    continue
                er = json.loads(l)
                pc = prev_by_bid.get(er["blindId"])
                if pc:
                    prev_ext_by_key[(pc["hudocItemId"], pc["article"], pc["blindPacketSha256"])] = er
            cur_by_bid = {c["blindId"]: c for c in prereg["cases"]}
            with open(args.out, "a", encoding="utf-8") as out_f:
                for rec in blind_rows:
                    bid = rec["blindId"]
                    if bid in done_ids:
                        continue
                    cc = cur_by_bid[bid]
                    key = (cc["hudocItemId"], cc["article"], cc["blindPacketSha256"])
                    prev_er = prev_ext_by_key.get(key)
                    if not prev_er:
                        continue
                    # Double-check exact pass1 & pass2 prompt hashes!
                    specs = DIM_SPECS[rec["article"]]
                    dim_lines = [f"- {k} (0..{v['max']}): {v['scale']}" for k, v in specs.items()]
                    facts_rendered = "\n\n".join(f"§ {p['num']}. {p['text']}" for p in rec["paragraphs"])
                    p1_sha = hashlib.sha256(PROMPT_TEMPLATE.format(article=rec["article"], dim_instructions="\n".join(dim_lines), facts_text=facts_rendered).encode("utf-8")).hexdigest()
                    p2_sha = hashlib.sha256(PROMPT_TEMPLATE.format(article=rec["article"], dim_instructions="\n".join(reversed(dim_lines)), facts_text=facts_rendered).encode("utf-8")).hexdigest()
                    if prev_er.get("pass1PromptSha256") == p1_sha and prev_er.get("pass2PromptSha256") == p2_sha:
                        carried = dict(prev_er)
                        carried["blindId"] = bid
                        carried["carriedFromBlindId"] = prev_er["blindId"]
                        prev_orig = prev_er.get("extractionOrigin")
                        carried["extractionOrigin"] = (
                            "reused_byte_identical_from_v3_3_45cc64f"
                            if prev_orig == "freshly_extracted_in_v3_3"
                            else (prev_orig or "reused_byte_identical_from_v3_3_45cc64f")
                        )
                        out_f.write(json.dumps(carried, ensure_ascii=False) + "\n")
                        done_ids.add(bid)
                        reused_count += 1
            print(f"Carried over {reused_count} byte-identical unchanged packets from frozen v3.")

    todo = [r for r in blind_rows if r["blindId"] not in done_ids]
    if not todo:
        print(f"OK: All {len(blind_rows)} packets already extracted (reused={reused_count}).")
        return 0
    print(f"Freshly extracting {len(todo)} changed/new packets after v3.1 pre-registration freeze...")

    def run_retry(prompt: str) -> tuple[dict[str, Any], dict[str, Any], int, str]:
        last_err: Exception | None = None
        for attempt in range(1, fr["maxAttemptsPerCall"] + 1):
            if cutoff_ts is not None and time.time() >= cutoff_ts:
                raise RuntimeError("Cutoff elapsed mid-run")
            try:
                parsed, usage, raw_txt = call_chat_stream(
                    args.base_url, api_key, model, prompt,
                    reasoning_effort=reasoning_effort, max_cost=max_cost,
                )
                return parsed, usage, attempt, raw_txt
            except Exception as exc:
                last_err = exc
                if "cost guard" in str(exc).lower() or "cutoff" in str(exc).lower():
                    raise
                time.sleep(min(25, 2 ** attempt))
        assert last_err is not None
        raise last_err

    def process_one(rec: dict[str, Any]) -> dict[str, Any]:
        bid = rec["blindId"]
        article = rec["article"]
        specs = DIM_SPECS[article]
        dim_lines = [f"- {k} (0..{v['max']}): {v['scale']}" for k, v in specs.items()]
        facts_rendered = "\n\n".join(f"§ {p['num']}. {p['text']}" for p in rec["paragraphs"])

        p1_prompt = PROMPT_TEMPLATE.format(article=article, dim_instructions="\n".join(dim_lines), facts_text=facts_rendered)
        p2_prompt = PROMPT_TEMPLATE.format(article=article, dim_instructions="\n".join(reversed(dim_lines)), facts_text=facts_rendered)

        p1_raw, u1, att1, rtxt1 = run_retry(p1_prompt)
        p2_raw, u2, att2, rtxt2 = run_retry(p2_prompt)

        p1_ver, p1_stats = verify_extraction_spans_raw_nostrip(article, p1_raw.get("dimensions", {}), rec["paragraphs"])
        p2_ver, p2_stats = verify_extraction_spans_raw_nostrip(article, p2_raw.get("dimensions", {}), rec["paragraphs"])

        consensus: dict[str, Any] = {}
        agree = 0
        agree_known = 0
        agree_unknown = 0
        for dim_id in specs:
            v1, v2 = p1_ver[dim_id]["value"], p2_ver[dim_id]["value"]
            if v1 == v2:
                agree += 1
                if v1 == "unknown":
                    agree_unknown += 1
                else:
                    agree_known += 1
                consensus[dim_id] = v1
            else:
                consensus[dim_id] = "unknown"

        return {
            "blindId": bid,
            "article": article,
            "modelLabel": "external-llm-extractor",
            "extractionOrigin": "freshly_extracted_in_v3_4",
            "reasoningEffort": reasoning_effort,
            "pass1PromptSha256": hashlib.sha256(p1_prompt.encode("utf-8")).hexdigest(),
            "pass2PromptSha256": hashlib.sha256(p2_prompt.encode("utf-8")).hexdigest(),
            "pass1Attempts": att1,
            "pass2Attempts": att2,
            "pass1RawSha256": hashlib.sha256(rtxt1.encode("utf-8")).hexdigest(),
            "pass2RawSha256": hashlib.sha256(rtxt2.encode("utf-8")).hexdigest(),
            "pass1": p1_ver,
            "pass2": p2_ver,
            "pass1Stats": p1_stats,
            "pass2Stats": p2_stats,
            "usage": {"pass1": u1, "pass2": u2},
            "agreementCount": agree,
            "agreementKnownCount": agree_known,
            "agreementUnknownCount": agree_unknown,
            "totalDimensions": len(specs),
            "consensusDimensions": consensus,
        }

    done_count = len(done_ids)
    total_count = len(blind_rows)
    failed: list[str] = []
    with open(args.out, "a", encoding="utf-8") as out_f:
        with ThreadPoolExecutor(max_workers=max(1, args.concurrency)) as pool:
            futs = {pool.submit(process_one, r): r["blindId"] for r in todo}
            for fut in as_completed(futs):
                bid = futs[fut]
                try:
                    res = fut.result()
                except Exception as exc:
                    if "cost guard" in str(exc).lower() or "cutoff" in str(exc).lower():
                        raise
                    failed.append(f"{bid}:{exc}")
                    print(f"[ERR] {bid}: {exc}", file=sys.stderr, flush=True)
                    continue
                out_f.write(json.dumps(res, ensure_ascii=False) + "\n")
                out_f.flush()
                done_count += 1
                if done_count % 25 == 0 or done_count == total_count:
                    p1s, p2s = res["pass1Stats"], res["pass2Stats"]
                    print(
                        f"[{done_count:04d}/{total_count}] {res['blindId']} ({res['article']}): "
                        f"agree={res['agreementCount']}/{res['totalDimensions']}, "
                        f"p1={p1s['verified_spans']}/{p1s['known']}, p2={p2s['verified_spans']}/{p2s['known']}",
                        flush=True,
                    )
    if failed:
        print(f"WARNING: {len(failed)} cases failed (re-run extract to resume): {failed[:10]}", file=sys.stderr)
        return 2
    print(f"OK: Extracted all {done_count}/{total_count} cases cleanly.")
    return 0


def build_extra_case_from_consensus(c: dict[str, Any], ext: dict[str, Any]) -> dict[str, Any] | None:
    art = c["article"]
    specs = DIM_SPECS[art]
    cons = ext["consensusDimensions"]
    holding = "applicant" if c["groundTruth"] == "violation" else "state"
    ratio: dict[str, Any] = {}
    counter: dict[str, Any] = {}
    for dim_id, sp in specs.items():
        val = cons.get(dim_id, "unknown")
        if not isinstance(val, int):
            return None
        pol = sp["polarity"]
        favors_holding = (holding == "applicant" and pol == "higher_favors_applicant") or (
            holding == "state" and pol == "higher_favors_state"
        )
        if favors_holding:
            ratio[dim_id] = val
        else:
            counter[dim_id] = val
    if not ratio:
        return None
    return {
        "caseId": c["blindId"],
        "hudocItemId": c["hudocItemId"],
        "caseName": c["blindId"],
        "article": art,
        "decisionDate": c["decisionDate"],
        "formation": c["formation"],
        "docKind": "judgment",
        "holding": holding,
        "margin": "moderate",
        "ratioFactors": ratio,
        "counterFactors": counter,
    }


def run_lean_batch_chunked(claims: list[dict[str, Any]], chunk_size: int = 100) -> dict[str, dict[str, Any]]:
    results: dict[str, dict[str, Any]] = {}
    for i in range(0, len(claims), chunk_size):
        chunk = claims[i : i + chunk_size]
        proc = subprocess.run(
            [str(LEAN_BIN), "verify", "--stdin"],
            input=json.dumps({"claims": chunk}),
            capture_output=True,
            text=True,
        )
        if proc.returncode not in (0, 2):
            raise RuntimeError(f"Lean verifier exited {proc.returncode}: {proc.stderr[:500]}")
        out = json.loads(proc.stdout)
        for r in out["results"]:
            results[r["claimId"]] = r
    return results


def summarize_mode(rows: list[dict[str, Any]], key_status: str, key_aligned: str) -> dict[str, Any]:
    def agg(sub: list[dict[str, Any]]) -> dict[str, Any]:
        counts = Counter(r[key_status] for r in sub)
        constrained = [r for r in sub if r[key_aligned] is not None]
        c_tot = len(constrained)
        c_ok = sum(1 for r in constrained if r[key_aligned] is True)
        triv_viol_ok = sum(1 for r in constrained if r["groundTruth"] == "violation")
        base_nv_rate = (sum(1 for r in sub if r["groundTruth"] == "no_violation") / len(sub)) if sub else 0.0
        app_tot = sum(1 for r in sub if r[key_status] == "constrained_applicant")
        app_ok = sum(1 for r in sub if r[key_status] == "constrained_applicant" and r[key_aligned] is True)
        st_tot = sum(1 for r in sub if r[key_status] == "constrained_state")
        st_ok = sum(1 for r in sub if r[key_status] == "constrained_state" and r[key_aligned] is True)
        st_rate = (st_ok / st_tot) if st_tot else None
        return {
            "n": len(sub),
            "statusCounts": dict(counts),
            "coverage": round(c_tot / len(sub), 4) if sub else 0.0,
            "constrainedTotal": c_tot,
            "constrainedCorrect": c_ok,
            "precision": round(c_ok / c_tot, 4) if c_tot else None,
            "precisionWilson95CI": wilson_ci(c_ok, c_tot),
            "alwaysViolationBaselineOnConstrained": {
                "correct": triv_viol_ok,
                "total": c_tot,
                "rate": round(triv_viol_ok / c_tot, 4) if c_tot else None,
                "deltaPrecisionVsAlwaysViolation": round((c_ok - triv_viol_ok) / c_tot, 4) if c_tot else None,
            },
            "applicantConstrainedPrecision": f"{app_ok}/{app_tot}" if app_tot else "0/0",
            "applicantConstrainedRate": round(app_ok / app_tot, 4) if app_tot else None,
            "applicantConstrainedWilson95CI": wilson_ci(app_ok, app_tot),
            "stateConstrainedPrecision": f"{st_ok}/{st_tot}" if st_tot else "0/0",
            "stateConstrainedRate": round(st_rate, 4) if st_rate is not None else None,
            "stateConstrainedWilson95CI": wilson_ci(st_ok, st_tot),
            "stateNonViolationLiftVsBaseRate": round(st_rate / base_nv_rate, 2) if (st_rate is not None and base_nv_rate > 0) else None,
        }

    return {
        "overall": agg(rows),
        "byArticle": {
            art: agg([r for r in rows if r["article"] == art])
            for art in ("Art.10", "Art.5§3-remand")
        },
    }


def cmd_evaluate(args: argparse.Namespace) -> int:
    prereg = json.loads(Path(args.prereg).read_text(encoding="utf-8"))
    ext_rows = [json.loads(l) for l in Path(args.extractions).read_text(encoding="utf-8").splitlines() if l.strip()]
    ext_by_blind = {r["blindId"]: r for r in ext_rows}
    ordered = [(c, ext_by_blind[c["blindId"]]) for c in prereg["cases"] if c["blindId"] in ext_by_blind]

    claims_a = [
        {
            "claimId": c["blindId"],
            "kind": "precedent_constraint",
            "assertedConclusion": "none",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": ext["consensusDimensions"],
        }
        for c, ext in ordered
    ]
    lean_a = run_lean_batch_chunked(claims_a, chunk_size=100)

    all_extra_pool = [
        ec for c, ext in ordered
        if (ec := build_extra_case_from_consensus(c, ext)) is not None
    ]
    claims_b = [
        {
            "claimId": c["blindId"],
            "kind": "precedent_constraint",
            "assertedConclusion": "none",
            "article": c["article"],
            "queryDate": c["decisionDate"],
            "dimensions": ext["consensusDimensions"],
            "extraCases": [
                ec for ec in all_extra_pool
                if ec["caseId"] != c["blindId"] and ec["article"] == c["article"] and ec["decisionDate"] < c["decisionDate"]
            ],
        }
        for c, ext in ordered
    ]
    lean_b = run_lean_batch_chunked(claims_b, chunk_size=40)

    sens_claims = []
    sens_map: list[tuple[str, str, int]] = []
    for c, ext in ordered:
        bid = c["blindId"]
        if lean_a[bid]["precedentStatus"] != "unconstrained":
            continue
        cons = ext["consensusDimensions"]
        specs = DIM_SPECS[c["article"]]
        for dim_id, sp in specs.items():
            if cons.get(dim_id) == "unknown":
                for lvl in (0, sp["max"]):
                    mod_dims = dict(cons)
                    mod_dims[dim_id] = lvl
                    cid = f"{bid}__{dim_id}__{lvl}"
                    sens_claims.append({
                        "claimId": cid,
                        "kind": "precedent_constraint",
                        "assertedConclusion": "none",
                        "article": c["article"],
                        "queryDate": c["decisionDate"],
                        "dimensions": mod_dims,
                    })
                    sens_map.append((bid, dim_id, lvl))
    lean_sens = run_lean_batch_chunked(sens_claims, chunk_size=200) if sens_claims else {}
    fragile_cases: dict[str, list[str]] = {}
    for bid, dim_id, lvl in sens_map:
        st = lean_sens[f"{bid}__{dim_id}__{lvl}"]["precedentStatus"]
        if st != "unconstrained":
            fragile_cases.setdefault(bid, []).append(f"{dim_id}={lvl}->{st}")

    p1_v = sum(ext["pass1Stats"]["verified_spans"] for _, ext in ordered)
    p1_k = sum(ext["pass1Stats"]["known"] for _, ext in ordered)
    p2_v = sum(ext["pass2Stats"]["verified_spans"] for _, ext in ordered)
    p2_k = sum(ext["pass2Stats"]["known"] for _, ext in ordered)
    tot_agree = sum(ext["agreementCount"] for _, ext in ordered)
    tot_agree_known = sum(ext.get("agreementKnownCount", 0) for _, ext in ordered)
    tot_agree_unknown = sum(ext.get("agreementUnknownCount", 0) for _, ext in ordered)
    tot_dims = sum(ext["totalDimensions"] for _, ext in ordered)

    cost_present = 0
    cost_absent = 0
    cost_sum = 0.0
    total_attempts = 0
    for _, ext in ordered:
        total_attempts += int(ext.get("pass1Attempts", 1)) + int(ext.get("pass2Attempts", 1))
        for pk in ("pass1", "pass2"):
            u = (ext.get("usage") or {}).get(pk) or {}
            if "cost" in u and u["cost"] is not None:
                cost_present += 1
                cost_sum += float(u["cost"])
            else:
                cost_absent += 1

    def base_rate_block(sub: list[tuple[dict[str, Any], dict[str, Any]]]) -> dict[str, Any]:
        nv = sum(1 for c, _ in sub if c["groundTruth"] == "no_violation")
        v = sum(1 for c, _ in sub if c["groundTruth"] == "violation")
        n = len(sub)
        return {
            "n": n,
            "violation": v,
            "violationRate": round(v / n, 4) if n else None,
            "noViolation": nv,
            "noViolationRate": round(nv / n, 4) if n else None,
        }

    case_reports = []
    for c, ext in ordered:
        bid = c["blindId"]
        ra = lean_a[bid]
        rb = lean_b[bid]

        def check_align(pstat: str) -> bool | None:
            if pstat == "constrained_applicant":
                return c["groundTruth"] == "violation"
            if pstat == "constrained_state":
                return c["groundTruth"] == "no_violation"
            return None

        case_reports.append({
            "blindId": bid,
            "hudocItemId": c["hudocItemId"],
            "article": c["article"],
            "formation": c["formation"],
            "decisionDate": c["decisionDate"],
            "respondent": c["respondent"],
            "groundTruth": c["groundTruth"],
            "consensusDimensions": ext["consensusDimensions"],
            "passAgreement": f"{ext['agreementCount']}/{ext['totalDimensions']}",
            "modeA_status": ra["precedentStatus"],
            "modeA_supportingApplicant": ra["supportingApplicant"],
            "modeA_supportingState": ra["supportingState"],
            "modeA_aligned": check_align(ra["precedentStatus"]),
            "modeB_status": rb["precedentStatus"],
            "modeB_supportingApplicant": rb["supportingApplicant"],
            "modeB_supportingState": rb["supportingState"],
            "modeB_aligned": check_align(rb["precedentStatus"]),
            "singleUnknownSensitivityCount": len(fragile_cases.get(bid, [])),
        })

    origin_counts = Counter(ext.get("extractionOrigin", "freshly_extracted_in_v3_4") for _, ext in ordered)
    summary = {
        "schemaVersion": "0.4.1-track1b-scale-v3.4-eval",
        "supersedes": prereg["supersedes"],
        "evaluatedCases": len(ordered),
        "extractionOriginSummary": dict(origin_counts),
        "stratification": prereg["stratification"],
        "frozenRuntime": prereg["frozenRuntime"],
        "blindingAudit": prereg["blindingAudit"],
        "baseRates": {
            "overall": base_rate_block(ordered),
            "byArticle": {
                art: base_rate_block([x for x in ordered if x[0]["article"] == art])
                for art in ("Art.10", "Art.5§3-remand")
            },
        },
        "groundingMetrics": {
            "spanMatchMode": "raw_byte_exact_zero_strip",
            "spanNote": (
                "No whitespace stripping or normalization is performed before checking whether "
                "the exact quote substring (15..220 chars) occurs verbatim inside the cited paragraph. "
                "Full untruncated rejected quotes are preserved in the local extraction log."
            ),
            "pass1RawSpanVerified": p1_v,
            "pass1KnownTotal": p1_k,
            "pass1RawSpanRate": round(p1_v / p1_k, 4) if p1_k else None,
            "pass2RawSpanVerified": p2_v,
            "pass2KnownTotal": p2_k,
            "pass2RawSpanRate": round(p2_v / p2_k, 4) if p2_k else None,
            "dualPassExactAgreement": f"{tot_agree}/{tot_dims}",
            "dualPassExactAgreementRate": round(tot_agree / tot_dims, 4) if tot_dims else None,
            "dualPassAgreementBreakdown": {
                "mutuallyKnownAgreed": tot_agree_known,
                "mutuallyUnknownAgreed": tot_agree_unknown,
                "disagreedCollapsedToUnknown": tot_dims - tot_agree,
                "totalDimensionSlots": tot_dims,
            },
        },
        "costAccounting": {
            "completedPasses": cost_present + cost_absent,
            "totalApiAttempts": total_attempts,
            "retriedCalls": total_attempts - (cost_present + cost_absent),
            "costFieldPresentPasses": cost_present,
            "costFieldAbsentPasses": cost_absent,
            "reportedCostUsdSum": round(cost_sum, 6) if cost_present > 0 else None,
            "costBasis": (
                "verified_from_provider_usage_cost"
                if cost_absent == 0
                else "provider_usage_cost_unreported"
            ),
        },
        "modeA_seedBase22": summarize_mode(case_reports, "modeA_status", "modeA_aligned"),
        "modeB_chronologicalLFO": {
            "eligibleCompleteExtractedPoolSize": len(all_extra_pool),
            **summarize_mode(case_reports, "modeB_status", "modeB_aligned"),
        },
        "singleUnknownSensitivitySummary": {
            "unconstrainedCasesFlippingOnSingleUnknown": len(fragile_cases),
            "byArticle": {
                art: sum(1 for r in case_reports if r["article"] == art and r["singleUnknownSensitivityCount"] > 0)
                for art in ("Art.10", "Art.5§3-remand")
            },
        },
        "cases": case_reports,
    }
    Path(args.out).write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "cases"}, indent=2, ensure_ascii=False))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare")
    p_prep.add_argument("--corpus-dir", required=True)
    p_prep.add_argument("--blind-out", required=True)
    p_prep.add_argument("--prereg-out", required=True)
    p_prep.add_argument("--max-cases", type=int, default=0)
    p_prep.add_argument("--seed", type=int, default=202612135)
    p_prep.add_argument("--reasoning-effort", default="high")
    p_prep.add_argument("--cutoff-utc", default="2026-12-15T23:00:00+00:00")

    p_ext = sub.add_parser("extract")
    p_ext.add_argument("--prereg", required=True)
    p_ext.add_argument("--blind-in", required=True)
    p_ext.add_argument("--out", required=True)
    p_ext.add_argument("--api-key-file", required=True)
    p_ext.add_argument("--base-url", required=True)
    p_ext.add_argument("--model", required=True)
    p_ext.add_argument("--concurrency", type=int, default=20)
    p_ext.add_argument("--limit", type=int, default=0)
    p_ext.add_argument("--reuse-extractions", default="")
    p_ext.add_argument("--reuse-prereg", default="")

    p_eval = sub.add_parser("evaluate")
    p_eval.add_argument("--prereg", required=True)
    p_eval.add_argument("--extractions", required=True)
    p_eval.add_argument("--out", required=True)

    args = ap.parse_args()
    if args.cmd == "prepare":
        return cmd_prepare(args)
    if args.cmd == "extract":
        return cmd_extract(args)
    if args.cmd == "evaluate":
        return cmd_evaluate(args)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
