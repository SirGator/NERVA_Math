#!/usr/bin/env python3
"""Erzeugt den generierten Teil der mathematischen Wissenskarte.

Der Katalog `catalog.yaml` ist die Quelle der Wahrheit. Der Abschnitt 5 der
`../KNOWLEDGE_MAP.md` — die Auflistung aller Einträge je Ebene — ist daraus
abgeleitet und wird von diesem Skript erzeugt. Die übrigen Abschnitte der Karte
sind handgeschrieben und stehen *außerhalb* der Markierungen.

Aufruf (aus `NERVA_lean/`):

    python3 research/knowledge/render_map.py          # Datei neu erzeugen
    python3 research/knowledge/render_map.py --check  # nur prüfen, nichts schreiben

Rückgabewert 0 = die Karte ist aktuell, 1 = sie weicht ab (bei `--check`).
"""
from __future__ import annotations

import sys
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
CATALOG = HERE / "catalog.yaml"
MAP = HERE.parent / "KNOWLEDGE_MAP.md"

BEGIN = "<!-- BEGIN: generierter Teil — nicht von Hand bearbeiten -->"
END = "<!-- END: generierter Teil -->"

GOALS = {
    "G0": "G0 Stabilität",
    "G1": "G1 Repräsentation",
    "G2": "G2 Gedächtnis",
    "G3": "G3 Assoziation",
    "G4": "G4 Vorhersage",
    "G5": "G5 kontinuierliches Lernen",
    "G6": "G6 Generalisierung",
    "G7": "G7 Rekombination",
    "G8": "G8 Selektives Arbeitsgedächtnis",
    "G9": "G9 Lernstabilität bei korrigierbarem Wissen",
    "G10": "G10 Hierarchische Repräsentationen",
    "G11": "G11 Abstraktion und Konzeptbildung",
    "G12": "G12 Kausaler Wissenserwerb",
    "G13": "G13 Selektive Aufmerksamkeit",
    "G14": "G14 Intrinsische Exploration",
    "G15": "G15 Zielbildung",
    "G16": "G16 Mehrstufige Handlungsplanung",
    "G17": "G17 Logische Rekombination",
    "G18": "G18 Selbstständige Fehlerkorrektur",
    "G19": "G19 Erkennen eigener Wissenslücken",
    "G20": "G20 Funktionale Selbstorganisation",
}

ASSUMPTIONS = {
    "A1": "A1 zulässige Parameter",
    "A2": "A2 Spur überlebt Depressionsschwelle",
    "A3": "A3 Erreichbarkeit umfasst alle Reizfolgen",
    "A4": "A4 endliche Meßbarkeit",
    "A5": "A5 getrennte Kanäle",
    "A6": "A6 Lokalität",
    "A7": "A7 positive Zeitkonstante",
    "A8": "A8 keine externe Bewertung",
    "A9": "A9 positive Depressionsschwelle",
}

STATUS = {"proved": "bewiesen", "open": "offen", "refuted": "widerlegt"}


def one_line(text: object) -> str:
    """Mehrzeiligen Text auf eine Zeile bringen."""
    return " ".join(str(text).split())


def render_list(items: list[str], mapper: dict[str, str] | None = None) -> str:
    if not items:
        return "—"
    if mapper:
        return ", ".join(mapper.get(item, item) for item in items)
    return ", ".join(f"`{item}`" for item in items)


def render(catalog: dict) -> str:
    entries = catalog["entries"]
    levels = catalog["levels"]
    out: list[str] = []

    for level in range(1, 7):
        meta = levels[level]
        out.append(f"### 5.{level} {meta['name']}")
        out.append("")
        out.append(f"*{meta['question']}*")
        out.append("")
        if meta.get("modules"):
            out.append("**Lean-Module:** " + ", ".join(f"`{m}`" for m in meta["modules"]))
        else:
            out.append(
                "**Lean-Module:** — (diese Ebene ist dokumentarisch; die zugehörigen "
                "Aussagen stehen in den Ebenen 1–4)"
            )
        out.append("")
        if meta.get("sources"):
            out.append("**Quellen:** " + ", ".join(f"`{s}`" for s in meta["sources"]))
            out.append("")

        for entry in entries:
            if entry["level"] != level:
                continue
            out.append(f"**{entry['id']} · {entry['category']} · {entry['title']}**")
            out.append("")
            out.append("> " + one_line(entry["claim"]))
            out.append("")

            bits: list[str] = []
            if entry.get("lean"):
                bits.append(f"*Lean:* `{entry['lean']}`")
            bits.append(f"*Geltung:* {one_line(entry['scope'])}")
            bits.append(f"*Annahmen:* {render_list(entry.get('assumptions', []), ASSUMPTIONS)}")
            bits.append(f"*Ziele:* {render_list(entry.get('goals', []), GOALS)}")
            dependencies = entry.get("depends_on", [])
            bits.append(f"*Hängt ab von:* {', '.join(dependencies) if dependencies else '—'}")
            if entry.get("finding"):
                bits.append(f"*Erkenntnis:* `{entry['finding']}`")
            if entry.get("mechanism"):
                bits.append(f"*Mechanismus:* `{entry['mechanism']}`")
            if entry.get("support"):
                bits.append(f"*Träger:* {entry['support']} Hilfssätze")
            bits.append(f"*Status:* {STATUS.get(entry['status'], entry['status'])}")
            out.append(" · ".join(bits))
            out.append("")
            out.append(f"*NERVA:* {one_line(entry['nerva'])}")
            out.append("")

    return "\n".join(out).rstrip("\n")


def main() -> int:
    check_only = "--check" in sys.argv[1:]
    catalog = yaml.safe_load(CATALOG.read_text(encoding="utf-8"))
    generated = render(catalog)
    text = MAP.read_text(encoding="utf-8")

    start = text.find(BEGIN)
    end = text.find(END)
    if start < 0 or end < 0:
        print(f"{MAP.name}: Markierungen fehlen.", file=sys.stderr)
        return 1

    head = text[: start + len(BEGIN)]
    tail = text[end:]
    updated = f"{head}\n\n{generated}\n\n{tail}"

    if check_only:
        if updated != text:
            print(
                f"{MAP.name}: der generierte Teil weicht vom Katalog ab.\n"
                "  Bitte ausführen:  python3 research/knowledge/render_map.py",
                file=sys.stderr,
            )
            return 1
        print(f"{MAP.name}: der generierte Teil ist aktuell.")
        return 0

    MAP.write_text(updated, encoding="utf-8")
    print(f"{MAP.name}: der generierte Teil wurde neu erzeugt.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
