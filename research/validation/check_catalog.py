#!/usr/bin/env python3
"""Prüft die mathematische Wissenskarte.

Die Wissenskarte besteht aus zwei Teilen, die sich gegenseitig prüfen:

* `research/knowledge/catalog.yaml` — die maschinenlesbare Fassung. Jeder
  Eintrag nennt Art, Gültigkeitsbereich, Annahmen, Abhängigkeiten und die
  Bedeutung für NERVA.
* `research/KNOWLEDGE_MAP.md` — die menschlich lesbare Fassung.

Dieses Skript prüft:

1. jeder zitierte Lean-Name ist in Lean auflösbar,
2. jede Annahme, jedes Ziel, jede Erkenntnis und jeder Mechanismus existiert,
3. jede Abhängigkeit zeigt auf einen existierenden Katalogeintrag,
4. alle sechs Ebenen und alle neun Kategorien sind belegt,
5. die Hilfssatz-Rechnung stimmt mit den Lean-Quellen überein,
6. Karte und Katalog nennen genau dieselben Einträge.

Aufruf (aus `NERVA_lean/`):

    python3 research/validation/check_catalog.py

Rückgabewert 0 = alles in Ordnung, 1 = mindestens ein Fehler.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]          # NERVA_lean/
RESEARCH = ROOT / "research"
CATALOG = RESEARCH / "knowledge" / "catalog.yaml"
MAP = RESEARCH / "KNOWLEDGE_MAP.md"

VALID_CATEGORIES = {"DEF", "ASM", "LAW", "NEC", "SUF", "IMP", "HYP", "MEC", "LEM"}
KM_ID = re.compile(r"\bKM-\d{3,}\b")
UNKNOWN = re.compile(r"Unknown identifier `([^`]+)`")


# ---------------------------------------------------------------------------
# Die im Dokumentationsbereich bekannten Kennungen
# ---------------------------------------------------------------------------

def known_ids(pattern: str, directory: Path) -> set[str]:
    """Alle `F-##` / `M-#` / `A#`-Kennungen, die in einem Ordner vorkommen."""
    found: set[str] = set()
    rx = re.compile(pattern)
    for path in directory.rglob("*.md"):
        found.update(rx.findall(path.read_text(encoding="utf-8")))
    return found


# ---------------------------------------------------------------------------
# Lean-Namen auflösen
# ---------------------------------------------------------------------------

def module_namespaces() -> dict[str, str]:
    """Modul -> Namespace, für die modulequalifizierte Kurzformen."""
    return {
        "Research.Model.TwoAssociation": "Research.Tam",
        "Research.Model.SoftLanding": "Research.Tam",
        "Research.Model.Sequential": "Research.Tam",
        "Research.Model.Horizon": "Research.Tam",
        "Research.Model.Coupling": "Research.Tam",
    }


def candidates(name: str) -> list[str]:
    """Alle möglichen Lean-Schreibweisen eines zitierten Namens."""
    parts = name.split(".")
    out = [name]
    if parts[0] in ("Research", "NERVA"):
        out.append(f"{parts[0]}.{parts[-1]}")
        for namespace in dict.fromkeys(module_namespaces().values()):
            out.append(f"{namespace}.{parts[-1]}")
    else:
        out.append(f"Research.{name}")
        out.append(f"NERVA.{name}")
        for namespace in dict.fromkeys(module_namespaces().values()):
            out.append(f"{namespace}.{name}")
    return list(dict.fromkeys(out))


def resolve(names: list[str]) -> set[str]:
    """Die Teilmenge der Namen, die Lean auflösen kann."""
    if not names:
        return set()
    source = "import Research\nimport NERVA\n"
    for candidate in names:
        source += f"#check @{candidate}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as handle:
        handle.write(source)
        lean_file = handle.name
    result = subprocess.run(
        ["lake", "env", "lean", "-DmaxErrors=10000", lean_file],
        cwd=ROOT, capture_output=True, text=True,
    )
    output = result.stdout + result.stderr
    if "maximum number of errors" in output:
        print("ABBRUCH: Lean hat die Fehlermeldung abgeschnitten.", file=sys.stderr)
        sys.exit(1)
    unknown = set(UNKNOWN.findall(output))
    return {n for n in names if n not in unknown}


# ---------------------------------------------------------------------------
# Der generierte Teil der Karte
# ---------------------------------------------------------------------------

def check_generated_section() -> bool:
    """Prüft, ob der generierte Teil der Karte dem Katalog entspricht.

    Der generierte Teil wird aus `research/knowledge/render_map.py` bezogen; das
    Skript wird hier direkt aufgerufen, damit die Prüfung dieselbe Quelle
    benutzt wie die Erzeugung.
    """
    script = RESEARCH / "knowledge" / "render_map.py"
    if not script.exists():
        print(f"ABBRUCH: {script} fehlt.", file=sys.stderr)
        sys.exit(1)
    result = subprocess.run(
        [sys.executable, str(script), "--check"],
        cwd=ROOT, capture_output=True, text=True,
    )
    if result.returncode != 0:
        print(result.stdout + result.stderr, file=sys.stderr, end="")
    return result.returncode == 0


# ---------------------------------------------------------------------------
# Die Hilfssatz-Rechnung gegen die Lean-Quellen prüfen
# ---------------------------------------------------------------------------

def count_theorems() -> dict[str, list[str]]:
    """Je Modul alle Theorem-/Lemma-Namen (vollständig qualifiziert)."""
    root = RESEARCH / "lean" / "Research"
    modules: dict[str, list[str]] = {}
    for path in sorted(root.rglob("*.lean")):
        if path.name == "Research.lean":
            continue
        rel = path.relative_to(RESEARCH / "lean").with_suffix("")
        parts = list(rel.parts)
        if parts and parts[-1] == "Research":
            parts.pop()
        module = ".".join(parts)
        names: list[str] = []
        # A file path need not be its namespace. Sections end like namespaces
        # but do not change the qualified name of a declaration.
        scope: list[str] = [""]
        for line in path.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            match = re.match(r"^namespace\s+([\w.']+)", stripped)
            if match:
                scope.append((scope[-1] + "." + match.group(1)).lstrip("."))
                continue
            if re.match(r"^(?:(?:noncomputable|public)\s+)?section(?:\s|$)", stripped):
                scope.append(scope[-1])
                continue
            if stripped == "end" or stripped.startswith("end "):
                if len(scope) > 1:
                    scope.pop()
                continue
            match = re.match(r"^(theorem|lemma)\s+([\w.']+)", stripped)
            if match:
                names.append((scope[-1] + "." + match.group(2)).lstrip("."))
        modules[module] = names
    return modules


# ---------------------------------------------------------------------------
# Hauptprüfung
# ---------------------------------------------------------------------------

def main() -> int:
    errors: list[str] = []

    catalog = yaml.safe_load(CATALOG.read_text(encoding="utf-8"))
    entries = catalog["entries"]
    meta = catalog["meta"]

    # 1. IDs eindeutig
    ids: list[str] = [e["id"] for e in entries]
    for km_id in sorted({i for i in ids if ids.count(i) > 1}):
        errors.append(f"doppelte Kennung: {km_id}")

    id_set = set(ids)

    # 2. Felder und Wertebereiche
    for entry in entries:
        km_id = entry.get("id", "?")
        level = entry.get("level")
        category = entry.get("category")
        if level not in (1, 2, 3, 4, 5, 6):
            errors.append(f"{km_id}: unbekannte Ebene {level!r}")
        if category not in VALID_CATEGORIES:
            errors.append(f"{km_id}: unbekannte Kategorie {category!r}")
        for field in ("title", "claim", "scope", "nerva", "status"):
            if not entry.get(field):
                errors.append(f"{km_id}: Feld {field!r} fehlt oder ist leer")
        if entry.get("status") not in ("proved", "open", "refuted"):
            errors.append(f"{km_id}: unbekannter Status {entry.get('status')!r}")

    # 3. Ebenen und Kategorien belegt
    for level in range(1, 7):
        if not any(e["level"] == level for e in entries):
            errors.append(f"Ebene {level} ist leer")
    used = {e["category"] for e in entries}
    for category in sorted(VALID_CATEGORIES - used):
        # LEM wird bewusst nicht einzeln geführt, sondern gezählt.
        if category != "LEM":
            errors.append(f"Kategorie {category} kommt nicht vor")

    # 4. Annahmen, Ziele, Erkenntnisse, Mechanismen
    assumption_ids = known_ids(r"\bA[1-9]\b", RESEARCH / "assumptions")
    finding_ids = known_ids(r"\bF-\d{1,2}\b", RESEARCH / "findings")
    mechanism_ids = known_ids(r"\bM-\d{1,2}\b", RESEARCH / "mechanisms")
    goal_ids = set(re.findall(
        r"^\| (G\d+) \|", (RESEARCH / "GOALS.md").read_text(encoding="utf-8"), re.MULTILINE
    ))
    if goal_ids != {f"G{i}" for i in range(21)}:
        errors.append("GOALS.md: Die Übersicht muss G0 bis G20 enthalten.")

    for entry in entries:
        km_id = entry["id"]
        for assumption in entry.get("assumptions", []):
            if assumption not in assumption_ids:
                errors.append(f"{km_id}: unbekannte Annahme {assumption!r}")
        for goal in entry.get("goals", []):
            if goal not in goal_ids:
                errors.append(f"{km_id}: unbekanntes Ziel {goal!r}")
        finding = entry.get("finding")
        if finding and finding not in finding_ids:
            errors.append(f"{km_id}: unbekannte Erkenntnis {finding!r}")
        mechanism = entry.get("mechanism")
        if mechanism and mechanism not in mechanism_ids:
            errors.append(f"{km_id}: unbekannter Mechanismus {mechanism!r}")
        for dependency in entry.get("depends_on", []):
            if dependency not in id_set:
                errors.append(f"{km_id}: Abhängigkeit {dependency!r} existiert nicht")

    # 4b. Auch die im Fließtext genannten Kennungen müssen existieren
    for entry in entries:
        for field in ("title", "claim", "scope", "nerva"):
            for referenced in KM_ID.findall(str(entry.get(field, ""))):
                if referenced not in id_set:
                    errors.append(
                        f"{entry['id']}: Verweis {referenced} im Feld {field!r} existiert nicht"
                    )

    # 5. Alle Erkenntnisse und Mechanismen sind erfasst
    catalogued_findings = {e["finding"] for e in entries if e.get("finding")}
    for finding in sorted(finding_ids):
        if finding not in catalogued_findings:
            errors.append(f"Erkenntnis {finding} fehlt im Katalog")
    catalogued_mechanisms = {e["mechanism"] for e in entries if e.get("mechanism")}
    for mechanism in sorted(mechanism_ids):
        if mechanism not in catalogued_mechanisms:
            errors.append(f"Mechanismus {mechanism} fehlt im Katalog")

    # 6. Die Hilfssatz-Rechnung stimmt mit den Lean-Quellen überein
    lean_names = sorted({e["lean"] for e in entries if e.get("lean")})
    # Older entries such as NERVALink.decayFactor_half omit the Research
    # prefix. A shared final component never establishes a citation.
    cited_names = set(lean_names) | {"Research." + n for n in lean_names}
    modules = count_theorems()
    actual: dict[str, tuple[int, int, int]] = {}
    for module, names in modules.items():
        cited = [n for n in names if n in cited_names]
        actual[module] = (len(names), len(cited), len(names) - len(cited))
    for row in catalog.get("lemma_accounting", []):
        module = row["module"]
        if module not in actual:
            errors.append(f"lemma_accounting: unbekanntes Modul {module!r}")
            continue
        theorems, cited, helper = actual[module]
        if (row["theorems"], row["cited"], row["helper"]) != (theorems, cited, helper):
            errors.append(
                f"lemma_accounting {module}: dokumentiert "
                f"({row['theorems']}, {row['cited']}, {row['helper']}), "
                f"tatsächlich ({theorems}, {cited}, {helper})"
            )
    total_theorems = sum(v[0] for v in actual.values())
    total_cited = sum(v[1] for v in actual.values())
    if meta.get("research_theorems") != total_theorems:
        errors.append(
            f"meta.research_theorems: dokumentiert {meta.get('research_theorems')}, "
            f"tatsächlich {total_theorems}"
        )
    if meta.get("theorem_total") != total_theorems + meta.get("library_theorems", 0):
        errors.append("meta.theorem_total stimmt nicht mit der Summe überein")

    # 7. Karte und Katalog nennen dieselben Einträge
    if not MAP.exists():
        errors.append(f"{MAP.name} fehlt")
        map_ids: set[str] = set()
    else:
        map_text = MAP.read_text(encoding="utf-8")
        map_ids = set(KM_ID.findall(map_text))
        for km_id in sorted(map_ids - id_set):
            errors.append(f"{MAP.name}: unbekannte Kennung {km_id}")
        for km_id in sorted(id_set - map_ids):
            errors.append(f"{km_id}: steht nicht in {MAP.name}")

    # 8. Lean-Namen auflösen
    check_names = sorted({c for name in lean_names for c in candidates(name)})
    resolved = resolve(check_names)
    # Ein Zitat gilt als aufgelöst, wenn *mindestens eine* seiner
    # Schreibweisen von Lean nicht als unbekannt gemeldet wurde.
    unresolved = sorted(
        name for name in lean_names
        if not any(c in resolved for c in candidates(name))
    )
    for name in unresolved:
        errors.append(f"Lean-Name nicht auflösbar: {name}")

    # 9. Der generierte Teil der Karte ist aktuell
    if not check_generated_section():
        errors.append(
            "KNOWLEDGE_MAP.md: der generierte Teil weicht vom Katalog ab "
            "(python3 research/knowledge/render_map.py)"
        )

    # -------------------------------------------------------------------------
    # Bericht
    # -------------------------------------------------------------------------
    levels = catalog["levels"]
    print("Die mathematische Wissenskarte von NERVA")
    print()
    print("Ebene                                    Einträge")
    print("-" * 56)
    for level in range(1, 7):
        count = sum(1 for e in entries if e["level"] == level)
        print(f"{level}  {levels[level]['name']:<36s} {count:5d}")
    print("-" * 56)
    print(f"{'Summe':<39s} {len(entries):5d}")
    print()
    print("Kategorie                                 Einträge")
    print("-" * 56)
    for category in ["DEF", "ASM", "LAW", "NEC", "SUF", "IMP", "MEC", "HYP"]:
        count = sum(1 for e in entries if e["category"] == category)
        print(f"{category:<40s} {count:5d}")
    print(f"{'LEM (nicht einzeln geführt, gezählt)':<40s} "
          f"{sum(v[2] for v in actual.values()):5d}")
    print("-" * 56)
    print()
    print(f"Sätze im Forschungsbereich:   {total_theorems:4d}")
    print(f"  davon in der Karte zitiert:  {total_cited:4d}")
    print(f"  davon Hilfssätze (LEM):      {sum(v[2] for v in actual.values()):4d}")
    print(f"Erkenntnisse (F-##):           {len(catalogued_findings):4d}")
    print(f"Mechanismen (M-#):            {len(catalogued_mechanisms):4d}")
    print(f"Lean-Namen aufgelöst:         {len(lean_names) - len(unresolved):4d}"
          f" / {len(lean_names)}")

    if errors:
        print()
        print("FEHLER:", file=sys.stderr)
        for message in errors:
            print(f"  {message}", file=sys.stderr)
        return 1

    print()
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
