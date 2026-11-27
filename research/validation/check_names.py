#!/usr/bin/env python3
"""Prueft, dass jeder im Forschungsbereich dokumentierte Lean-Name aufloesbar ist.

Der Forschungsbereich verlangt (SPEC §9, §11), dass Beweise und Erkenntnisse
eindeutig verknuepft sind. Ein Zitat, das auf keinen Lean-Satz zeigt, ist ein
toter Verweis. Dieses Skript sammelt alle Lean-Namen aus den
Markdown-Dateien des Forschungsbereichs und laesst sie von Lean aufloesen.

Aufruf (aus `NERVA_lean/`):

    python3 research/validation/check_names.py

Rueckgabewert 0 = alle Namen aufloesbar, 1 = mindestens ein Name unauflösbar.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]          # NERVA_lean/
RESEARCH = ROOT / "research"

# ---------------------------------------------------------------------------
# Ausnahmen: Namen, die *nicht* aufloesbar sein muessen.
#
# Jede Ausnahme wird begruendet, damit sie nicht zur bequemen
# Ausnahmestapelung wird.
# ---------------------------------------------------------------------------
EXCEPTIONS: dict[str, str] = {
    "Research.Necessary.G0_local_update_bound":
        "bewusstes Gegenbeispiel im README (ein Modulname ist kein Namespace)",
    "Research.Model.Convergence":
        "geplantes Modul (ROADMAP M1.2), existiert noch nicht",
    "Research.Model.Combined":
        "geplantes Modul (ROADMAP M1.3), existiert noch nicht",
    "Research.Model.Assignment":
        "geplantes Modul (ROADMAP M1.4), existiert noch nicht",
    "Research.Interactions":
        "geplantes Modul (ROADMAP M1.3), existiert noch nicht",
    "Research.Tam":
        "Namespace, kein Deklarationsname",
    "Research.System":
        "Namespace, kein Deklarationsname",
    "Research.NERVALink":
        "Namespace, kein Deklarationsname",
    "Research.G0":
        "Namespace, kein Deklarationsname",
}

# Module, deren Deklarationen in einem eigenen Namespace liegen.
MODULE_NAMESPACES = {
    "Research.Model.TwoAssociation": "Research.Tam",
    "Research.Model.SoftLanding": "Research.Tam",
    "Research.Model.Sequential": "Research.Tam",
    "Research.Model.Horizon": "Research.Tam",
    "Research.Model.Coupling": "Research.Tam",
}

DOTTED = re.compile(r"^[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+$")
INLINE_CODE = re.compile(r"`([^`\n]+)`")
FILE_SUFFIXES = (".md", ".rs", ".lean", ".sh", ".json", ".toml", ".txt", ".yml", ".yaml")
UNKNOWN = re.compile(r"Unknown identifier `([^`]+)`")


def module_names() -> set[str]:
    """Die Namen der tatsaechlich vorhandenen Lean-Module."""
    names: set[str] = set()
    for path in sorted((ROOT / "NERVA").glob("*.lean")):
        names.add(f"NERVA.{path.stem}")
    for path in sorted((RESEARCH / "lean").rglob("*.lean")):
        rel = path.relative_to(RESEARCH / "lean").with_suffix("")
        parts = list(rel.parts)
        if parts and parts[-1] == "Research":
            parts.pop()
        if parts:
            names.add(".".join(parts))
    return names


def doc_files() -> list[Path]:
    return [
        p for p in sorted(RESEARCH.rglob("*.md"))
        if "lean" not in p.relative_to(RESEARCH).parts
    ]


def cited_names(files: list[Path]) -> set[str]:
    found: set[str] = set()
    for path in files:
        text = path.read_text(encoding="utf-8")
        for span in INLINE_CODE.findall(text):
            span = span.strip()
            if span.endswith(FILE_SUFFIXES):
                continue                       # Dateiname, kein Lean-Name
            if not DOTTED.match(span) or " " in span:
                continue
            if not span[0].isupper():
                continue                       # Feldprojektion im Prosatext
            found.add(span)
    return found


def candidates(name: str) -> list[str]:
    """Alle moeglichen Lean-Schreibweisen eines zitierten Namens."""
    parts = name.split(".")
    out = [name]
    if parts[0] in ("Research", "NERVA"):
        # Modulqualifizierte Zitate: NERVA.STDP.foo -> NERVA.foo
        out.append(f"{parts[0]}.{parts[-1]}")
        for module, namespace in MODULE_NAMESPACES.items():
            if name.startswith(module + "."):
                out.append(f"{namespace}.{parts[-1]}")
    else:
        out.append(f"Research.{name}")
        out.append(f"NERVA.{name}")
        # Die thematischen Unter-Namespaces: `Params.Valid` ist die Kurzform
        # von `Research.Tam.Params.Valid`, `State.deltaB` die von
        # `Research.Tam.State.deltaB`.
        for namespace in dict.fromkeys(MODULE_NAMESPACES.values()):
            out.append(f"{namespace}.{name}")
    return list(dict.fromkeys(out))


def main() -> int:
    modules = module_names()
    cited = cited_names(doc_files())

    todo: dict[str, list[str]] = {}
    for name in sorted(cited):
        if name in EXCEPTIONS or name in modules:
            continue
        todo[name] = candidates(name)

    if not todo:
        print("Keine Lean-Namen in der Dokumentation gefunden.")
        return 0

    check_names = sorted({c for cands in todo.values() for c in cands})
    source = "import Research\nimport NERVA\n"
    for candidate in check_names:
        source += f"#check @{candidate}\n"

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as handle:
        handle.write(source)
        lean_file = handle.name

    # `-DmaxErrors` muss groß genug sein: sonst bricht Lean nach 100 Fehlern
    # ab und *ungeprüfte* Namen würden wie aufgelöste aussehen.
    result = subprocess.run(
        ["lake", "env", "lean", "-DmaxErrors=10000", lean_file],
        cwd=ROOT, capture_output=True, text=True,
    )
    output = result.stdout + result.stderr

    unknown = set(UNKNOWN.findall(output))

    if "maximum number of errors" in output:
        print(
            "ABBRUCH: Lean hat die Fehlermeldung abgeschnitten — das Ergebnis "
            "wäre unzuverlässig. Bitte `-DmaxErrors` erhöhen.",
            file=sys.stderr,
        )
        return 1

    # Ein Zitat ist aufgeloest, wenn *mindestens eine* seiner Schreibweisen
    # von Lean nicht als unbekannt gemeldet wurde.
    unresolved = [
        n for n, cands in todo.items()
        if not any(c not in unknown for c in cands)
    ]

    print(f"Geprüfte Zitate:        {len(todo)}")
    print(f"aufgelöste Namen:       {len(todo) - len(unresolved)}")
    print(f"nicht auflösbare Namen: {len(unresolved)}")

    if unresolved:
        print("\nNICHT AUFLÖSBAR:", file=sys.stderr)
        for name in unresolved:
            print(f"  {name}", file=sys.stderr)
            print(f"    geprüft: {', '.join(todo[name])}", file=sys.stderr)
        return 1

    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
