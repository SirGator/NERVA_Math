#!/usr/bin/env python3
"""Prueft die internen Verweise der Forschungsdokumentation.

Jeder Markdown-Verweis auf eine Datei im Forschungsbereich muss auf eine
existierende Datei zeigen (SPEC §9: "Beweise und Erkenntnisse muessen eindeutig
miteinander verknuepft sein").

Aufruf (aus `NERVA_lean/`):

    python3 research/validation/check_links.py

Rueckgabewert 0 = keine kaputten Verweise, 1 = mindestens ein kaputter Verweis.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]          # NERVA_lean/
RESEARCH = ROOT / "research"
REFERENCE = ROOT / "reference"

LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")


def doc_files() -> list[Path]:
    files = [
        p for root in (RESEARCH, REFERENCE) for p in sorted(root.rglob("*.md"))
        if "lean" not in p.relative_to(root).parts
    ]
    for extra in (ROOT / "README.md", ROOT / "docs" / "LEAN.md"):
        if extra.exists():
            files.append(extra)
    return files


def main() -> int:
    broken: list[tuple[Path, str, str]] = []
    checked = 0

    for path in doc_files():
        text = path.read_text(encoding="utf-8")
        for target in LINK.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            checked += 1
            local = target.split("#", 1)[0]
            if not local:
                continue
            resolved = (path.parent / local).resolve()
            if not resolved.exists():
                broken.append((path, target, str(resolved)))

    print(f"Geprüfte Verweise: {checked}")
    print(f"kaputte Verweise:  {len(broken)}")

    if broken:
        print("\nKAPUTTE VERWEISE:", file=sys.stderr)
        for path, target, resolved in broken:
            print(f"  {path.relative_to(ROOT)} -> {target}", file=sys.stderr)
            print(f"    aufgeloest zu: {resolved}", file=sys.stderr)
        return 1

    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
