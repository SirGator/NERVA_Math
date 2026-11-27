#!/usr/bin/env bash
# Prüft die formale Verifikation der NERVA-Regeln *und* den Forschungsbereich.
#
# Voraussetzung: elan mit der Toolchain aus `lean-toolchain`
# (leanprover/lean4:v4.36.0) sowie ein einmalig ausgeführtes `lake update`.
set -euo pipefail

cd "$(dirname "$0")"

export PATH="${HOME}/.elan/bin:${PATH}"

if ! command -v lake >/dev/null 2>&1; then
  echo "lake nicht gefunden. Bitte elan installieren:" >&2
  echo "  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2
  exit 1
fi

echo "== Übersetze und prüfe alle formalen Module =="
lake build

echo "== Prüfe die Bibliotheksverifikation (NERVA) =="
lake build NERVA >/dev/null

echo "== Prüfe den Forschungsbereich (Research) =="
lake build Research >/dev/null

echo "== Prüfe, dass kein 'sorry' oder 'admit' enthalten ist =="
if grep -rn --include='*.lean' -E '\bsorry\b|\badmit\b' NERVA NERVA.lean research/lean; then
  echo "Unvollständige Beweise gefunden." >&2
  exit 1
fi

echo "== Prüfe, dass keine Axiome deklariert wurden =="
if grep -rn --include='*.lean' -E '^[[:space:]]*axiom[[:space:]]' NERVA NERVA.lean research/lean; then
  echo "Es wurden Axiome deklariert. Das ist nicht erlaubt." >&2
  exit 1
fi

echo "== Prüfe, dass alle zitierten Lean-Namen auflösbar sind =="
python3 research/validation/check_names.py

echo "== Prüfe die internen Verweise der Forschungsdokumentation =="
python3 research/validation/check_links.py

echo "== Prüfe die mathematische Wissenskarte =="
python3 research/validation/check_catalog.py

echo "OK"
