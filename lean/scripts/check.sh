#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "[1/3] Static source audit..."
python3 scripts/audit.py

echo "[2/3] Building DigitSections..."
lake build

echo "[3/3] Checking axiom footprint..."
lake env lean PrintAxioms.lean

echo "ALL CHECKS PASSED"
