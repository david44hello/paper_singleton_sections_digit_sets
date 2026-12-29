#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "[1/2] Building DigitSections and RegistrySolution..."
lake build DigitSections RegistrySolution

echo "[2/2] Checking axioms via PrintAxioms.lean..."
lake env lean PrintAxioms.lean
