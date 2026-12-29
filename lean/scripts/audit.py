#!/usr/bin/env python3
"""Static source audit for the DigitSections Lean 4 package."""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN_CODE = re.compile(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern)\b")
CUSTOM_AXIOM = re.compile(r"^\s*(?:private\s+|public\s+|protected\s+)?axiom\b")
BARE_MATHLIB = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+Mathlib\s*$")


def strip_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main() -> int:
    errors: list[str] = []
    lean_files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if ".lake" not in p.parts and "build" not in p.parts
    )
    for path in lean_files:
        rel = path.relative_to(ROOT).as_posix()
        text = path.read_text(encoding="utf-8")
        cleaned = strip_comments(text)
        is_challenge = path.name == "RegistryChallenge.lean"
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            if CUSTOM_AXIOM.match(line):
                errors.append(f"{rel}:{lineno}: custom axiom declaration")
            for m in FORBIDDEN_CODE.finditer(line):
                word = m.group(0)
                if is_challenge and word == "sorry":
                    continue
                errors.append(f"{rel}:{lineno}: forbidden token `{word}`")
    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print(f"OK: audited {len(lean_files)} Lean files (0 sorry outside challenge, 0 custom axioms)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
