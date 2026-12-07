#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

lake build

python3 - <<'PYTHON'
from pathlib import Path
import re
import sys

def strip_comments(source: str) -> str:
    tokens = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    delimiters = re.compile(r"/-|-/")
    parts = []
    end = 0
    while match := tokens.search(source, end):
        parts.append(source[end:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = delimiters.search(source, end)
                if marker is None:
                    end = len(source)
                    break
                end = marker.end()
                depth += 1 if marker[0] == "/-" else -1
            parts.append(re.sub(r"[^\n]", " ", source[match.start():end]))
        else:
            parts.append(re.sub(r"[^\n]", " ", match[0]))
    return "".join(parts) + source[end:]

forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")
lean_files = sorted(
    p for p in Path(".").rglob("*.lean")
    if ".lake" not in p.parts
)
hits = []
for p in lean_files:
    code = strip_comments(p.read_text(encoding="utf-8"))
    for lineno, line in enumerate(code.splitlines(), 1):
        if forbidden.search(line):
            hits.append(f"{p}:{lineno}: {line.strip()}")
if hits:
    print("Forbidden Lean declaration or proof shortcut:", file=sys.stderr)
    for h in hits:
        print(" ", h, file=sys.stderr)
    sys.exit(1)
print(f"token scan: OK ({len(lean_files)} Lean files, 0 sorry/admit/axiom/native_decide)")
PYTHON

lake env lean FortyTwoAudit.lean
