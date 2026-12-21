"""Fail if Lean sources (comments stripped) contain non-native escape hatches."""
import re, sys, pathlib
FORBIDDEN = re.compile(r'\b(axiom|sorry|admit|Classical|native_decide|decide|implemented_by|extern|unsafe|opaque|partial)\b|^\s*import\s+(?!Potentiality|Distinction|NumberTheory|Geometry)', re.M)
def strip(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith('/-', i): depth += 1; i += 2; continue
        if depth and src.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = len(src) if j < 0 else j; continue
        out.append(src[i]); i += 1
    return ''.join(out)
bad = 0
for p in sys.argv[1:]:
    code = strip(pathlib.Path(p).read_text())
    for n, line in enumerate(code.splitlines(), 1):
        m = FORBIDDEN.search(line)
        if m: print(f"{p}:{n}: forbidden `{m.group(0).strip()}`: {line.strip()}"); bad += 1
sys.exit(1 if bad else 0)
