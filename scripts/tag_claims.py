"""Fill the Tag column of CLAIMS.md from scripts/commitments.tsv (scripts/Commitments.lean).


Usage: python3 -I scripts/tag_claims.py scripts/commitments.tsv CLAIMS.md

Every table with the header `| Claim | Lean | Fit | Notes |` gains a `Tag` column after `Fit`
(tables that already have it are updated in place). A row's tag is the join of the tags of the
backticked names in its Lean column, resolved as the name check resolves them (with
`Potentiality`, `Distinction`, `Distinction.Code`, `NumberTheory`, `Geometry` open). Names from
the quarantined `Extensional` files (the equality forms) are left out of the join when the row
also cites other declarations, so that X marks only claims whose sole form is extensional. A row
whose Lean column names no declaration of the four libraries gets `—`. Run it after
regenerating scripts/commitments.tsv.
"""
import re
import sys

ORDER = ["A", "N", "K", "X"]
PREFIXES = ["", "Potentiality.", "Distinction.", "Distinction.Code.", "NumberTheory.",
            "Geometry."]


def load_tags(path):
    tags = {}
    for line in open(path, encoding="utf-8"):
        parts = line.rstrip("\n").split("\t")
        if len(parts) >= 4 and not line.startswith("=="):
            name = parts[1].replace("«", "").replace("»", "")
            tags[name] = (set() if parts[3] == "L" else set(parts[3].split("+")),
                          parts[0].endswith(".Extensional"))
    return tags


def row_tag(lean_cell, tags):
    main, ext = [], []
    for name in re.findall(r"`([^`]+)`", lean_cell):
        for p in PREFIXES:
            full = p + name
            if full in tags:
                (ext if tags[full][1] else main).append(tags[full][0])
    if not main and not ext:
        return "—"
    acc = set().union(*(main or ext))
    return "+".join(t for t in ORDER if t in acc) or "L"


def split_row(line, ncols):
    """Split off the first ncols - 1 cells at `|` outside backticked code; the last cell
    (Notes) is kept whole, since it may contain `|` in prose."""
    inner = line.strip()
    inner = inner[1:] if inner.startswith("|") else inner
    inner = inner[:-1] if inner.endswith("|") else inner
    cells, cur, in_code = [], "", False
    for ch in inner:
        if ch == "`":
            in_code = not in_code
        if ch == "|" and not in_code and len(cells) < ncols - 1:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += ch
    cells.append(cur.strip())
    return cells


def main(tsv, claims):
    tags = load_tags(tsv)
    out = []
    mode = None  # None, "add" (header without Tag), "update" (header with Tag)
    for line in open(claims, encoding="utf-8").read().split("\n"):
        if line.startswith("| Claim | Lean | Fit | Notes |"):
            mode = "add"
            out.append("| Claim | Lean | Fit | Tag | Notes |")
            continue
        if line.startswith("| Claim | Lean | Fit | Tag | Notes |"):
            mode = "update"
            out.append(line)
            continue
        if mode and line.startswith("|---"):
            out.append("|---|---|---|---|---|")
            continue
        if mode and line.startswith("|"):
            cells = split_row(line, 4 if mode == "add" else 5)
            if mode == "add" and len(cells) == 4:
                cells = cells[:3] + [row_tag(cells[1], tags)] + cells[3:]
            elif mode == "update" and len(cells) == 5:
                cells[3] = row_tag(cells[1], tags)
            out.append("| " + " | ".join(cells) + " |")
            continue
        mode = None
        out.append(line)
    open(claims, "w", encoding="utf-8").write("\n".join(out))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
