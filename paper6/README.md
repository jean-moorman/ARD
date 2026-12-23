# Paper VI (draft)

`main.tex`: *The Circle from Halving: Angle, Arc Length and Winding Without Axioms in Lean 4* (title chosen by the author 2026-12-23).
Covers the `Geometry` modules G09 and G47-G54. Framing, outline and scope approved 2026-12-23. `PLAN.md` holds the prior-work search and
what may and may not be claimed. `strengthenings.lean` and `link_51_53.lean` are the scratch versions of results now in modules 48 and 53.

## Build

```sh
mkdir -p build
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log   # must be 0
grep -c Overfull build/main.log      # must be 0
```

## Regenerate the appendix (from the repository root)

```sh
lake env lean scripts/InventoryGeometry.lean > paper6/inventory.tsv
python3 -I paper6/gen_inventory.py paper6/inventory.tsv paper6/inventory.tex
lake env lean scripts/Commitments.lean > scripts/commitments.tsv
python3 -I scripts/gen_commitments.py scripts/commitments.tsv paper6
```

Counts: 529 declarations (446 theorems, 78 definitions, 5 inductive types), all with no axioms.

## Before submission

- [x] Title, framing, outline (2026-12-23).
- [x] Abstract approved (2026-12-23).
- [x] Independent statement audit (2026-12-23; all findings fixed).
- [x] References checked 2026-12-23. Bertot-Allais and Brunel read at the source; de Rauglaudre read in the author's repository copy (Zenodo
      blocked the download), newest version cited; Bourbaki VIII, Section 2 confirmed from the contents and the French index of notation, text not
      opened. Second-hand: Beeson pp. 26-27 (through Palmgren) and Bishop-Bridges 5.4 (pp. 142-152; contents, index, Bridges' papers; the text
      of the section was not available). The paper says so.
- [ ] Recheck arXiv:2611.23318 for new versions.
- [ ] Papers I-V posted first; push the `Geometry` library.
