# Paper V preprint (draft)

`main.tex`: *Self-Doubling, from the Reals to the Octonions: An Axiom-Free Formalization in Lean 4* (title approved by the
author 2026-12-23). Covers the `Geometry` modules G43-G46 and G74. `refs.bib` is Paper IV's bibliography plus the entries under "NEW in
Paper V". `inventory.tex` and `commitments.tex` are generated.

## Build

```sh
mkdir -p build
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log   # must be 0
grep -c Overfull build/main.log      # must be 0
```

## Regenerate the appendix (from the repository root)

```sh
lake env lean scripts/InventoryGeometry.lean > paper5/inventory.tsv
python3 -I paper5/gen_inventory.py paper5/inventory.tsv paper5/inventory.tex
lake env lean scripts/Commitments.lean > scripts/commitments.tsv
python3 -I scripts/gen_commitments.py scripts/commitments.tsv paper5
```

Counts: 451 declarations (334 theorems, 111 definitions, 6 inductive types), all with no axioms. If they change, update the abstract, the
introduction and Section 10.

## References

Checked 2026-12-23 by an independent reference check, the main points confirmed a second time. All cited entries at Crossref or a
scan; Dickson (155-171) and Schafer (435-446) confirmed; Hurwitz's title from the scanned first page ("Variabeln"); Buchholtz-Rijke
cited in the journal version. Attributions to Cowles-Gamboa, Koutsoukou-Argyraki, Buchholtz-Rijke, Baez, Dickson and Hurwitz read at
the source. Not opened: Schafer, Hopf, Ebbinghaus et al. The Lean and Rocq projects were read in part, not compiled.

## Before submission

- [x] Title approved (2026-12-23).
- [ ] Abstract: approved in outline (2026-12-23); the sentences on the unending tower were added afterwards and await the author.
- [x] Independent statement audit of the paper (2026-12-23; all findings fixed).
- [x] Reference and prior-work check (2026-12-23).
- [ ] Push the `Geometry` library: the public main branch does not have it.
- [ ] Author's reading; the acknowledgements state that the author reviewed all of the content.
- [ ] Papers I-IV posted first; then fill their arXiv numbers in `refs.bib`.
