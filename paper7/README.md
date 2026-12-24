# Paper VII (draft)

`main.tex`: *Space from Reversal: Enclosure, the Tetrahedron and the Jitterbug Without Axioms in Lean 4*.
Covers the `Geometry` modules G55, G58-G60, G68, G69, G72, G75-G79. `PLAN.md` holds the spine and what may and may not be claimed; the search reports are kept locally in `prior/`, not in the repository.

## Build

```sh
mkdir -p build
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log   # must be 0
grep -c Overfull build/main.log      # must be 0
```

## Regenerate the appendix (from the repository root)

```sh
lake env lean scripts/InventoryGeometry.lean > paper7/inventory.tsv
python3 -I paper7/gen_inventory.py paper7/inventory.tsv paper7/inventory.tex
lake env lean scripts/Commitments.lean > scripts/commitments.tsv
python3 -I scripts/gen_commitments.py scripts/commitments.tsv paper7
```

Counts: 927 declarations (694 theorems, 227 definitions, 6 inductive types), all with no axioms.

## Before submission

- [x] Spine and readings approved by the author (2026-12-23); modules 75-79 audited (2026-12-24).
- [x] Title, subtitle, abstract, and the new title of G79 approved by the author (2026-12-24).
- [x] Independent statement audit of the paper (2026-12-24, two auditors; Theorem 5.2 was misprinted without c > 0; all findings fixed).
- [ ] References: see the second-hand list in `PLAN.md`.
- [x] G72 is counted here; Paper IX is to cite it (decided by the author 2026-12-24).
- [ ] Repeat the prior-work search just before posting (relevant Lean work appeared in November and December 2026).
- [ ] Papers I-VI posted first; push the `Geometry` library.
