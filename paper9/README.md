# Paper on mediators and covers (draft; "Paper IX" in the plan)

`main.tex`: working title *Half of a Negation: Mediators, Covers and the Twist, Formalized Without Axioms in Lean 4*. Covers the
`Geometry` modules G67 and G70-G73. `refs.bib` is Paper V's bibliography plus the entries under "NEW in this paper".
`inventory.tex` and `commitments.tex` are generated.

## Build

```sh
mkdir -p build
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log   # must be 0
grep -c Overfull build/main.log      # must be 0
```

## Regenerate the appendix (from the repository root)

```sh
lake env lean scripts/InventoryGeometry.lean > paper9/inventory.tsv
python3 -I paper9/gen_inventory.py paper9/inventory.tsv paper9/inventory.tex
lake env lean scripts/Commitments.lean > scripts/commitments.tsv
python3 -I scripts/gen_commitments.py scripts/commitments.tsv paper9
```

Counts: 271 declarations (220 theorems, 49 definitions, 2 inductive types), all with no axioms. If they change, update the
abstract, the introduction and Section 9.

## References

Checked 2026-12-23. At Crossref: Bhat-Gopalakrishna, Dalla Chiara et al., Kreinovich et al. At DOI/DROPS: de Lima et al. Read:
the statements quoted from Dalla Chiara et al. (Lemmas 4.1, 4.2), Kreinovich et al. (Sections 15-19 of the preprint), Mathlib's
`Analysis/Complex/CoveringMap`, and the rotation section of de Lima et al. Hatcher: standard citation, not opened.

## Before submission

- [ ] Title and abstract: drafts, await the author.
- [ ] Independent statement audit: run 2026-12-23, 14 findings in `audit/FINDINGS.md`, not yet applied (paper parked).
- [ ] Author's reading; the acknowledgements state that the author reviewed all of the content.
- [ ] Papers I-V posted first; then fill their arXiv numbers in `refs.bib`.
- [ ] Papers covering G49, G50, G53 and G68 (Facts 2.1 and 7.1) do not exist yet.

## Scope change (decided by the author 2026-12-24)

Module G72 is counted in Paper VII. When this draft is taken up again, take G72 out of `gen_inventory.py`, regenerate the tables and counts, and cite Paper VII for it.
