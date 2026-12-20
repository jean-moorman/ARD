# Preprint

`main.tex` is the preprint. `refs.bib` is its bibliography, and `inventory.tex` is its appendix
table, generated from the Lean environment.

## Build

With Tectonic (installed at `~/.local/opt/tectonic-0.17.0/`), which runs BibTeX automatically:

```sh
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs
```

With a standard TeX installation:

```sh
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

The source is ASCII-only and uses standard packages (amsmath, amssymb, amsthm, booktabs,
longtable, enumitem, natbib, microtype, url, hyperref), so arXiv's TeX Live should build it
as-is. The Tectonic build is clean: no overfull boxes, font warnings, or undefined references.
The rendered PDF was visually inspected on 2026-12-20.

## Regenerate the appendix after changing the Lean code

From the repository root:

```sh
./scripts/audit.sh
lake env lean scripts/Inventory.lean > paper/inventory.tsv
python3 -I paper/gen_inventory.py paper/inventory.tsv paper/inventory.tex
```

If the counts change, update the numbers in the abstract, Section 1 ("Discipline") and
Section 10 ("Footprint"). They currently read 134 declarations: 108 theorems, 25 definitions and
1 structure. Of these, 105 use no axioms, 17 use only `Quot.sound`, 10 only `propext`, and 2 both.

## Before submission

- [x] Author, affiliation, email, date and repository URL filled in (2026-12-19; author to confirm).
- [x] Acknowledgements: AI-assistance disclosure approved by the author (2026-12-20).
- [x] Every `refs.bib` entry checked against its primary record; see `REFERENCES_VERIFIED.md`.
      Remaining gaps needing library access are listed there and noted in `refs.bib` comments.
- [x] Reworded Section 9 framing (Contribution 3, Section 9 opening, the "not found in this form"
      sentence) and the reattribution of *becoming* to the nLab: approved by the author 2026-12-20.
- [x] Independent statement audit (2026-12-20): 13 findings, all confirmed and fixed (14 new
      lemmas, wording narrowed where needed). Wording changes approved by the
      author 2026-12-20.
- [ ] Optional: check Hlobil--Brandom 2024 and Peregrin 2014 for prior statements of
      Theorem 9.2(i)/(iv).
- [x] Visual check of `build/main.pdf` (2026-12-20, all 18 pages): fixed adjacent citation
      brackets, BibTeX lowercasing in three titles, list layout in Theorems 7.2, 7.4, 9.2, and the
      Limits item on the terminal isomorphism ("for a type").
