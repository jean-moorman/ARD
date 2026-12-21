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
Section 10 ("Footprint"). They currently read 154 declarations: 128 theorems, 25 definitions and
1 structure. Of these, 133 use no axioms (all of modules 00–06); the 21 equality forms in
`Potentiality/Extensional.lean` use only `Quot.sound` (9), only `propext` (10), or both (2).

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
- [ ] **Axiom-free restatement (2026-12-20).** Modules 00–06 now use no axioms: every claim is
      stated with `↔` for equality of propositions and agreement at every point for equality of
      functions; the 21 equality forms moved, under their names, to `Potentiality/Extensional.lean`.
      The abstract was revised (the sentence on axioms, and "on truth values, up to equivalence"
      for the fixed arrow; `arxiv_abstract.txt`, 1,843 characters) and was **approved by the author
      2026-12-20**; the PDF needs a visual check.
- [x] Independent statement audit of the axiom-free restatement (2026-12-20): no false statement
      or wrong footprint marker; one wrong axiom in a Lean docstring (`not_not_eq_false_or_eq_true`)
      and wording items (unused generated `Iso.mk.injEq` acknowledged; the fixed arrow is unique on
      truth values up to equivalence; `swapped_iff` needs no axiom; precise footprint glosses),
      all verified and fixed. Papers II and III remain correct as written.
