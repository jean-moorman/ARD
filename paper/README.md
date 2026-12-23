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

If the counts change, update the numbers in Section 1 ("Discipline", "Commitments") and the
Method section ("Footprint"). They currently read 226 declarations: 182 theorems, 42 definitions
and 2 structures. Of these, 205 use no axioms (all of modules 00–06, `HeytingValued` and
`SubsingletonPropositions`); the 21 equality forms in `Potentiality/Extensional.lean` use only
`Quot.sound` (9), only `propext` (10), or both (2). Commitment tags (Table `tab:commit`,
`commitments.tex`, from `python3 -I scripts/gen_commitments.py scripts/commitments.tsv paper`):
L 171, A 29, K 5, X 10, K+X 9, A+K+X 2.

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
- [ ] **Refoundation revision (2026-12-21).** New Section "Commitments: what the derivation uses"
      (commitment tags, the core for any Heyting algebra, proof irrelevance isolated); intro
      paragraph "Commitments", contribution 5, Limits item "Models", counts 154 → 225; "with
      nothing added" → "with no axiom added". **The abstract changed (to stay under 1,920 characters):
      the audit sentence now adds "and records what each result needs beyond intuitionistic
      higher-order logic; the core holds in any Heyting algebra", and the approved clause on
      equality forms was shortened to "equality forms, which need propext or Quot.sound, are kept
      apart" (`arxiv_abstract.txt` synced): **approved by the author 2026-12-21.**
      Title: "Premise-Free" → **"Axiom-Free"** (2026-12-21, at the author's instruction to change it
      if inaccurate: the paper now names a posit, the ambient universe, so "premise-free" no
      longer fits; "premise-free derivation/discipline" → "axiom-free" throughout, and the
      `paperI` entries of Papers II–IV updated). Abstract now 1,914 characters. Independent audit: pending.
- [x] **Independent audit of the refoundation revision (2026-12-21).** No formal failure; counts
      reproduced. Fixed: the A tag over-explained (six module-06 theorems re-proved directly, now
      L; prose lists the real reasons, 31 use a universe); the topos reading narrowed (dependent
      type theory with impredicative Prop; universe containing the propositions and closed under
      subtypes, since a universe of finite types alone fails for
      `subsingleton_iso_empty_or_unit_iff_em`); "the core" → "its truth-value core"; outward
      direction in Theorem thm:heyting (i); the quotient map to `Nonempty` added to the
      proof-irrelevance list (`nonempty_of_quot_total'`); Iso/HeytingAlg counts and the "defined
      notions" scope; `audit.sh` now regenerates the tags. Abstract re-measured: 1,916 characters.
      **Still to commit** the untracked files the paper cites (`HeytingValued.lean`,
      `SubsingletonPropositions.lean`, `scripts/Commitments.lean`, `scripts/commitments.tsv`,
      `scripts/gen_commitments.py`, `commitments.tex`) when the author asks.
- [x] **Visual check of the PDF (2026-12-22)**, all pages rendered with PyMuPDF and read. Fixed in all
      four papers: `\leanref` now upright everywhere, footprint unbreakable (`\mbox{[…]}`, no more
      "[no / axioms]") and kept with its statement (`\nopagebreak`); `\lean` prints straight primes
      (`\textquotesingle`, via expl3); longtable captions full width; inventory module headings no
      longer stranded (`\\*`); `git clone` kept on one line; commitments rows in the inventory's
      module order. Paper I: inventory now in module order 00–06, Ext, HV, SP. Left as is (cosmetic, pre-existing):
      squeezed spacing in Theorem 7.1(ii) and Theorem 10.1(vi), loose bibliography lines, the title-page
      date (December 18, 2026; the author may want to update it).
