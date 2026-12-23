# Paper IV preprint (draft)

`main.tex` is the preprint: *Arithmetic and Geometric Means: From Repeated Halving to the Real
Line, the Exponential, and the Complex Numbers* (title chosen by the author 2026-12-21; abstract
approved 2026-12-21). It covers the `NumberTheory` modules N32–N42 and the infrastructure
modules `RationalTools` and `RealOrder`, and recalls the path through Papers I–III (Section 2, Table 1).
`refs.bib` is Paper III's bibliography plus the entries under "NEW in Paper IV". `inventory.tex`
is the appendix table, generated from the Lean environment.

**Updated 2026-12-21 with the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`** (modules 40–42, the order library
`RealOrder`; the author's decision to include it, 2026-12-21): new Sections 10 ("Scale addressing on
the continuum") and 11 ("The logarithm and the isomorphism"), Proposition 5.4 (the order); the
second thesis now holds for the continua; abstract revised and **approved by the author 2026-12-21**.
Earlier scope decision (2026-12-20, superseded on this
point): write Paper IV now, with "forces the complex register"
a theorem (module 39); the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)` is the named next step, and the second
thesis ("one tower, two presentations") is stated on the tower's points (module 37).

## Build

With Tectonic (installed at `~/.local/opt/tectonic-0.17.0/`), which runs BibTeX automatically:

```sh
mkdir -p build
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log   # must be 0
grep -c Overfull build/main.log      # must be 0
```

The source is ASCII-only. The build is clean (37 pages; no undefined references, no overfull or
underfull boxes). The rendered PDF has not been visually inspected (no PDF renderer available).

## Regenerate the appendix after changing the Lean code

From the repository root:

```sh
./scripts/audit.sh
lake env lean scripts/InventoryII.lean > paper4/inventory.tsv
python3 -I paper4/gen_inventory.py paper4/inventory.tsv paper4/inventory.tex
```

If the counts change, update the abstract, the introduction, Section 11 ("Footprint") and this
file. They currently read 828 declarations: 651 theorems, 169 definitions and 8 inductive types,
all with no axioms. Eight auto-generated `injEq` lemmas use `propext` and are not used.

## Name check

After any edit, every `\lean{...}` name must resolve (a scratch file importing the three
libraries, with one `#check @name` per name, compiled with `lake env lean`). Currently all names
resolve; only tool and keyword names remain unresolved: `Classical`, `collectAxioms`, `extern`,
`implemented_by`, `native_decide`.

## Before submission

- [x] Title chosen by the author (2026-12-21).
- [x] Abstract approved by the author (2026-12-21); plain-text `arxiv_abstract.txt` written (ASCII,
      under arXiv's 1920-character limit; the LaTeX abstract is about 1,898 characters).
- [x] Independent statement audit of the 2026-12-21 update (Sections 5.4, 10, 11; abstract,
      introduction, method, limits, claims appendix): no substantive findings; 13 minor ones, the
      formal ones verified by compiling (the logarithm does not reduce by `rfl` even with a `def`
      termination proof, so the stated cause was corrected; the one-level estimates are module 41),
      all fixed. References checked: Bishop–Bridges ch. 2 §7 already prove exp and ln inverse
      (acknowledged); Coq's `ConstructiveEpsilon` credited for the search.
- [x] Independent statement audit (a fresh, read-only, adversarial reviewer), 2026-12-20: 2 overclaims, 3 mismatches, 9 minor
      findings, 0 footprint; all verified by compiling the auditor's checks and fixed. Lean added:
      `Real.locate`, `DecidedCut.ofReal` and `Real.toDecidedCut` (module 34: a real decides its
      cut, so "a cut is the cut of a real exactly when its locatedness is decided" holds in both
      directions as constructions), `Real.phi_add_psi`, `Real.mid_phi_psi_half` (module 38).
      Corrected: `nearDyad` is a near (truncated) point, not the nearest; `Real.bound` is the
      numerator's absolute value plus 2 (Lean docstrings and `CLAIMS.md` too); "exactly one ring
      map" now says "sending i to the mean", and "faithfully" says "when nontrivial"; minor wording
      (parity and apartness are proved disjunctions, not computed decisions).
- [x] NEW `refs.bib` entries verified 2026-12-20 (`REFERENCES_VERIFIED.md`): DOIs and fields added;
      `fourmanhyland1979` added; Remark 6.3 recited to Troelstra–van Dalen Vol. II and
      Fourman–Hyland; the decided-cut construction acknowledged as prior work (HoTT §11.4,
      Booij's locators); CoRN and ℂ-universal-property sentences corrected.
- [ ] Visual check of the PDF (needs `poppler-utils`).
- [ ] Post Papers I–III first; then add their arXiv identifiers to `paperI`, `paperII`,
      `paperIII` in `refs.bib`.
- [ ] **Refoundation wording (2026-12-21).** "from nothing but" / "with nothing added" reworded
      (abstract, `arxiv_abstract.txt` synced, 1,900 characters); Method paragraph "Commitments"
      with Table `tab:commit`; Limits item "Posits". Independent audit: pending.
- [x] **Independent audit (2026-12-21)** of the reworded passages: counts verified (L 55, N 773);
      fixed "the universe of types" as a commitment (this paper uses none: the only commitment is
      recursive data), "Nat (equivalently, unique choice)" → unique choice suffices, the tag
      description, and the topos fact marked as background. The approved abstract's "without a
      single axiom" (of the companion papers) was slightly too strong; changed to "with no axiom
      added (equality forms aside)", **approved by the author 2026-12-21** (1,919 characters,
      `arxiv_abstract.txt` synced).
- [x] **Visual check of the PDF (2026-12-22)**, all pages rendered with PyMuPDF and read. Fixed in all
      four papers: `\leanref` now upright everywhere, footprint unbreakable (`\mbox{[…]}`, no more
      "[no / axioms]") and kept with its statement (`\nopagebreak`); `\lean` prints straight primes
      (`\textquotesingle`, via expl3); longtable captions full width; inventory module headings no
      longer stranded (`\\*`); `git clone` kept on one line; commitments rows in the inventory's
      module order. Paper IV: Table 1 placed `[!b]` so it no longer interrupts Proposition 3.1; the commitments table
      `[tb]`; run-together citations separated. Left as is: stretched cells, minor DOI breaks.
