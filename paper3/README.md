# Paper III preprint (draft)

`main.tex` is the preprint: *Number from Distinction: Elementary Arithmetic Without Axioms in
Constructive Type Theory* (title chosen by the author 2026-12-20). It covers the `NumberTheory`
modules N24–N31 (N23–N30 before the 2026-12-20 renumbering) and the infrastructure
modules `Ring` and `RingInstances`, and recalls the path through Papers I and II (Section 2,
Table 2). `refs.bib` is Paper II's bibliography plus the entries marked NEW. `inventory.tex` is the
appendix table, generated from the Lean environment.

## Build

With Tectonic (installed at `~/.local/opt/tectonic-0.17.0/`), which runs BibTeX automatically:

```sh
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log   # must be 0
grep -c Overfull build/main.log      # must be 0
```

The source is ASCII-only. The build is clean (23 pages; no undefined references, no overfull or
underfull boxes). The rendered PDF has not been visually inspected (no PDF renderer available).

## Regenerate the appendix after changing the Lean code

From the repository root:

```sh
./scripts/audit.sh
lake env lean scripts/InventoryII.lean > paper3/inventory.tsv
python3 -I paper3/gen_inventory.py paper3/inventory.tsv paper3/inventory.tex
```

If the counts change, update the abstract, Section 9 ("Footprint") and this file. They currently
read 409 declarations: 265 theorems, 138 definitions and 6 inductive types, all with no axioms.
Nine auto-generated `injEq` lemmas use `propext` and are not used.

## Name check

After any edit, every `\lean{...}` name must resolve (a scratch file importing the three
libraries, with one `#check @name` per name, compiled with `lake env lean`). Currently only tool and
keyword names remain unresolved: `Classical`, `ac_rfl`, `collectAxioms`, `extern`,
`implemented_by`, `native_decide`, `omega`, `ring`.

## Before submission

- [x] Plain-text arXiv abstract: `arxiv_abstract.txt` (ASCII, under arXiv's 1920-character limit).
- [ ] Post Papers I and II first; then add their arXiv identifiers to `paperI` and `paperII` in
      `refs.bib`.
- [x] NEW `refs.bib` entries verified 2026-12-20; see `REFERENCES_VERIFIED.md`. Two citing
      sentences corrected (Grégoire–Mahboubi already handle setoid equality; Hardy–Wright cited
      without chapter pinpoints and without "the golden ratio"). Remaining gap: the 6th edition's
      chapter numbering was not seen.
- [x] The "folklore" sentence on counting propositions and excluded middle now cites Bell 2014
      (ch. I, Prop. 2) and Johnstone 2002 (§A1.4, pp. 41–42), both read and verified 2026-12-20;
      see `REFERENCES_VERIFIED.md`.
- [x] Title chosen by the author (2026-12-20).
- [x] Independent statement audit (a fresh, read-only, adversarial reviewer), 2026-12-20: 4 substantive and 9 minor findings,
      all verified by compiling the auditor's checks and fixed (wording narrowed; Lean added:
      `decOfSIsoPred`/`decOfCountPred`/`countPredOfDecidable`/`decOfSomeCountPred`,
      `exchanges_agree_iff_cring`, `GQ.stretchRotate` and its lemmas, `agree_def`). Narrowing
      of the N26 claim (now N27) to scalar mediations awaits the author's approval.
- [x] Visual check of `build/main.pdf` (2026-12-20, all pages): title line breaks rebalanced,
      theorem lists start on their own line, inventory appendix starts on a new page.
- [ ] **After the 2026-12-20 restructure of Papers II–IV** (modules renumbered N23–N30 → N24–N31;
      Table 2 rows for Paper II rebuilt: first reduction D05, `Nat` characterized first in N15, the weld
      and registers in N19; the introduction's summary of Paper II, the kernel-table row for
      `Nat` and the registers sentence in Section 7 updated): the counts are unchanged (409); the
      PDF needs a new visual check, and the changed sentences a check by the author.
- [ ] **Refoundation wording (2026-12-21).** "from nothing but" / "with nothing postulated" /
      "with nothing added" reworded ("no axiom ..."; abstract, `arxiv_abstract.txt` synced, 1,852
      characters); Method paragraph "Commitments" with Table `tab:commit`; Limits item "Posits".
      Independent audit: pending.
- [x] **Independent audit (2026-12-21)** of the reworded passages: counts verified; fixed the
      reason for the 18th A declaration (an unfolding lemma stating an equality of types), the
      topos reading (A results need a universe), "Nat (equivalently, unique choice)" → unique
      choice suffices, the tag description (schematic parameters, plumbing, Acc), and "holds in
      every topos" marked as a standard fact, not formalized.
- [x] **Visual check of the PDF (2026-12-22)**, all pages rendered with PyMuPDF and read. Fixed in all
      four papers: `\leanref` now upright everywhere, footprint unbreakable (`\mbox{[…]}`, no more
      "[no / axioms]") and kept with its statement (`\nopagebreak`); `\lean` prints straight primes
      (`\textquotesingle`, via expl3); longtable captions full width; inventory module headings no
      longer stranded (`\\*`); `git clone` kept on one line; commitments rows in the inventory's
      module order. Paper III: Tables 2 and 3 no longer float past the bibliography (`[tbp]`); `\clearpage` before the
      appendix. Left as is: two theorem headings at a page foot (5.2, 7.3), stretched table cells.
- [ ] Gloss of the registers at the start of Section "Mediators" reworded at the author's request (2026-12-24): the two orders are named first, then what composing and reading do.
