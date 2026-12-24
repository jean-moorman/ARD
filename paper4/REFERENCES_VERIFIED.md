# Reference verification log (Paper IV)

Checked 2026-12-20 by an independent agent with web access; the two decisive passages (HoTT book
§11.4, Booij's locators) were re-read by the main session in the downloaded sources. Entries
shared with Papers I–III are copied from `paper3/refs.bib` and logged in the earlier papers'
`REFERENCES_VERIFIED.md`. This file covers Paper IV's new entries.

| Key | Status | Source of truth | Changes made |
|---|---|---|---|
| `paperIII` | pending | — | arXiv identifier to add once Paper III is posted. |
| `dedekind1872` | verified | HathiTrust record 000424088 (Braunschweig: F. Vieweg und Sohn, 1872, 31 p.) | None. Cuts are introduced in §IV ("Schöpfung der irrationalen Zahlen"; section from a secondary source). |
| `bridgesvita2006` | verified | Crossref 10.1007/978-0-387-38147-3; OpenLibrary ISBN 9780387336466 | None. Citation narrowed to ch. 2 (pp. 25–62, from the Crossref chapter list; text not read). |
| `richman2008` | verified | Crossref 10.1002/malq.200710024 (abstract read) | None. |
| `booij2020` | verified | Thesis PDF (title page read) | Added `type`, `month`, `url` (etheses.bham.ac.uk/id/eprint/10411). |
| `geuversniqui2002` | verified | Crossref 10.1007/3-540-45842-5_6 and volume; LNCS 2277 from DBLP snippet | Added DOI, editors, address. |
| `oconnor2008` | verified | Crossref 10.1007/978-3-540-71067-7_21; LNCS 5170 from DBLP snippet | Added DOI, editors, address. |
| `krebbersspitters2013` | corrected | Crossref 10.2168/LMCS-9(1:1)2013; lmcs.episciences.org/958 | Added DOI and article number (Paper 1:01, 27 pages). |
| `ebbinghaus1991` | verified | Crossref 10.1007/978-1-4612-1005-4; chapter "Hamilton's Quaternions", pp. 189–220 | Added DOI; cited with the chapter's pages. |
| `fourmanhyland1979` | added, verified | Crossref 10.1007/BFb0061823 | New: sheaf models in which Cauchy and Dedekind reals differ. |

## Citing sentences changed

- **Remark 6.3:** "Dedekind and Cauchy reals need not coincide without countable choice" was cited
  to Troelstra–van Dalen Vol. I and the HoTT book. The countermodels are in Vol. II
  (`troelstra1988b`, ch. 15, §§1–2, from the publisher's table of contents) and in
  Fourman–Hyland 1979; the HoTT book (§11.4) only says the two are not expected to coincide. Now
  cited to Fourman–Hyland and Vol. II ch. 15, with HoTT §11.4 as "see also".
- **Related work, novelty:** "our Theorem 6.2 is the version in which the decision is explicit
  data" was **not new**: HoTT §11.4's lemma takes exactly an untruncated decision
  `(q < x) + (x < r)` (read in the book's source, `reals.tex`), and Booij equips reals with
  *locators* and develops analysis with them (read in the thesis). Now stated as prior work; our
  contribution is the two directions in an axiom-free setting without quotient types.
- **Related work, CoRN:** "and its successors" dropped (O'Connor and Krebbers–Spitters are both
  CoRN).
- **Related work, ℂ's universal property:** the classical statement already covers all
  ℝ-algebras (ℝ central), including noncommutative ones; our generality is now stated relative to
  that (the mediator need only commute with the image of the reals; necessity shown).
- **Apartness and approximate splitting:** pinpointed to Bridges–Vîță ch. 2 and Troelstra–van
  Dalen Vol. II §8.1 (pp. 383–388, from the table of contents).

Not read directly: Troelstra–van Dalen (both volumes; tables of contents only), Bridges–Vîță's
text, Lang's treatment, the quaternion chapter's text.

## Update of 2026-12-21 (the isomorphism)

| Key / passage | Status | Source of truth | Changes made |
|---|---|---|---|
| `bishop1985`, exp and log | verified (pages read) | Scanned pp. 55–58 of the 1985 book (Cornell Nuprl, posted with Springer's permission); Springer table of contents | Ch. 2 §7 "Certain Important Functions": (7.2) exp by power series; (7.7) ln as `∫₁ˣ t⁻¹ dt`; p. 58 exp and ln mutually inverse. **The isomorphism is in substance known**: "What we do not claim" and Related work now say so, with the pinpoint; the contrast (series/integral vs. tower of square roots/decided cut) confirmed. |
| `coqConstructiveEpsilon` | added, verified (page read) | rocq-prover.org stdlib 8.19.0 `Coq.Logic.ConstructiveEpsilon` | Same construction as `natSearch` (recursion on `Acc` for `x = S y ∧ ¬P y`); cited as prior art in §11 and Related work. |
| "no form of Markov's principle" | verified | SEP "Constructive Mathematics" §2 (read) | Correct use of the term; sentence sharpened (the existence is proved, not doubly negated; the search converts Prop-existence into data). |

**`petron2026` (2026-12-24).** Cloned at commit 6667c31 (20 July 2026), built with its own toolchain (Lean v4.29.1), and `collectAxioms` run on all
2251 non-internal declarations: 1015 use no axiom, 614 only `propext`, 622 `propext` and `Quot.sound`; none uses `Classical.choice` or
`sorry`. `CReal.add` uses `propext`, `CReal.mul` both. Scope read from the README and the sources; no theorem that its logarithm inverts its exponential was found.

