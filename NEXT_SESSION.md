# Plan for the next session

Written 2026-12-19 at the end of the session that built `Distinction/` and `NumberTheory/` and
drafted Paper II. Read this first, then `CLAIMS.md`.

## Restructure of 2026-12-20 (read first)

`Nat` is no longer used before it is derived, and the fixed point of the exchange comes after
reading (author's decisions, 2026-12-20; recorded in `CLAIMS.md`, "Wording decisions"):

- `Distinction/` is now **05–08** and uses no `Nat`: 05 first reduction (now with `Reducible`,
  `Code.Sub` and the containment theorems, wording W4), 06 binary, 07 reversal-crossings,
  **08 couplings and return flow** (formerly 09). `Distinction/Counting.lean` is gone.
- **N15** characterizes `Nat` first (initial fixed point of the carry; nothing earlier uses it, checked by `scripts/NatFree.lean`), then defines `count` as the fold,
  then `Seg`, `Embeds` and the pigeonhole principle (formerly in `Counting`). **N18** keeps the
  cover classification and now holds `Code.size` ("shortest", measured after `Nat`).
- **N19** is the fixed point of the exchange (formerly D08), with the registers proved as
  composing (isometric) and reading (radial), wording W5.
- Modules **19–37 are now 20–38**. Declaration names are unchanged.
- **Renumbering key for the history below**, which keeps the numbering of its time: add one to
  every module number from 19 to 37; D08 → N19; D09 → D08; `Counting` → N15.
- Papers II and III, their inventory scripts and inventories, `CLAIMS.md`, `CLAUDE.md` and
  `FUTURE_DIRECTIONS.md` are updated. Paper II: 478 declarations (470 axiom-free, 8
  `Quot.sound`); its abstract changed and needs the author's approval, and the restructured
  sections need a new independent statement audit and visual check (`paper2/README.md`). Paper
  III: counts unchanged (409); visual check pending (`paper3/README.md`).
- Audit: passes, 2060 declarations (module 38 is not yet in the root file).

## Next: `scaleAddress` as an isomorphism (decisions taken 2026-12-20)

Isomorphism = maps both ways up to equality; any base `b > 1`, `φ²` the normalization. Start with
stage 0 (an order library for the reals) and the data/Prop point (bounds as data); full staging in
`FUTURE_DIRECTIONS.md`, open problem 2. The minimal-host statement for module 38 (open problem 3)
is the cheaper alternative; its reading (recommended: initiality plus injectivity) is still to be
chosen by the author.

## Module 38 and Paper II (2026-12-20)

Module 38's memory blow-up is fixed (explicit arguments in `Cpx.mid_phi_psi_iff`; 2 s, ~300 MB,
axiom-free). Titles approved: 37 `ScaleAddressingCarriesTheIsometricMediatorToTheRadial`, 38
`TheRadialMediatorForcesTheComplexRegister`; 38 is in the root file; both are in `CLAIMS.md`
(38's title claim Partial: minimality of the complex register is open). Audit: 2140 declarations. Paper II now cites
Paper I's `↔` forms, so nothing it uses from Paper I needs `propext`; its abstract's last clause
changed, approved by the author on 2026-12-20.

## Paper I made axiom-free (2026-12-20)

Modules `Potentiality/00–06` use no axioms: every `propext` use is restated with `↔` and every
`Quot.sound` use pointwise (eight `funext` uses were unnecessary: maps into `Unit` are equal by
`rfl`). The 21 equality forms keep their names in `Potentiality/Extensional.lean`, the only Part I
file with axioms (Papers II–III still cite three of them by name). Paper I: 154 declarations, 133
axiom-free. Paper I's two revised abstract sentences were approved by the author on 2026-12-20;
the independent audit is done and its findings fixed; a visual check is pending (`paper/README.md`). Paper II's
revised abstract was approved by the author on 2026-12-20.

## 0. Where things stand

### Lean (all in `~/ARD`, Lean v4.37.1, core only, no Mathlib; git, remote github.com/jean-moorman/ARD)

| Library | Modules | Role |
|---|---|---|
| `Potentiality/` | 00–06 | Paper I: properties as reductions … the fixed arrow; Brandom application; becoming |
| `Distinction/` | 05–08, `Extensional` | Paper II, part 1 (no `Nat`): first reduction, minimal binary, reversal-crossings, couplings |
| `NumberTheory/` | `Isos`, 15–38 | Paper II, part 2 (15–23): `Nat` characterized first, carry/counting, addition, multiplication, covers, the fixed point of the exchange and the registers (19), integers, rationals, division, primes, fundamental theorem of arithmetic; Paper III (24–31); Paper IV (32–38) |

- Audit: `./scripts/audit.sh` passes, **1463 declarations** (2026-12-20, after modules 27–30, the normalizer and the Paper III audit fixes), axioms ⊆ {`propext`, `Quot.sound`}.
  In `Distinction` and `NumberTheory` the only axiom anywhere is `Quot.sound`, in the eight
  equality-of-functions statements of `Distinction/Extensional.lean`. Nothing uses `propext`.
- Module numbering in `NumberTheory` follows **build order** (decided this session): 19 integers,
  20 fractionals, 21 division, 22 primes. The original outline's 22–24 (reals, complex register,
  factorials) now start at 23.
- `CLAIMS.md`: every row in Parts II–III is **Exact**. The only non-Exact row anywhere is Part I's
  "Missing (by design)" (not-onto ⇒ something excluded is not constructively provable).

### Papers

- **Paper I** (`paper/`): near-final draft on `Potentiality/`. Not yet posted. Placeholders and
  `VERIFY` references remain (see `paper/README.md`).
- **Paper II** (`paper2/`): 29 pages, builds cleanly with Tectonic. Covers D05–D09 and N15–N22,
  i.e. from the first reduction of potentiality to the fundamental theorem of arithmetic.
  436 declarations, 428 axiom-free, 8 `Quot.sound` (all in `Extensional`).
  - A first independent statement audit (whole paper) was run and **all confirmed findings fixed**
    (wording narrowed; three lemmas added: `radial_scale_iff`, `radial_fixed_closed`,
    `radial_post_zero_closed`).
  - A second independent audit, of Section 9 (division and primes), the abstract, the
    contributions, the related-work paragraph, the footprint and the N21/N22 claims rows, was run
    and **all its findings fixed**: `decIsPrime` (primality decidable as data),
    `not_prime_of_decomp`, `ends_not_(in)decomposable`, `count_indecomposable_iff_prime` added;
    `exists_prime_gt` strengthened; "unique up to order" narrowed to "same multiplicities" (no
    permutation predicate is proved); footprint says "no *named* declaration uses `propext`"
    (three auto-generated `injEq` lemmas do).

- **Paper III** (`paper3/`, drafted 2026-12-20): *Number from Distinction: Elementary Arithmetic
  Without Axioms in Constructive Type Theory* (title chosen by the author 2026-12-20). Covers N23–N30, `Ring`,
  `RingInstances`, with the path through Papers I–II recalled in Section 2. 23 pages, builds
  cleanly; 409 declarations, all axiom-free. Independent statement audit done (4 substantive, 9
  minor findings, all verified and fixed; see `paper3/README.md`). N26 narrowed to "exactly two scalar mediations" (approved 2026-12-20; module renamed). New references (`boutin1997`, `gregoire2005`,
  `hardywright2008`) not yet verified.

### Commands

```sh
cd ~/ARD
./scripts/audit.sh                                   # build + source scan + axiom audit
lake env lean scripts/InventoryII.lean > paper2/inventory.tsv
python3 -I paper2/gen_inventory.py paper2/inventory.tsv paper2/inventory.tex
cd paper2 && ~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log                   # must be 0
```

Checking that every Lean name cited in a file resolves (used after every CLAIMS/paper edit):
extract the backticked names (CLAIMS.md) or `\lean{...}` names (main.tex), write
`import Potentiality / import Distinction / import NumberTheory / open Potentiality Distinction
Distinction.Code NumberTheory` plus one `#check @name` per name to a scratch file, run
`lake env lean`, and grep for `unknown`. Only words/keywords (e.g. `Classical`, `omega`,
`native_decide`, module names) may remain unresolved.

---

## 1. (Done) Section 9 audit

Processed in the previous session; see "Papers" above. Optional follow-up: prove that equal
counts imply a permutation (hand-made `Perm` predicate) so the paper can say "unique up to order"
again.

## 2. Finish Paper I and post it (blocks Paper II)

**Progress 2026-12-19.** Placeholders filled (author, "Unaffiliated", email, December 18, 2026,
repository URL); AI-assistance acknowledgement approved by the author 2026-12-20 (both papers). Every `refs.bib`
entry verified against its primary record: see `paper/REFERENCES_VERIFIED.md`. Main corrections:
Peregrin 2011 was misdescribed (now cited only for his negation-constraint account; new
`peregrin2008` carries the "almost inescapably classical" diagnosis); Brandom–Aker App. 4 §2.3
already note the ¬¬p failure informally (now cited; novelty narrowed to exact 9.2(i), (iv) and the
mechanization); *becoming* as 0 → X → 1 is the nLab's reading, not Lawvere's; Schreiber 2013
dropped; Glivenko narrowed (Frink 1962, Rasiowa–Sikorski 1963 added); Spinoza/Hegel phrasing
fixed; Lean 4 reference manual added; "kernel provides three axioms" corrected. The Section 9 /
Contribution 3 rewording and the *becoming* reattribution were **approved by the author
2026-12-20**.
**Paper II references (2026-12-20):** done; see `paper2/REFERENCES_VERIFIED.md`. Shared entries
synced from Paper I; own entries verified (Lambek reworded: his Lemma 2.2 is the terminal-coalgebra
form; Dedekind §126 for initiality; Troelstra–van Dalen vol. II added for Heyting algebras; Coq
QArith URL was dead, now Rocq stdlib 9.1.0). Placeholders filled as in Paper I. *Becoming*
credited to Hegel (Science of Logic, Book I, Sect. I, ch. 1, C); the 0 → X → 1 reading is the
author's own, reached independently, with the nLab cited for priority in both papers (approved
2026-12-20).
**Final independent statement audit of Paper II (2026-12-20).** No serious overclaim; all
names, footprints and counts correct. 13 minor findings, all verified and fixed: lemmas
`isometric_translate_iff` (19), `outward_one_two` (08), `decomposable_def` (22); `IsCover`,
`cover_index_unique`, `cancel_cover` made universe-polymorphic; wording narrowed (nonzero-weight
classes, conclusion's fixed point / field / factorization, "forced" maps, propext and Quot.sound
descriptions, kernel-construct table, unfolding-lemma and universe limits, "a logic that does not
assume excluded middle"); CLAIMS 21–22 scope notes removed, N19 and Extensional notes corrected.
Paper II now 436 declarations (332 theorems), 428 axiom-free, 8 Quot.sound. **Wording changes
approved by the author 2026-12-20.**
**Independent statement audit of Paper I (2026-12-20).** 13 findings, all verified by compiling
the auditor's checks, all fixed. 14 lemmas added to `Potentiality/00–06` (all axiom-free except
`stable_eq_false_or_true_imp_wem` [propext] and `type_swapped_with_arrow_iso_unit` [Quot.sound]):
type-level uniqueness of the fixed arrow; agreement with refinement ⇔ DNE on any inhabited
domain, and ⇔ ¬¬-stability per target; outward ⇒ refines ⇔ subsingleton; the Bool example;
Lean witnesses for the negative claims (converse of strict reduction ⇒ WEM; all stable props
extreme ⇒ WEM; every prop ≅ Empty or Unit ⇔ EM); Prop cases of the "needs choice" claims
(`isoUnitOfIsTerminalProp`, `quot_total_of_nonempty_prop`); `rfl` lemmas for `AnyThing.of/extend`.
Paper I now 134 declarations (108 theorems, 25 definitions, 1 structure; 105 axiom-free, 17
Quot.sound, 10 propext, 2 both). **Wording changes approved by the author 2026-12-20:** "agrees with
refinement iff DNE" → "on any inhabited domain" (Contribution 3, §9, Thm 9.2(iv), CLAIMS 05
outline); "does not collapse without EM" → "collapses exactly when EM holds"; "terminality gives
Unit only given a point" and "Nonempty α → U_α needs choice" restricted to types; "fails for
Type-valued families" → "can fail"; Thm 7.4(iii) reworded.
Remaining items below: 3 (visual check), 5 (category), plus library-access gaps.


1. Fill placeholders: author, affiliation, email, date, repository URL, acknowledgements
   (including any AI-assistance disclosure required by arXiv/venue). These are the user's to
   supply.
2. Verify every `% VERIFY` entry in `paper/refs.bib` against primary sources; most urgent per
   `paper/README.md`: Peregrin, Fermüller–Hafner, Kirchner 2024, the Lawvere entries. Search the
   Peregrin/Restall/Berto literature before keeping the "not found in this form" sentence.
3. Visual check of the PDF. Needs a renderer: the user runs `! sudo apt-get install
   poppler-utils`, then `Read` the PDF pages.
4. Consider one more independent statement audit of Paper I (it had a claim-to-statement table
   but no independent audit like Paper II's).
5. Decide arXiv category (cs.LO is the safest framing; first-time submitters may need an
   endorsement) and possibly PhilArchive for the philosophical reading. Posting is the user's
   action.

## 3. Finish Paper II

1. After task 1: one final independent audit of the **whole** paper (the first audit predates
   Sections 7.x additions on integers/rationals and all of Section 9; Appendix B also had no
   independent check).
2. Fill `paperI` in `paper2/refs.bib` once Paper I has an arXiv identifier; fill placeholders.
3. Verify the new `VERIFY` references: Lawvere 1969, Baez–Dolan 2001, Lambek 1968, Stanley 2011,
   Troelstra–van Dalen 1988, Dedekind 1888, Lang 2002, Coq `QArith`, Bishop–Bridges 1985.
   Confirm specifically that Coq's `QArith` defines `Q` as integer over positive denominator with
   setoid equality `Qeq`.
4. Consider length (29 pages). Options: move more of Sections 6–7 to appendices, or tighten
   Section 2's table and the Related-work section. Keep the main line: first reduction → binary →
   registers → fixed point → couplings → arithmetic → fundamental theorem.
5. Visual PDF check (same renderer as above).
6. Re-run `CLAIMS.md` sync: every theorem in the paper should appear in a CLAIMS row and vice
   versa for the covered modules.

## 4. Lean: the sequel (Paper III), in build order

Discipline for every new module (see also "Conventions" below): core Lean only; no axioms beyond
`propext` and `Quot.sound`, preferably none; no `Classical`, `omega`, `ac_rfl`, `decide`,
`simp`-heavy proofs without checking their footprint; check each core lemma with
`#print axioms` before use (many `Nat` lemmas carry `propext`, several carry `Classical.choice`);
pointwise `Iso` fields to avoid `funext`; setoids instead of quotient types.

### 23 — Factorials as counts of self-isomorphisms (DONE)
- `NumberTheory/23_TheReadingsOfSelfRelationAreTheFactorials.lean`, 48 declarations, no axioms.
  Self-isomorphisms are counted up to pointwise agreement (`Agree`), via `SIso` (isomorphisms of
  types carrying relations). Key step `autCarry`: a self-isomorphism of `carry X` is where the
  adjoined point goes plus a self-isomorphism of `X`. Results `autCount`, `autSeg`,
  `aut_size_unique`. Lesson: in Lean 4.37 `Decidable` is a structure; do not re-type `match` on
  decisions in `show`; define steps with `@ite` and use `ite_eq_left/right`.

### 24 — Gaussian rationals as a first complex register (DONE)
- `NumberTheory/24_TheDoubledRegisterHostsMediation.lean`, 33 declarations, no axioms.
  Squares are nonnegative, `−1` is negative, so no rational mediation (`SFrac.no_mediation`).
  `GQ` pairs; `rotate (a, b) := (−b, a)` squares to negation by definition; `mul i` is `rotate`;
  `i · i = −1`; `i` is not rational.
- **24b (DONE):** module 25 (`25_TheDoubledRegisterIsAField`, 40 declarations): every field
  law for `GQ` up to componentwise equality, inverse = conjugate over the norm
  (`GQ.exists_mul_inv`, existential because the rational inverse is). Module 26
  (`26_TheDoubledRegisterHasExactlyTwoScalarMediations`, 12 declarations): the square roots of `−1`
  are exactly `±i` (`GQ.sq_eqv_neg_one_iff`), via the zero-product property and `x² = 1 ⇒ x = ±1`.
  All axiom-free. Useful pattern: register `instance : Trans Eqv Eqv Eqv := ⟨eqv_trans⟩` and a
  local infix to write setoid `calc` chains.
- Optional: a computed rational inverse (a function, not just existence), giving `GQ.inv` as data.

### 27 — Exponentiation as self-relation (DONE 2026-12-20; title and wording approved)
- `NumberTheory/27_RelatingCoversIsExponentiation.lean`, 22 declarations, no axioms. Maps are
  compared pointwise (`FunAgree`). `mapsSeg m n`: the maps `Seg m → Seg n` correspond to
  `Seg (n ^ m)`; `maps_size_unique`; `nonempty_siso_maps_iff`. `mapsEmptyEmpty`: the first
  reduction `Empty → Empty` is `Seg (0 ^ 0)`. `codeCard_arrow`: on `Code`, implication is
  `b ^ a` over `{0, 1}` (`codeCount`). With 16–17, `⊕ × →` on segments are `+ · ^`.

### 28 — Deciding potential is counting it (DONE 2026-12-20; title and wording approved)
- `NumberTheory/28_DecidingPotentialIsCountingIt.lean`, 23 declarations, no axioms.
  Decided predicates on `Seg n`, up to pointwise `↔`, correspond to `Seg (2 ^ n)` (`decidedSeg`,
  `decided_size_unique`). Counting all predicates of an inhabited type by any type with decidable
  equality gives excluded middle (`em_of_siso_pred`, `em_of_count_pred`, `em_of_count_prop`).
  Converse only from decisions as data (`predCountOfDecidable`; CLAIMS row is Partial for this
  reason). `predCountZero`: the empty cover's predicates are counted outright.
- Paper II's appendix is unaffected (`gen_inventory.py` lists only its modules; still 433), but
  `scripts/InventoryII.lean` now also prints 27–28, so `paper2/inventory.tsv` would gain rows if
  regenerated.

### 29 — Registers and mediators (DONE 2026-12-20; title approved)
- `NumberTheory/29_EachRegisterHostsTheOthersMediator.lean`, 35 declarations, no axioms. Author's
  readings recorded in `CLAIMS.md` ("Registers and mediation", 2026-12-20): mediation is the
  exchange of the two registers; each register cannot host its own mediator; Lean defines both
  presentations, `Mid` (point: arithmetic/geometric mean = fixed point of the swap) and
  `OpMediator` (square root of an exchange); `scaleAddress(s) = φ^(2s)`.
- Proved: `mid_map`/`mid_of_map` (sum-to-product maps carry means to means); uniqueness in a
  linear order; `no_opMediator_not` (no square root of `¬` on `Prop`); `no_int_mid_zero_one`
  and `SFrac.mid_zero_one_half`; `SFrac.no_sq_eqv_two` (√2 irrational) and `no_mid_one_two`;
  `GQ.mid_one_neg_one_i`; `SFrac.no_exp_reaches_two` (no rational sum-to-product map reaches 2:
  `scaleAddress` needs the limit step).
- **Next for registers:** (a) `ℚ(√5)` as pairs: `φ + ψ = 1`, `φψ = −1`, `φ² = φ + 1`,
  `Mid add φ ψ ½`, `√φ ∉ ℚ(√5)` via `N(φ) = −1`; (b) adjoin `i` to `ℚ(√5)`: `i` is a geometric
  mean of `φ` and `ψ`; (c) relate the two presentations beyond `{1, −1}` (done there:
  `GQ.mid_one_neg_one_iff_opMediator`, reading approved 2026-12-20); (d) dyadic `scaleAddress` (`φ^(k/2^n)`) as
  the radial halving tower, then the reals.

### 30 — The golden binary is where the exchanges agree (DONE 2026-12-20; title chosen)
- `NumberTheory/30_TheGoldenBinaryIsWhereTheExchangesAgree.lean`, 76 declarations, no axioms.
  `Q5` = `ℚ(√5)` as pairs. `Q5.phi_add_psi`, `Q5.phi_mul_psi`, `Q5.phi_sq`,
  `Q5.mid_phi_psi_half` (½ hosted), `Q5.no_mid_phi_psi` (no geometric mean of φ, ψ),
  `Q5.no_sqrt_phi` (√φ ∉ ℚ(√5)), `SFrac.no_sq_eqv_prime` / `no_sq_eqv_five` (√p irrational),
  `prime_five` (by `rfl` on `decIsPrime 5`).
  Added: `SFrac.no_golden_root` (φ irrational), `SFrac.exchanges_agree_iff` (`1 − x = −1/x` iff
  `x² = x + 1`: the golden binary is the pair swapped by both exchanges; reading adopted via
  the title), `Q5i` = `ℚ(√5, i)` with `Q5i.mid_phi_psi_i` / `_neg_i`.
- Done: `Q5i.mid_phi_psi_iff`, the geometric means of φ, ψ are exactly `±i` (`Q5i` rebuilt as
  `u + v√5` over `GQ` to reuse 25–26; `GQ.mul_eqv_zero`, `GQ.no_five_sq_eqv_neg_one`).

### Bridge and normalizer (DONE 2026-12-20)
- **Bridge (module 29):** `mid_iff_opMediator`: for any associative operation with a unit, `m`
  is a point mediator of `{a, b}` iff acting by `m` twice is acting by `op a b`; instances
  `SFrac/GQ.radMid_iff_opMediator` (geometric mean ⇔ multiplying by `m` is a square root of
  multiplying by `ab`) and `SFrac/GQ.isoMid_iff_opMediator`. Open: the relation through
  `scaleAddress`.
- **Normalizer:** `NumberTheory/Ring.lean` (generic `Ring.CRing`, `Ring.Expr`, `Ring.check`,
  soundness `Ring.eqv_of_check`, no axioms) and `NumberTheory/RingInstances.lean`
  (`SFrac.cring`, `GQ.cring`). Usage:
  `Ring.eqv_of_check K (Ring.env K [a, b]) (e₁ : Ring.Expr) e₂ rfl`, where `e₁`, `e₂` use
  `Ring.v 0, Ring.v 1, +, *, -, 0, 1` and evaluate definitionally to the goal's sides. Module 30
  now uses it (`sq_add_eqv`, `sq_sub_eqv`, `mul_sq_sq`, `no_golden_root`, `no_sqrt_phi`) and
  proves `Q5.cring` (ℚ(√5) a commutative ring) with it.
- Normalizer limits: no numerals beyond `0`, `1` (write `1 + 1 + …`, or treat a constant such as
  `SFrac.five` as a variable); no hypotheses (substitute them by congruence afterwards); the user
  writes the reified expressions by hand (no `import Lean`, so no reification tactic).
- Pitfall: a `match` with an overlapping catch-all (`| _, _ => …`) can make the match compiler
  use `Classical.choice`; write disjoint patterns.

### 31+ — The reals as the limit of the halving tower (largest)
- **Decisions (author, 2026-12-20):** Paper IV covers the reals *and* the complex register. The
  halving tower is one tower with an isometric (dyadic) and a radial (`φ^(k/2ⁿ)`) presentation.
  Apartness and approximate splitting are used where necessary. Construction (author,
  2026-12-20): regular sequences with dyadic modulus, plus the comparison map to Dedekind cuts.
- Stage 0 DONE (2026-12-20): `NumberTheory/RationalTools.lean` (45 declarations, no axioms):
  sign/magnitude, decidable order and `lt`, absolute value with triangle inequality, computed
  inverse `SFrac.inv` with `mul_inv`/`inv_congr`, Archimedean property, dyadics `1/2ⁿ` with exact
  halving and `dyadic_le`; normalizer numerals (`Ring.numeral`, `SFrac.eval_numeral`).
- Stage 1 DONE (2026-12-20): `NumberTheory/31_HalvingSelfRelationIsTheDyadicTower.lean` (title
  approved; 36 declarations, no axioms): levels `k/2ⁿ`, each level in the next, halving, the tower
  generated by arithmetic means of consecutive points, `½` the first halving, closure, `1/3` not
  dyadic, approximation within `1/2ⁿ`, density. `CLAIMS.md` Part IV started.
- Stage 2 (in progress, 2026-12-20): `NumberTheory/32_TheLimitsOfTheHalvingTowerAreTheReals.lean`
  (title approved; 51 declarations, no axioms): `Real` (regular dyadic sequences), equality as an
  equivalence and its agreement with Bishop's form, the tower sequence (every real is a limit of
  tower points, computed), `ofRat` faithful, addition/negation an abelian group. Then
  (2026-12-20): multiplication via a computed bound, all commutative-ring laws, the rationals a
  subring; Dedekind cuts and `Real.toCut` (every real gives a cut, without choice; equal reals give
  the same cut). Module now 105 declarations. Next: inverses (needs apartness from 0), order and
  apartness (stage 3), the converse comparison (cut with locatedness as data → real).
- Stage 3 (2026-12-20): `NumberTheory/33_TheRealsAreDistinguishedByApartness.lean` (title
  approved; 92 declarations, no axioms): positivity, order, the single-gap lemma,
  approximate splitting, apartness (tight: equal iff not apart), inverses (invertible iff apart
  from 0; computed from a bound as data), and the converse comparison (`DecidedCut.toReal`,
  round trip `toCut_toReal`). `Real.cring` added to 32: the normalizer works on reals.
- Stage 4 (2026-12-20): `NumberTheory/34_TheLimitsOfTheRealsAreReals.lean` (title approved;
  16 declarations, no axioms): Bishop-form distance, regular sequences of reals converge to the
  diagonal, uniqueness of limits, every real the limit of its terms.
- Stage 5 (2026-12-20): `NumberTheory/35_RadialHalvingIsTakingSquareRoots.lean` (title approved;
  no axioms): integer square root, rational brackets, `Real.sqrt` with `(√x)² = x`, uniqueness of
  nonnegative roots, `φ` with `φ² = φ + 1`, the radial tower `φ², φ, √φ, …` with each level the
  geometric mean of 1 and the last. Lesson: a long `le_congr`/`le_trans` term can time out on
  `whnf`; give each piece a named, fully typed `have`.
- Planned stages: (0) done; (1) done; (2) done; (3) done; (4) done; (5) done; (3) order, apartness,
  approximate splitting; (4) completeness; (5) square roots, the radial tower; (6) `scaleAddress`
  as `(ℝ,+) ≅ (ℝ>0,×)`, `scaleAddress(¼) = √φ`, means to means via `mid_map`; (7) the complex
  register over the reals and its minimality statement (wording to agree).
- Staging:
  1. Dyadic rationals (denominators `2^k`) as the halving tower; show they are dense in the
     rationals in the order sense.
  2. Constructive reals as regular Cauchy sequences of rationals/dyadics with an explicit modulus
     (Bishop–Bridges style), equality as a setoid (no quotient).
  3. Field operations and order respecting the setoid; apartness instead of decidable equality.
  4. Completeness (regular sequences of reals converge) and the Archimedean property.
- Expect several modules; keep each axiom-free and audited.

### Later — Complex register over the reals; outline modules 12–14
- Complex numbers as pairs of reals; "minimal host for mediation" as a precise statement to be
  agreed with the user before formalizing.
- Module 12 (self-doubling): user's reading — each pole of the minimal binary (outward vs
  refinement order) has a presentation in its own register and one in the other, giving the
  binary applied to itself. Needs a formal definition agreed with the user. Possibly related to
  `decomposable_four` (`Seg 4 ≅ Seg 2 × Seg 2`).
- Module 13 (octonionic cap): only after 12. Feasible pieces: Cayley–Dickson doubling over the
  integers; an explicit sedenion zero divisor (a finite integer computation); octonion norm
  multiplicativity (eight-square identity; heavy). Hurwitz's theorem is out of reach. Agree with
  the user which property "closes at the cap" means.
- Module 14 ("self-relational closure must carry"): relate to module 15's carry; needs a
  definition from the user.

### Optional strengthenings
- Compare the setoid integers with core `Int` (check core `Int` lemma axioms first); same for
  rationals vs a normalized representation.
- Bézout/gcd constructively (not needed for the fundamental theorem, but natural).
- Automate the CLAIMS/paper name check as `scripts/check_names.sh`.
- Initialise git (user's decision) so the Lean development and papers are versioned.

## 5. Paper III outline (draft)

*Title (working):* Number from Self-Relation, Continued: Factorials, the Complex Register, and the
Reals from a Proof Assistant's Encoding of Properties.
1. Recap of Papers I–II (Lean-native foundation; arithmetic up to the fundamental theorem).
2. Factorials as counts of self-isomorphisms.
3. The doubled register: Gaussian rationals, `i² = −1`, the exchange's square root.
4. The halving tower and the constructive reals.
5. The complex register over the reals; the minimal-host statement.
6. (If agreed) self-doubling and the octonionic cap.
7. Method, footprint, limits, related work (Bishop–Bridges; constructive reals in Coq/Lean/Agda;
   Cayley–Dickson; Hurwitz).

## Conventions to keep

- **Claims discipline**: every framework claim gets a `CLAIMS.md` row with Lean names and a fit
  verdict (Exact / Partial / Differs / Missing). Wording changes that turn rows Exact are proposed
  to the user and recorded as approved (as with W1–W3).
- **Lean-native naming**: docstrings state the Lean fact; framework vocabulary lives in module
  titles, `CLAIMS.md` and the papers' prose. Definitions with interpretive names get `rfl`
  unfolding lemmas.
- **Equality forms needing `funext`** go in a separate file (as `Distinction/Extensional.lean`),
  with an axiom-free pointwise form in the main module.
- **Independent audits** (fresh agent, no context, read-only) before any paper is considered
  final; verify their counterexamples before acting.
- **Framing**: the ½ is the fixed *share* of the exchange (ratio 1); nothing concerns the
  Riemann zeta function. Do not add RH-adjacent framing.
- **Novelty**: individual theorems are standard; the contribution is the derivation path from
  Lean's encoding, the constructive sharpening, and the near-axiom-free, audited status. Say so in
  every paper.
