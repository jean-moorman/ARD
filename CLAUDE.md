# ARD — working instructions

ARD derives a small metaphysics of *determination as negation*, the structure of *distinction*,
and then arithmetic, **from Lean 4's built-in encoding of properties and nothing else**. Every
claim of the framework is a Lean theorem whose axiom footprint is checked by machine, and every
theorem is paired with the prose claim it formalizes. These instructions are the standard for all
work in this repository.

Read `NEXT_SESSION.md` (the current plan) and `CLAIMS.md` (the claim-to-theorem map) before doing
anything else.

---

## 1. The axiom-free standard (non-negotiable)

### Foundations
- **Core Lean only**, at the version pinned in `lean-toolchain` (v4.37.1). No Mathlib, Batteries,
  or any other dependency. No imports outside `Potentiality`, `Distinction`, `NumberTheory`.
- **Axioms:** every declaration's `#print axioms` must be contained in {`propext`, `Quot.sound`},
  and **preferably empty**. Never `Classical.choice`. Never declare an `axiom`.
- **Constructive schema.** No excluded middle and no double-negation elimination unless proved as
  an explicit hypothesis-to-conclusion theorem (e.g. "X is equivalent to excluded middle").
  Decisions are *computed*: produce `Decidable` data or an explicit search, never a classical case
  split.
- **No placeholders.** No `sorry`, `admit`, stub definitions, "TODO" proofs, or statements that
  are claimed but not proved. A claim that is not yet proved is recorded as **Missing** in
  `CLAIMS.md`, never asserted.
- **No escape hatches:** `native_decide`, `decide` (the source scan rejects the token),
  `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`.

### Tactics and lemmas that carry axioms (check before use)
- `omega`, `ac_rfl` → `Classical.choice`. `by_cases` may fall back to classical decidability; use
  `cases Nat.decEq a b` / `cases d x y` instead.
- `simp` and `decide`: avoid. Prefer `rw`, `show`, `exact`, explicit terms.
- Known axiom-carrying core lemmas: `Nat.mul_self_inj`, `Nat.div_lt_of_lt_mul`,
  `Nat.mul_add_div` (`Classical.choice`); `Nat.add_mul`, `Nat.mul_assoc`, `Nat.mul_left_comm`,
  `Nat.mul_right_comm`, `Nat.add_left_cancel`, `Nat.add_right_cancel`,
  `Nat.le_of_add_le_add_left`, `Nat.exists_eq_add_of_le`, `Nat.div_add_mod`, `Nat.mod_add_div`,
  most `div`/`mod` lemmas, `List.count_cons`, `List.perm_iff_count` (`propext` or worse).
  Axiom-free replacements already exist in the project: `mul_assoc'`, `mul_left_comm'`,
  `mul_right_comm'`, `add_mul'`, `add_left_cancel'`, `mul_self_inj'`, `add_self_inj'`,
  `le_of_add_le_add_left'`, `mul_mul_mul_comm'`; use `Nat.le.dest` for `≤`-witnesses.
- **Before relying on any core lemma, run `#print axioms` on it.**

### Structural conventions
- **Function and propositional extensionality.** An equality of functions needs `funext`, hence
  `Quot.sound`; an equality of propositions needs `propext`. State the claim pointwise or with `↔`
  (axiom-free) in the main module; put the equality form in a separate, clearly labelled file
  (`Potentiality/Extensional.lean`, `Distinction/Extensional.lean`). Equalities of functions into
  `Unit` hold by `rfl` (eta for unit-like types) and need no `funext`. `Iso` fields are pointwise, so
  isomorphisms built by hand avoid `funext`.
- **Setoids, not quotients.** Equality in `Quot` needs `Quot.sound`; integers and rationals are
  types with an equivalence relation (`Isometric`, `SFrac.Eqv`, …). Self-isomorphisms are compared
  by pointwise agreement (`Agree`), with `SIso` for isomorphisms between such setoids.
- **Lean-native naming.** Docstrings state the Lean fact in Lean's terms. Framework vocabulary
  ("potential", "register", "reinforcing", "mediation") lives only in module titles, `CLAIMS.md`
  and paper prose. A definition whose name carries interpretive weight gets an unfolding lemma
  proved by `rfl` (`foo_def`).
- **No prose premises.** Theorems are about Lean's types. Interpretation is a reading, kept out of
  the formal system; it may appear in names and prose only.
- **Module numbering follows build order.** Each module imports only lower-numbered modules,
  and nothing is used before it is derived: no named declaration before N15 uses `Nat` (Lean's
  built-in naturals, characterized in N15 as the initial fixed point of the carry; decided
  2026-12-20; enforced by `scripts/NatFree.lean`). Pattern matching on equations between
  constructors compiles to `Nat`-valued constructor indices; before N15 use eliminators and
  `T.noConfusion` instead of `nomatch`/`match` on such equations.
  Files are named `NN_TitleInTheFrameworksWords.lean` (titles chosen with the user).

---

## 2. Claims discipline: prose and Lean side by side

`CLAIMS.md` is the contract between the framework's prose and the Lean code.

- **Every framework claim gets a row:** the claim in the framework's words, the exact Lean
  declaration names, a **fit verdict**, and notes.
  - **Exact**: the Lean statements say what the claim says.
  - **Partial**: they cover part of it, or only under a stated restriction.
  - **Differs**: Lean proves something different (including a refutation).
  - **Missing**: no Lean statement yet.
- **When Lean proves something different from the user's wording, say so plainly** (with the
  counterexample or the refuting theorem), propose the closest true wording, and mark the row
  Exact **only after the user approves** the rewording. Record approvals (e.g. "W1–W3 approved
  2026-12-19").
- **Ask the user for definitions** of framework terms before formalizing them; record a
  user-confirmed reading as such. Do not guess a meaning and then present it as the user's claim.
- **Prefer strengthening the Lean** to weakening the prose when the stronger statement is true
  and cheap to prove; otherwise narrow the wording.
- **Every cited name must resolve.** After any edit to `CLAIMS.md` or a paper, run the name check
  (§5).
- **Framing.** The ½ of module 19 (the weld) is the fixed *share* of the exchange (ratio 1). Nothing here
  concerns the Riemann zeta function; do not introduce RH-adjacent framing.
- **Novelty, stated honestly.** Individual theorems are standard (Lawvere; Heyting algebras;
  categorification; Coq `QArith`; textbook number theory). The contribution is the derivation path
  from Lean's encoding, the constructive sharpening, and the audited, near-axiom-free status. Every
  paper says so.

---

## 3. Independent audits

Before any paper (or a substantially new section of one) is considered final, run an
**independent statement audit**:

1. Launch a fresh `general-purpose` agent with **no conversation context**, instructed to be
   **read-only** and adversarial, with a scratch directory for its Lean files.
2. Give it the scope (sections, abstract, contributions, footprint, claims-table rows) and the
   paper path; tell it each formal statement carries `\leanref{names}{footprint}`.
3. It classifies each claim **OK / OVERCLAIM / MISMATCH / FOOTPRINT** against the exact Lean types,
   checks definitions' unfoldings (Prop vs data; pointwise vs equality; hypotheses such as `b > 0`
   or nonzero), checks counts against the generated inventory, and gives **compilable
   counterexamples** for failures.
4. **Verify every finding yourself** (compile its counterexamples) before acting. Then fix: prove
   the stronger statement if cheap, else narrow the wording; sync `CLAIMS.md`; regenerate the
   inventory; rebuild; rerun the name check.

---

## 4. Workflow for a new module

1. Agree the claim and its formal reading with the user.
2. `#print axioms` every core lemma you intend to use.
3. Write the module (next number in build order); add it to the library root file.
4. `lake build <Library>`; fix errors (see pitfalls, §6).
5. `./scripts/audit.sh` from a clean build; confirm the new declarations' footprint
   (`lake env lean scripts/InventoryII.lean | grep NN_`).
6. Add the module's table to `CLAIMS.md`; run the name check.
7. If the module is in a paper's scope: update the paper, regenerate its inventory, rebuild,
   rerun the name check; otherwise confirm the paper's inventory is unchanged.
8. Update `NEXT_SESSION.md`.

---

## 5. Commands

```sh
cd ~/ARD
lake build                                            # all three libraries
./scripts/audit.sh                                    # build + source scan + axiom audit (must PASS)
rm -rf .lake/build/lib/lean/{Potentiality,Distinction,NumberTheory}*   # force a clean rebuild

# Paper II inventory (declarations, kinds, axioms) and appendix table
lake env lean scripts/InventoryII.lean > paper2/inventory.tsv
python3 -I paper2/gen_inventory.py paper2/inventory.tsv paper2/inventory.tex

# Build a paper (Tectonic runs BibTeX); must report 0 undefined and no overfull boxes
cd paper2 && ~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs --keep-intermediates
grep -ciE undefined build/main.log
```

**Name check** (after every `CLAIMS.md` or paper edit): collect the backticked names (CLAIMS.md)
or `\lean{...}` names (papers), write a scratch Lean file with
`import Potentiality`, `import Distinction`, `import NumberTheory`,
`open Potentiality Distinction Distinction.Code NumberTheory` and one `#check @name` per name,
run `lake env lean` on it, and grep for `unknown`. Only plain words and keywords (`Classical`,
`omega`, variable letters, module names) may remain.

---

## 6. Lean 4.37 pitfalls met in this project

- `fun e => nomatch e, next` parses the comma into `nomatch`; parenthesize: `(fun e => nomatch e)`.
- `Decidable` is a structure; re-typing a `match` on a decision inside `show` is not accepted as
  definitionally equal. Define case splits with `@ite (T) (p) (d x y) a b` and use the axiom-free
  `ite_eq_left` / `ite_eq_right` (`if_pos`/`if_neg`/`dif_pos` are deprecated names).
- `rw` may leave a goal that needs a trailing `rfl` (definitions are not unfolded at reducible
  transparency).
- `Nat.le.intro` takes its witness implicitly: `refine Nat.le.intro (k := …) ?_`.
- Dotted constructors (`.inl`, `.inr`) need an expected type; write `Sum.inl` in `show`/`@ite _`.
- Structural recursion with dependent `match h : …` is fragile; prefer helper functions on values
  (e.g. `pickV`) and lemmas about them.
- A `match` with an overlapping catch-all pattern (`| _, _ => …` after specific cases) can make the
  match compiler use `Classical.choice`; write disjoint, exhaustive patterns.
- A long term chaining `le_congr`/`le_trans` with inferred middle terms can time out at `whnf`
  (`le` unfolds to large `Nat` terms); give each piece a named `have` with its full type.
  The same holds, much worse, for placeholders (`_`) whose solution involves computed reals such
  as `Real.phi` (a square-root sequence): module 38's `ofReal_mul _ _` exhausted 6 GB of memory,
  while `ofReal_mul Real.phi Real.psi` compiles in a second. Name such arguments explicitly.
- Give intermediate inequalities explicit types (`have h : Le a b := …`). A congruence oriented the
  wrong way makes Lean try to unfold `Le`/`Real.Eqv` down to sequences and time out at `whnf`; so
  can a normalizer call whose variables are `let`s bound to search results, or a projection such
  as `(expPos x).1` when `x` is a computed real. Remedies: state the algebra as a lemma over
  abstract reals and instantiate it; route projections through a one-line lemma; bisect with
  `sorry` in a scratch copy.
- For ring identities in setoid rings (`SFrac`, `GQ`, `Q5`), use the normalizer
  (`Ring.eqv_of_check K (Ring.env K [vars]) e₁ e₂ rfl`) instead of hand-written chains.

---

## 7. Directory reference

| Path | Contents |
|---|---|
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lake project: libraries `Potentiality`, `Distinction`, `NumberTheory`; Lean v4.37.1; no dependencies |
| `Potentiality/00–06` | Paper I: properties are reductions; no properties is the maximum; subsingletons; the spectrum of truth values; prior/posterior, the two orders, the fixed arrow; incompatibility semantics; every type between `Empty` and `Unit` |
| `Potentiality/Extensional.lean` | Paper I's only `propext`/`Quot.sound` uses: equality forms (of propositions, functions, quotient elements) of the axiom-free `↔`/pointwise statements in 00–06 |
| `Distinction/05–08` | Paper II part 1, no `Nat`: first reduction (`Empty → Empty`, `Reducible`, the outward order as comparison of reducibility); the minimal binary (`Code`); reversal-crossings; six forward couplings and the return flow |
| `Distinction/Extensional.lean` | the only `Quot.sound` uses: equality forms of axiom-free pointwise theorems |
| `NumberTheory/Isos.lean` | isomorphism combinators (`refl`, `symm`, `trans`, `sumCongr`, `prodCongr`, distributivity, …) |
| `NumberTheory/Ring.lean`, `NumberTheory/RingInstances.lean` | axiom-free normalizer for commutative rings up to a relation (`Ring.eqv_of_check … rfl`); instances for `SFrac`, `GQ` (and `Q5.cring` in module 31) |
| `NumberTheory/RationalTools.lean` | rational tools for the limit step: sign/magnitude, decidable order, absolute value, computed inverse, Archimedean property, dyadics |
| `NumberTheory/15` | carrying is counting: `Nat` derived first (initial fixed point of the carry), then `count` as the fold, `Seg`, `Embeds`, the pigeonhole principle |
| `NumberTheory/16–18` | composing is addition; reading is multiplication; covers are classified by the naturals; sizes of codes |
| `NumberTheory/19` | the fixed point of the exchange (share ½ / difference 0); the registers as composing (isometric) and reading (radial); the outward order as refinement up to reading |
| `NumberTheory/20–21` | integers (ordered commutative ring) and rationals (ordered field), as setoids |
| `NumberTheory/22–23` | division with remainder; primes, Euclid's lemma, the fundamental theorem of arithmetic |
| `NumberTheory/24–27` | (sequel) factorials as counts of self-isomorphisms; Gaussian rationals: mediation (`i`), a field, exactly two scalar mediations `±i` |
| `NumberTheory/28–31` | (sequel) exponentiation; deciding potential is counting it; registers and mediators (point and operation, bridged); the golden binary, `ℚ(√5)`, `ℚ(√5, i)` |
| `NumberTheory/32` | (Paper IV) halving self-relation is the dyadic tower: levels `k/2ⁿ`, mediation generates the tower, `½` the first halving, density |
| `NumberTheory/33` | (Paper IV) the limits of the halving tower are the reals: `Real` as regular dyadic sequences, setoid equality (Bishop's form), every real a limit of tower points, a commutative ring, Dedekind cuts (`Real.toCut`) |
| `NumberTheory/34` | (Paper IV) the reals are distinguished by apartness: positivity, order, approximate splitting, tight apartness, inverses, decided cuts give reals |
| `NumberTheory/35–36` | (Paper IV) completeness (limits of regular sequences of reals); square roots, `φ`, the radial tower |
| `NumberTheory/37–38` | (Paper IV) scale addressing on the tower carries the isometric mediator to the radial (sums to products, levels to levels); the complex register: the reals do not host the radial mediator of `φ, ψ`, `Cpx` hosts exactly `±i` |
| `NumberTheory/39` | (Paper IV) the complex register is the initial host of the radial mediator: rings not necessarily commutative (`Ring.NCRing`) and ring maps (`Ring.Hom`); every ring extending ℝ with a mean of `φ, ψ` commuting with ℝ receives `Cpx` by exactly one ring map over ℝ, injective when nontrivial (commuting is necessary); the self-maps of `Cpx` over ℝ are the identity and conjugation; the quaternions as a noncommutative host with three mediators `i, j, k` |
| `NumberTheory/RealOrder.lean`, `NumberTheory/40–42` | (Paper IV) the order of the reals; the dyadic exponential of every base `b ≥ 1` (40); scale addressing on all reals as a limit, sums to products, strictly increasing (41); the logarithm as a decided cut and the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)` for every base `b > 1`, with `φ²` the normalization (42) |
| `CLAIMS.md` | claim-to-theorem map with fit verdicts (Parts I–III) |
| `NEXT_SESSION.md` | current plan and project status |
| `RELATED_WORK.md` | literature notes |
| `scripts/audit.sh` | build + `scan_sources.py` (forbidden tokens, comments stripped) + `Audit.lean` (axioms ⊆ {propext, Quot.sound} for every declaration) + `NatFree.lean` (nothing before N15 uses `Nat`) |
| `scripts/Inventory.lean`, `scripts/InventoryII.lean` | per-declaration kind and axioms, for Paper I and Paper II |
| `paper/` | Paper I (`main.tex`, `refs.bib`, `inventory.*`, `gen_inventory.py`, `README.md` with checklist) |
| `paper2/` | Paper II, from the first reduction to the fundamental theorem of arithmetic (same layout) |

`paper/build`, `paper2/build` and `.lake/` are build outputs and are not committed.

---

## 8. Collaboration

- The user decides framework wording, definitions and scope; propose, do not impose.
- Commit or push only when the user asks. Never commit build outputs or secrets.
- Papers are posted by the user; Paper I must be posted before Paper II.
