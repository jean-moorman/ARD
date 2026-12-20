# ARD: future directions, open problems, and the tools now available

Written 2026-12-20. A strategic companion to `NEXT_SESSION.md` (which is the operational plan).
Everything listed as a *tool* below is already proved in core Lean under the standard of
`CLAUDE.md`: no Mathlib, no classical logic, axioms within {`propext`, `Quot.sound`} and mostly
none. Everything listed as *open* is not proved.

---

## 0. Where ARD stands

The chain so far, each link a theorem:

> a property is a `Prop`-valued predicate → its potential is a subtype, and properties only
> reduce (proof irrelevance) → no properties is the maximum → undifferentiated = subsingleton →
> the undifferentiated states are a constructive spectrum (`Prop`) with extremes `Empty`
> (initial, prior) and `Unit` (terminal, posterior) → the empty type's self-relation
> `Empty → Empty` is the first inhabited construction → closing `Empty` under `→` gives a
> decidable Boolean binary → the refinement and outward orders are exact opposites, carried into
> each other by reversal-crossings → negation's unique fixed arrow `False → True` has a fixed point
> of its exchange: share ½, difference 0, ratio 1 → adjoining a point (carry) generates counting,
> `⊕` is addition, `×` is multiplication, `Nat` is the initial carry-algebra → integers (ordered
> ring) and rationals (ordered field) as the isometric and radial views → division as reading back
> → primes as indecomposable covers, Euclid's lemma, the fundamental theorem of arithmetic →
> factorials as counts of self-isomorphisms → the doubled register (Gaussian rationals) hosts
> exactly two mediations, `±i`, and is a field.

Paper I covers the first part; Paper II runs to the fundamental theorem; modules 23–26 are
sequel material.

---

## 1. The toolkit available from first principles

### 1.1 Logic and order
- **The spectrum.** `Prop` as the space of undifferentiated states; collapse to `{False, True}` is
  equivalent to excluded middle, yet no interior point is exhibitable (`¬¬(p = False ∨ p = True)`).
- **Two orders.** Refinement (implication) and the outward order (`Outward X Y ↔ X → Nonempty Y`),
  exact opposites on `Prop`, one-directional on domains (the outward order sees only support).
- **Reversal-crossings.** Antitone maps between the registers; `(· → r)` is self-adjoint; two
  crossings compose to a monotone map; `(· → r)` applied three times equals once (equivalence).
- **No fixed point of negation** (`¬(p ↔ ¬p)`) and Cantor's theorem for predicates (Lawvere's
  diagonal argument).
- **Initial/terminal characterizations.** Initial ⇔ empty; terminal ⇔ inhabited subsingleton; on
  `Prop`, initial ⇔ refuted, terminal ⇔ proved.
- **Indiscernibility.** Subsingleton ⇔ only the identity endomap ⇔ no property distinguishes.
- **Incompatibility semantics** (Paper I): entailment from incompatibility is refinement into
  double negation.
- **The decidable island.** `Code` (types from `Empty` by `→`) is exactly two-valued, decided by a
  computed `Bool`; negation is an exact involution there.

### 1.2 Construction and counting
- **Potentials as subtypes**, embeddings by `Subtype.val`, refinement ⇔ embedding over the domain.
- **Isomorphism algebra** (`Isos`): identity, composition, symmetry, `⊕`/`×` congruence,
  associativity, commutativity, distributivity, units, empty types.
- **Carry** (`X ⊕ Unit`), `count n`, `Seg n`, and `Nat` as the **initial carry-algebra**
  (`foldCarry`: an axiom-free recursion principle with pointwise uniqueness).
- **Pigeonhole** (`le_of_embeds_seg`), `Embeds`, mutual embedding ⇒ isomorphism for segments.
- **Bijective arithmetic.** `Seg (m+n) ≅ Seg m ⊕ Seg n`, `Seg (a·b) ≅ Seg a × Seg b`, both
  determining the numbers; laws of arithmetic derived by swapping.
- **Finite cancellation** for covers.
- **Setoid isomorphisms** (`SIso`, `Agree`): counting up to pointwise agreement without `funext`;
  composition, inverse, pairing, conjugation (`autConj`).
- **The extensional quarantine pattern** (`Distinction/Extensional.lean`).
- **Bounded search** (`decBoundedExists`): a generic way to compute decisions over finite ranges.

### 1.3 Arithmetic
- Axiom-free `Nat` toolkit (`mul_assoc'`, `add_mul'`, `mul_self_inj'`, cancellation, …).
- **Integers** (`Isometric`, `zadd`, `zmul`, `zneg = xch`, `zle`): ordered commutative ring.
- **Rationals** (`Frac`, `SFrac`): ordered field as a setoid; exchange = negation (fixing 0) and
  reciprocal (fixing 1); share map fixing ½.
- **Division with remainder**, computed and unique; `Divides` decidable.
- **Primes**: decidable (`decIsPrime`), infinitely many, Euclid's lemma by descent, unique
  factorization by multiplicities.
- **Factorials** as counts of self-isomorphisms (`autSeg`, `aut_size_unique`).
- **Gaussian rationals** (`GQ`): a field; the quarter turn is a mediation by definition; `±i` are
  the only square roots of `−1`.

### 1.4 Method
- `scripts/audit.sh` (build, comment-stripped token scan, per-declaration `collectAxioms`), the
  inventories, the name check, `CLAIMS.md` with fit verdicts, independent read-only audits.

---

## 2. Open problems

Each with what is missing, why it matters, and an honest difficulty estimate
(S small, M medium, L large, XL very large).

### 2.1 Closing gaps in what is already claimed
1. **Unique factorization "up to order"** (S–M). Lean proves equal multiplicities. A hand-made
   permutation predicate and "equal counts ⇒ permutation" would restore the classical phrasing.
   Core's `List.perm_iff_count` uses `Classical.choice`, so it must be built.
2. **Zero-axiom Paper I** (S–M). Several Paper I results use `propext` only because they state
   equalities of propositions (e.g. `swapped_with_arrow_iff`). Restating them with `↔` could make
   Papers I and II entirely axiom-free except the quarantined `funext` forms.
3. **Not-onto ⇒ something excluded** (by design Missing). Equivalent to a weak excluded middle
   (`exists_not_of_not_surjective_imp_wem`); stays Missing, but deserves a short paper remark.
4. **Universe transport** (M). Results hold per universe level. Proving that the constructions are
   invariant under `ULift` (an axiom-free transport) would make the "schema over all levels"
   precise.

### 2.2 The registers as structures
5. **A theory of registers** (M). "Register" is still prose. A candidate formal notion: a preorder
   with an order-reversing involution (the exchange). Then:
   - *Uniqueness theorem (S):* in a **linear** order, an order-reversing involution has at most one
     fixed point (if `a ≤ b` are fixed, reversal gives `b ≤ a`).
   - *Existence* depends on divisibility (halves): it fails on `Bool`, on `Prop` (not linear;
     no fixed point at all), and on the integers for `x ↦ 1 − x`; it holds for `x ↦ −x` (0),
     reciprocal on positive rationals (1), share `s ↦ 1 − s` (½).
   - This would unify 0, 1 and ½ as one theorem with three instances, and explain *why* `Prop` has
     no fixed point (non-linearity) while the arithmetic registers do.
6. **The radial register as more than its support** (M). The outward order sees only support; maps
   (isomorphism of cross-readings) see the ratio. Open: a native order on types, defined from
   maps, whose restriction to covers is exactly the ratio order of the rationals.

### 2.3 Arithmetic continuation
7. **Exponentiation is self-relation** (S–M; recommended next). `Seg m → Seg n` up to pointwise
   agreement corresponds to `Seg (n^m)`. This closes the loop with Paper II:
   - the first reduction `Empty → Empty ≅ Unit` *is* `0^0 = 1`;
   - the Boolean binary of `Code` *is* exponentiation over `{0, 1}` (`b^a` is the implication
     truth table);
   - `⊕`, `×`, `→` become `+`, `·`, `^`, all from Lean's type formers.
8. **Counting potentials** (S–M; conceptually central). Decidable reductions of `Seg n`
   (`Seg n → Bool`) number `2^n`. But `Prop`-valued reductions of even `Seg 1` are all of `Prop`
   (`unit_pred_iso_prop`), which is not finitely enumerable constructively. So: *the potentials
   of a finite cover can be counted exactly when they are decided; the spectrum is what keeps
   potential from being counted.* A theorem linking Paper I's potential to counting.
9. **Modular arithmetic** (M). `ℤ/n` as a setoid via division with remainder; Fermat's little
   theorem by counting (orbits of a self-isomorphism), Wilson's theorem via factorials.
10. **Sums of two squares via an exchange** (M–L; striking). Zagier's proof that every prime
    `p ≡ 1 (mod 4)` is a sum of two squares: an involution on the finite set
    `{(x, y, z) : x² + 4yz = p}` has exactly one fixed point, so the set has odd size, so the
    involution `(x, y, z) ↦ (x, z, y)` has a fixed point. Finite, decidable, axiom-free-feasible,
    and it is *literally* a theorem about fixed points of exchanges. It also says which primes
    split in the doubled register (`GQ`): a bridge between module 22 (primes) and 24–26
    (mediation).
11. **Gcd and Bézout** (S–M), constructively; not needed so far but standard infrastructure.

### 2.4 Doubling and the octonionic cap (outline modules 12–13)
12. **Self-doubling** (needs the user's definition). The user's reading: each pole of the binary has
    a presentation in its own register and in the other, giving the binary applied to itself.
    Candidate formal anchors: `Seg 4 ≅ Seg 2 × Seg 2` (`decomposable_four`), `Bool → Bool`,
    and the Cayley–Dickson step `GQ = Q × Q` (one doubling).
13. **Cayley–Dickson over the rationals** (L). Quaternions (non-commutative), octonions
    (non-associative, alternative), sedenions (zero divisors). Feasible: definitions; explicit
    non-commutativity and non-associativity witnesses; an explicit sedenion zero divisor (a finite
    rational computation). Heavy: norm multiplicativity (Euler four-square, Degen eight-square
    identities) by hand. Out of reach: Hurwitz's theorem. The user must choose which property
    "closes at the cap" means.
14. **"Self-relational closure must carry"** (outline 14; needs the user's definition). Relate to
    the carry of module 15.

### 2.5 The continuum and the complex register
15. **The halving tower** (M). Dyadic rationals; density; the share map's fixed point ½ as the
    first halving.
16. **Constructive reals** (XL). Regular Cauchy sequences of rationals with explicit modulus,
    equality as a setoid, apartness instead of decidable equality, field operations, order,
    completeness, Archimedean property. Note the tension with ARD's ethos of *computed decisions*:
    equality of reals is not decidable, so "registers" over the reals must use apartness.
17. **The minimal host for mediation** (L, after 16). Precise candidate: an ordered field has no
    square root of `−1`; adjoining one gives a field in which `±i` are the only square roots; this
    is the smallest such extension. The rational version is done (24–26).
18. **Fundamental theorem of algebra** (XL; probably out of scope). Constructive versions exist but
    are long.

### 2.6 Philosophy-facing formalizations
19. **Lawvere's adjoint modalities** (L). ARD has the objects and arrows of nothing/being and the
    passage `0 → X → 1`. The unity of opposites as an adjunction `∅ ⊣ *` needs a minimal internal
    category theory on types (functors, natural transformations up to pointwise agreement).
20. **Modal incompatibility semantics** (M). Paper I mechanizes non-modal incompatibility
    entailment; the Brandom–Aker S5 construction is the next layer, constructively.
21. **Determinables and determinates** (M). Johnson's determinable/determinate relation as
    refinement chains with mutual exclusion at each level; the binary and the primes as examples
    of "minimal determinates".

---

## 3. Opportunities

1. **An axiom-free ring normalizer** (infrastructure, M–L). Every hand rearrangement in modules
   19–26 exists because `omega`, `ac_rfl` and `Nat.mul_assoc` carry axioms. A small verified
   normalizer for commutative semiring expressions over `Nat`, by reflection and proved
   axiom-free, would remove most proof effort for Cayley–Dickson norms, reals, and number theory.
   It is the single highest-leverage investment.
2. **The arithmetic of type formers.** Exponentiation (2.3.7) completes `+ · ^` as `⊕ × →` and ties
   arithmetic back to the first reduction and the binary: a strong closing section for Paper III.
3. **One theorem for 0, 1, ½** (2.2.5): the framework's "fixed point of the exchange" as a single
   order-theoretic statement with instances, and a principled reason `Prop` has none.
4. **Counting potential** (2.3.8): a precise sense in which potential is countable only when
   decided, connecting Paper I to arithmetic.
5. **Exchanges that find primes** (2.3.10): a thematically perfect, finite showcase theorem.
6. **Zero-axiom ARD** (2.1.2): a clean headline ("no axioms at all outside a quarantined file")
   for Paper III.
7. **Reproducibility.** Continuous integration running `scripts/audit.sh` on every push (e.g.
   GitHub Actions), a Lake package for others to import, and a frozen release tag per paper.
8. **Papers.** Paper III: exponentiation, counting potential, factorials, the doubled register and
   its exactly two mediations, the register theorem, and (if built) Zagier. Paper IV: the halving
   tower, constructive reals, the complex register, Cayley–Dickson and the cap.

---

## 4. Risks and limits

- **The interpretation gap.** Theorems are about Lean's types; the metaphysical reading is prose.
  Every paper must keep saying so.
- **Cost of hand arithmetic.** Without a normalizer, each algebraic identity costs disproportionate
  effort and invites errors in statements; see Opportunity 1.
- **Constructive analysis loses decidability.** The reals will not support the "computed decision"
  pattern used so far; the framework's vocabulary must adapt (apartness).
- **Overclaiming.** Both independent audits found wording that outran the Lean. Audit every new
  paper section.
- **Concurrent sessions.** Two sessions have edited `~/ARD` at the same time. Commit often, and
  check `git status` and the audit before building on others' changes.
- **Lean version drift.** Several pitfalls are version-specific (e.g. `Decidable` as a structure).
  Pin the toolchain per paper release.

---

## 5. Suggested sequencing

| Horizon | Work |
|---|---|
| Next | Exponentiation as self-relation (2.3.7); counting decided potentials, `2^n` (2.3.8); the register fixed-point theorem (2.2.5); zero-axiom restatement of Paper I's `propext` uses (2.1.2) |
| Then | Axiom-free ring normalizer (3.1); permutation form of unique factorization (2.1.1); modular arithmetic and Fermat's little theorem (2.3.9) |
| Then | Zagier's two-squares via an exchange (2.3.10); quaternions/octonions/sedenion zero divisor over `Q` (2.4.13), once the user fixes the meaning of the cap |
| Later | Halving tower and constructive reals (2.5.15–16); the complex register's minimality (2.5.17); Lawvere's adjunction (2.6.19) |
| Always | Agree definitions with the user first; `CLAIMS.md` rows; audit; independent review before any paper |
