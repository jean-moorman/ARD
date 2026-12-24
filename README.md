# ARD

**Logic, number, the continuum and the geometry of space, derived from how a proof assistant encodes a property — with no axiom added.**

In Lean 4 a property of `α` is a predicate `α → Prop`, and its bearers form a subtype. ARD takes
that encoding as its starting point and derives, step by step, a constructive account of
determination as negation, the structure of distinction, the arithmetic of the integers and
rationals up to unique factorization, the real and complex numbers, and a geometry: the tower of
doublings up to the octonions, the circle, and space with its rotations and solids. Every claim is a
Lean theorem in core Lean, without Mathlib, and its axiom footprint is checked by machine: outside two
small files of equality forms, and some lemmas that Lean generates and nothing here uses, no
declaration depends on any axiom (not choice, not even propositional extensionality or quotient
soundness).

What the derivation does use is named. It takes place within intuitionistic higher-order logic, with one posit, an
ambient universe of types; the computations use Lean's naturals, and unique choice suffices to
obtain such naturals from that universe. A tag on every declaration records which of these it needs.

## The path

1. **Properties and potential.** A property cuts a subtype out of its domain. `Empty` and `Unit`
   are the initial and terminal ends of a spectrum of truth values; negation exchanges them, and
   `False → True` is the one arrow it fixes. Refinement and the outward order are exact opposites.
2. **Distinction.** `Empty → Empty` is the first construction on which a property can exclude
   something. The types built from `Empty` by `→` form a decided two-valued binary, and the
   exchange of its ends has a single fixed point: share ½, difference 0.
3. **Number.** The naturals are the initial fixed point of adjoining a point; adjoining is
   counting, and `⊕ × →` on finite types are `+ · ^`. Then the integers and rationals, division,
   the primes and the fundamental theorem of arithmetic; factorials, the Gaussian rationals,
   `ℚ(√5)` and the golden ratio. Deciding is counting: the properties of a finite type become a
   number exactly when they are decided.
4. **Means and the continuum.** A mediator of a pair is a fixed point of the exchange that swaps
   it: an arithmetic mean in the additive register, a geometric mean in the multiplicative one.
   Repeated halving inserts arithmetic means and completes to the real line; repeated square
   roots insert geometric means. The exponential joins the two as an isomorphism
   `(ℝ, +) ≅ (ℝ>0, ×)`, and its inverse, the logarithm, is built as a Dedekind cut whose
   locatedness is decided. The geometric mean of the golden ratio and its conjugate is `i`, and
   the complex numbers are the universal ring extending the reals by it.
5. **Doubling and halving.** Pairing a ring with itself, with the reversal (conjugation) twisted in, takes the
   reals to the complex numbers, the quaternions and the octonions; each doubling loses something for good, and
   the sum of squares stays multiplicative exactly up to the octonions. Halving a turn again and
   again gives every angle, `2π` as a length, the circle as a line with its whole steps identified,
   and winding numbers.
6. **Space from reversal.** Space is what conjugation negates in the quaternions. Enclosing a center
   takes corners at both ends of every direction, so at least four; four corners as opposed to each
   other as they can be are exactly the regular tetrahedron; reversing one direction and then another is a turn; and
   the figures that the tetrahedron's turns make from a point, and reversal keeps, are Fuller's jitterbug.
7. **Sums of squares.** Every prime `4k + 1` is a sum of two squares (by Zagier's involution and by the
   Gaussian integers), every natural is a sum of four (by descent and by the Hurwitz quaternions), and the sums
   of two squares are characterized.

## Layout

| Path | Contents |
|---|---|
| `Potentiality/` | Paper I: properties as reductions of potential; the spectrum; prior, posterior and their exchange |
| `Distinction/` | Paper II, first part (no `Nat`): the first reduction, the minimal binary, couplings |
| `NumberTheory/15–23` | Paper II, second part: counting, `+`, `·`, the weld, integers, rationals, primes |
| `NumberTheory/24–31` | Paper III: factorials, the doubled register, exponentiation, deciding as counting, mediators, the golden binary |
| `NumberTheory/32–42` | Paper IV: the dyadic tower, the reals, apartness, completeness, square roots, the complex register, the exponential and logarithm |
| `Geometry/43–46`, `74` | Paper V: self-doubling, the octonions as its cap, the Hopf map, the unending tower |
| `Geometry/09`, `47–54` | Paper VI: points and lines, halving a turn, arc length, angles, path lifting and winding |
| `Geometry/55`, `58–60`, `68`, `69`, `72`, `75–79` | Paper VII: space, enclosing a center, the tetrahedron, turns, the jitterbug |
| `Geometry/61–66` | Sums of two and of four squares (paper to come) |
| `Geometry/56`, `57`, `67`, `70`, `71`, `73` | Polyhedra; the integral mediators; mediators and covers |
| `NumberTheory/` (unnumbered) | Tools: isomorphisms, a verified ring normalizer, rational and real order |
| `paper/`, `paper2/` … `paper7/` | Preprints I–VII (LaTeX), each with a generated declaration inventory; `paper9/` is a parked draft |
| `CLAIMS.md` | Every claim in the framework's words, the Lean declarations that state it, and how closely they fit |
| `scripts/` | The audit: source scan, axiom footprint of every declaration, `Nat`-freeness before it is derived, commitment tags |

Modules are numbered in build order, and their file names state their claim
(e.g. `NumberTheory/42_TheContinuaOfTheTwoRegistersAreOne.lean`); each opens with a summary of
what it proves.

## Building and checking

```sh
lake build              # Lean v4.37.1 (pinned in lean-toolchain); no other dependencies
./scripts/audit.sh      # build, forbidden-token scan, axioms of every declaration
```

The audit fails unless every declaration's axioms lie within `{propext, Quot.sound}`; in practice
only the two `Extensional` files use them, to restate axiom-free pointwise theorems as equalities
(besides injectivity lemmas that Lean generates for structures, which nothing uses).

## Method

Constructive throughout: no excluded middle, and every case split is on a computed decision.
Numbers built from pairs or sequences are setoids rather than quotients; functions are compared
pointwise. Individual theorems are standard mathematics; what the project contributes is the
derivation path from a kernel's encoding of properties, the constructive sharpening, and the
audited, axiom-free status.

## Papers

- I. *Determination as Negation from a Proof Assistant's Kernel*
- II. *The Structure of Distinction from a Proof Assistant's Encoding of Properties*
- III. *Number from Distinction: Elementary Arithmetic Without Axioms in Constructive Type Theory*
- IV. *Arithmetic and Geometric Means: From Repeated Halving to the Real Line, the Exponential, and the Complex Numbers*
- V. *Self-Doubling, from the Reals to the Octonions: An Axiom-Free Formalization in Lean 4*
- VI. *The Circle from Halving: Angle, Arc Length and Winding Without Axioms in Lean 4*
- VII. *Space from Reversal: Enclosure, the Tetrahedron and the Jitterbug Without Axioms in Lean 4*

Preprints in preparation. Individual theorems are standard mathematics, and each paper says what earlier work it found.

## License

GPL-3.0 (see `LICENSE`).
