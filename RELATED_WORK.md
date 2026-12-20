# Related work (draft)

**Status of references.** Entries marked † were located by web search for this draft. Entries
marked ‡ are cited from memory and must be checked (title, venue, year, pages) before
submission. Where a claim about a work rests on a secondary summary, this is said explicitly.

## Positioning

The development derives a small metaphysics of determination as negation from Lean 4's built-in
encoding of properties. It uses only core Lean, no axioms beyond `propext` and `Quot.sound` (most
results use none), and no premises stated in prose. The resulting picture — properties as
reductions, no properties as the maximum, undifferentiated states as truth values with `Empty`
and `Unit` as initial and terminal extremes joined by the forced map `Empty → Unit` — is
**not mathematically new**. Its individual theorems are standard in type theory, topos theory
and intuitionistic logic, and its overall shape is Lawvere's categorical reading of Hegel's
being and nothing. The contribution is threefold:

1. **Method.** The claims are derived from a proof assistant's kernel rather than postulated in
   an embedded object theory, and an automated audit enforces this.
2. **Constructive precision.** Working without excluded middle exposes where the classical
   picture holds exactly and where it weakens. These points are not foregrounded in the
   categorical literature.
3. **A mechanized diagnosis of incompatibility semantics.** Entailment defined from
   incompatibility is exactly refinement into the double negation. This makes precise, and
   machine-checks, a diagnosis previously stated informally by Peregrin.

## 1. Determination as negation

Spinoza's dictum *determinatio est negatio* (Letter 50) ‡ and Hegel's treatment of
determinateness in the *Science of Logic* ‡ are the philosophical antecedents of 00: a
property's content is what it excludes. W. E. Johnson's distinction between determinables and
determinates (*Logic*, Part I, 1921) ‡ matches 00's examples. Determinates under a common
determinable (even/odd under parity) exclude one another. Our contribution here is to show that
this exclusion structure need not be postulated. It is Lean's `¬ p := p → False` acting on
`Prop`-valued predicates, and proof irrelevance is what makes properties restrict rather than
enrich (`potential_val_injective` vs. `sigma_unit_bool_fst_not_injective`).

## 2. Lawvere: nothing, being, becoming

Lawvere proposed that the initial and terminal objects of a category correspond to Hegel's
*nothing* and *being*. In a topos they are related by the adjoint pair of modalities ∅ ⊣ 1, and
"becoming" is the passage 0 → X → 1 through any object X (Lawvere 1991 ‡; 1992 †; 1994 ‡; 1996 ‡;
summarized on the nLab pages *unity of opposites* † and *category of being* †). Schreiber's
nLab *Science of Logic* † and the associated nForum discussions † extend this into a dictionary
between the *Logic* and homotopy type theory, reading being as the unit type and nothing as the
empty type. That dictionary is a forum proposal, not settled text.

Our 03, 04 and 06 realize the objects-and-arrows part of this picture in core Lean:

- `isInitial_iff`, `isTerminal_iff` and the isomorphism results characterize Empty and Unit as
  the *only* initial and terminal types up to isomorphism.
- `factorization` places every type on `Empty → X → Unit`.
- `nonempty_iso_empty_iff` and `nonempty_iso_unit_iff` say when a type collapses onto either end.

We do **not** formalize the adjoint modality ∅ ⊣ 1 itself. Core Lean has no category theory;
Mathlib's `CategoryTheory` library would be the natural setting.

What the constructive setting adds to Lawvere's picture:

- The truth values strictly between the two ends do not collapse onto them without excluded
  middle (`eq_false_or_eq_true_iff_em`), yet none can be exhibited as neither
  (`not_ne_false_and_ne_true`, `not_neither_plift`).
- Negation exchanges the two ends exactly but is lossy in the interior (`not_not_eq_iff_em`).
- The map 0 → 1 is the unique map that negation, acting on maps, sends to itself; among the
  pairs negation swaps, its direction is what selects (False, True) (`swapped_with_arrow_iff`).
- Initiality yields an isomorphism to Empty outright, but terminality yields one to Unit only
  given a point, because Lean has no unique choice (`isoEmptyOfIsInitial` vs.
  `nonempty_iso_unit_of_isTerminal`).
- The "outward" order (what a type maps to) and the refinement order are exact opposites on
  truth values (`outward_prop_iff`), but only one-directionally on domains
  (`not_forall_outward_imp_refines`).

## 3. Type-theoretic and topos-theoretic background

Every individual theorem has a standard counterpart. We claim none as new.

- Σ-types over families of mere propositions are embeddings; propositional truncation; terminal
  types are contractible (*Homotopy Type Theory*, Univalent Foundations Program, 2013 ‡).
- `Prop` as Lean's subobject classifier; subobjects of 1 are truth values; a topos is Boolean
  iff Ω ≅ 1 + 1 (e.g. Johnstone, *Sketches of an Elephant*, 2002 ‡).
- The double-negation translation and the regular elements of a Heyting algebra (Glivenko 1929 ‡).
- Mathlib counterparts: `Subtype.val_injective`, `Trunc`, `CategoryTheory.Limits.IsInitial` and
  `IsTerminal`. We deliberately avoid them to keep the development within core Lean.

## 4. Computational metaphysics

Computational metaphysics has mostly proceeded by *embedding* a metaphysical theory in a prover
and *postulating* its axioms:

- Fitelson and Zalta's work on object theory in Prover9 (2007 ‡).
- Oppenheimer and Zalta's computationally discovered simplification of the ontological argument
  (2011 ‡).
- Benzmüller and Woltzenlogel Paleo's automation of Gödel's ontological argument in higher-order
  provers (2014 ‡).
- The shallow semantic embedding of object theory in Isabelle/HOL (Kirchner, Benzmüller and
  Zalta 2019 †‡), culminating in Kirchner's *Computer-Verified Foundations of Metaphysics*
  (2024; secondary publication 2025) †.
- Stanford's Computational Metaphysics project page † surveys the programme.

Our approach differs in kind. No metaphysical axiom is added. Each thesis is a theorem about the
prover's own encoding of properties, and an automated audit rejects any dependence beyond Lean's
built-in `propext` and `Quot.sound`. The cost is that the philosophical reading — that the
encoding is faithful to properties as such — sits outside the formal system and must be argued
for (see *Limits* below). Philosophy formalized in Lean 4 specifically is sparse: our searches
found one recent unreviewed preprint (on Spinoza's *Ethics*, Part I), which we have not assessed.

## 5. Incompatibility semantics

Brandom, with Aker, defines entailment from incompatibility: P entails Q iff everything
incompatible with Q is incompatible with P (*Between Saying and Doing*, 2008, ch. 5 and
appendices ‡). The resulting logic is classical, with S5 modalities. The technical literature is
analytical rather than mechanized:

- Fermüller's critical remarks (2009 †) and Fermüller and Hafner's analysis of the S5
  construction (2022 †).
- Restall's result that double-negation introduction is a law of incompatibility-defined
  negation exactly when incompatibility is symmetric (Restall 2000 ‡, as presented by
  Simonelli †); Berto's argument from symmetry, and Simonelli's defence of symmetry †.
- Peregrin's diagnosis, known to us here from secondary summaries †: the logic most naturally
  arising from incompatibility is intuitionistic, and Brandom and Aker obtain classical negation
  because of their method, not because of incompatibility itself (Peregrin, "Logic as based on
  incompatibility" ‡ — primary text not checked).

We found no proof-assistant formalization of incompatibility semantics.

**Module 05** gives one, over an intuitionistic metatheory, with `Incompat` derived from Lean's
`¬` rather than postulated:

- Incompatibility of two predicates is symmetric (`incompat_pair_comm`), consistent with
  Restall's condition.
- `fun x => ¬ Q x` is the weakest predicate incompatible with `Q`
  (`incompat_pair_iff_refines_not`): Brandom and Aker's "minimal incompatible" negation is
  Lean's `¬`.
- `IncompatEntails P Q ↔ Refines P (fun x => ¬¬ Q x)` (`incompatEntails_iff`).
- Incompatibility entailment coincides with refinement exactly when double-negation
  elimination holds (`incompatEntails_eq_refines_iff_dne`), and it cannot distinguish `P` from
  `¬¬P` or `Q` from `¬¬Q`.

All of these use no axioms. This sharpens Peregrin's diagnosis into a theorem. The
classicality enters precisely at the step that defines entailment from incompatibility, and it
enters exactly as double negation: on an intuitionistic base, that definition sees only the
`¬¬`-shadow of refinement.

Mathematically, `incompatEntails_iff` is an immediate consequence of the self-adjointness of
Heyting negation (¬Q ≤ ¬P ⟺ P ≤ ¬¬Q). The novelty, if any, lies in identifying Brandom's
definition with that fact and machine-checking it, not in the algebra. We have not found it
stated in this form for incompatibility semantics, but a targeted search of the Peregrin,
Restall and Berto literature is needed before claiming priority.

## Limits to state in the paper

- **The interpretive step.** Defining `Potential P := {x // P x}` removes the interpretive
  premise from the formal chain but not from the argument. That the theorems concern
  *potential*, rather than merely subtypes, is a philosophical reading of the definitions.
- **No absolute maximum.** Results are universe-polymorphic schemata; no domain lies above all
  universe levels.
- **Lawvere's adjoint modality is not formalized**, only its objects and arrows.
- **The analysis of incompatibility is semantic only.** Brandom's pragmatic and normative
  apparatus is not modelled.

## References

† located by search for this draft; ‡ from memory, verify before submission.

- Benzmüller, C., Woltzenlogel Paleo, B. (2014). Automating Gödel's ontological proof of God's existence with higher-order automated theorem provers. *ECAI 2014*. ‡
- Brandom, R. (2008). *Between Saying and Doing*. Oxford UP. Ch. 5 and appendices (with A. Aker). ‡
- Fermüller, C. G. (2009). Critical remarks on Brandom's incompatibility semantics. † <https://www.logic.tuwien.ac.at/staff/chrisf/static/fermueller_YB09.pdf>
- Fermüller, C. G., Hafner, (2022). Revisiting Brandom's incompatibility semantics. † <https://repositum.tuwien.at/bitstream/20.500.12708/150211/1/Fermueller-2022-Revisiting%20Brandoms%20Incompatibility%20Semantics-ao.pdf>
- Fitelson, B., Zalta, E. N. (2007). Steps toward a computational metaphysics. *Journal of Philosophical Logic* 36. ‡
- Glivenko, V. (1929). Sur quelques points de la logique de M. Brouwer. ‡
- Johnson, W. E. (1921). *Logic, Part I*. Cambridge UP. ‡
- Johnstone, P. T. (2002). *Sketches of an Elephant*. Oxford UP. ‡
- Kirchner, D. (2024/2025). Computer-verified foundations of metaphysics. *KI – Künstliche Intelligenz*. † <https://fis.uni-bamberg.de/bitstreams/d55c9632-7ce6-4db6-8b86-c53ef5458826/download>
- Kirchner, D., Benzmüller, C., Zalta, E. N. (2019). Computer science and metaphysics: a cross-fertilization. *Open Philosophy* 2. †‡
- Lawvere, F. W. (1991). Some thoughts on the future of category theory. *LNM* 1488. ‡ (nLab summary † <https://ncatlab.org/nlab/show/Some+Thoughts+on+the+Future+of+Category+Theory>)
- Lawvere, F. W. (1992). Categories of space and of quantity. † <https://lawverearchives.com/wp-content/uploads/2024/12/1992-categories-of-space-and-quantity.pdf>
- Lawvere, F. W. (1994). Cohesive toposes and Cantor's "lauter Einsen". *Philosophia Mathematica*. ‡
- Lawvere, F. W. (1996). Unity and identity of opposites in calculus and physics. *Applied Categorical Structures* 4. ‡ (nLab † <https://ncatlab.org/nlab/show/Unity+and+Identity+of+Opposites+in+Calculus+and+Physics>)
- nLab. *Unity of opposites* † <https://ncatlab.org/nlab/show/unity+of+opposites>; *Category of being* † <https://ncatlab.org/nlab/show/category+of+being>; *Science of Logic* † <https://ncatlab.org/nlab/show/Science+of+Logic>; nForum discussions † <https://nforum.ncatlab.org/discussion/5586>, <https://nforum.ncatlab.org/discussion/5382/Science+of+Logic>
- Oppenheimer, P. E., Zalta, E. N. (2011). A computationally-discovered simplification of the ontological argument. *Australasian Journal of Philosophy* 89. ‡
- Peregrin, J. Logic as based on incompatibility. ‡ (diagnosis known from secondary summaries †; primary text not checked)
- Restall, G. (2000). Defining double negation elimination. *Logic Journal of the IGPL* 8. ‡
- Simonelli, R. Why must incompatibility be symmetric? † <https://sites.pitt.edu/%7Erbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Simonelli%20Why%20Must%20Incompatibility%20Be%20Symmetric.pdf>
- Stanford Computational Metaphysics. † <https://mally.stanford.edu/cm>
- Univalent Foundations Program (2013). *Homotopy Type Theory*. ‡
