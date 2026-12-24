# Framework claims → Lean statements

Each row pairs a framework claim with the Lean declaration(s) that formalize it.
All declarations live in namespace `Potentiality`; `./scripts/audit.sh` checks that every one
uses at most `propext` and `Quot.sound`, with no `Classical`. Since 2026-12-20, modules 00–06 use
**no axioms**: each claim is stated with `↔` in place of equality of propositions and with
agreement at every point in place of equality of functions. The equality forms, under their
original names, are in `Potentiality/Extensional.lean`, the only Part I file with a named
declaration that uses `propext` or `Quot.sound` (Lean's generated, unused `Iso.mk.injEq` aside);
they are cited below as "(Ext)".

**Fit legend**

- **Exact**: the Lean statement says what the claim says.
- **Partial**: the Lean statement covers part of the claim, or only under a stated restriction.
- **Differs**: the Lean statement establishes something different from the claim as worded.
- **Missing**: no Lean statement.

**Tag legend** (commitments, `REFOUNDATION.md` §1; generated, do not edit by hand: run
`lake env lean scripts/Commitments.lean > scripts/commitments.tsv`, then
`python3 -I scripts/tag_claims.py scripts/commitments.tsv CLAIMS.md`). The join over the row's
declarations of what they reach, through statements, definitions and proofs:

- **L**: logic only (predicates, `Prop`, `→ ∧ ∨ ∃ ∀`, `Empty`, `Unit`, `⊕`, `×`; types only as
  schematic parameters). Valid in every topos.
- **A**: a universe used as a term (quantifying over types inside a statement, a type computed
  from data such as `count n` or `Code.eval c`, equality of types). Valid in every topos with a
  universe closed under `Empty`, `Unit`, `⊕`, `×`, `→`.
- **N**: a recursive data type (`Nat`, `Code`, …), a numeral, or recursion on `Acc`. Valid in
  every topos with a natural numbers object; given A, in every topos (module 14, unique choice).
- **K**: Lean's primitive `Quot` (valid in toposes: effective quotients and unique choice).
- **X**: `propext`/`Quot.sound`. Equality forms in the `Extensional` files are left out of a
  row's join when the row also cites other declarations.
- **—**: the row cites no declaration.

**Global scope of every row.** A *property* is a predicate `P : α → Prop` on a fixed domain
`α : Sort u`. *Potential* is `Potential P := {x // P x}` (`potential_def`). Results are
universe-polymorphic: they hold at every level `u`, but no statement ranges over all levels at
once.

**Schema.** Constructive: a spectrum of undifferentiated states, one per `p : Prop`, with
`False ≅ Empty` and `True ≅ Unit` as the extremes. *Prior* means initial; *posterior* means
terminal.

---

## Revised outline (agreed wording)

**00 — Properties are reductions of potential.**
A property `P` on a domain `α` leaves open `Potential P`, which embeds into `α`. It strictly
reduces `α` when it excludes an inhabitant, and a property that excludes nothing is no
property. Exclusion is Lean's own `¬`. The state with no properties is coherent exactly when
the domain is not refutably empty (`¬¬ Nonempty α`).

**01 — To have no properties is the state of maximal potential.**
On every domain, `fun _ => True` is the unique maximum under refinement, and its potential is
the whole domain. This holds for each domain and each universe level; there is no domain above
all levels. At the level of claims, "excludes nothing" determines a claim only up to double
negation (`¬¬ q`).

**02 — Subsingletons bear no distinguishing properties, since they support only the identity map.**
Supporting only the identity map, having no property that distinguishes two inhabitants, and
being a subsingleton are equivalent. Empty and Unit are subsingletons. Erasing all distinctions
from a domain yields a subsingleton, which maps to the truth value `Nonempty α`.

**03 — Empty is trivial / vacuously total; Unit is non-trivial / integrally total.**
Every predicate holds throughout Empty and all of them coincide; every predicate on Unit is
constant, and Unit's predicates are all of `Prop`. The undifferentiated states form a spectrum,
one per truth value, with `Empty ≅ False` (prior) and `Unit ≅ True` (posterior) as its extremes.
Constructively the spectrum does not collapse to its extremes (that would be excluded middle),
yet no state is provably neither: the interior is undecided, not a third value.

**04 — Prior and posterior are exchanged.**
Empty is initial and Unit is terminal, and up to isomorphism only they are: initial means
empty, terminal means inhabited subsingleton. They are the maxima of two orders that are exact
opposites on the spectrum: Unit by refinement, Empty outwardly. On domains, refinement implies
the reversed outward order but not conversely, because the outward order sees only whether
something remains. Negation exchanges Empty and Unit exactly; in the interior of the spectrum
the exchange loses information. On the spectrum, the arrow Empty → Unit is the unique arrow
fixed by the exchange; its direction is what distinguishes prior from posterior among the pairs
the exchange swaps.

**05 — Entailment defined from incompatibility is refinement into double negation.**
Incompatibility of two properties is symmetric, and `¬ Q` is the weakest property incompatible
with `Q`. Defining entailment from incompatibility ("everything incompatible with `Q` is
incompatible with `P`") yields exactly refinement into `¬¬ Q`. On any inhabited domain it coincides
with refinement iff double-negation elimination holds, and it cannot distinguish a property from its double
negation: the classicality of incompatibility-defined entailment enters exactly as `¬¬`.

**06 — Every type lies between Empty and Unit.**
Every type `X` lies on the forced maps `Empty → X → Unit`, whose composite is the arrow. `X`
collapses onto the prior iff it is empty, and onto the posterior iff it is an inhabited
subsingleton. On the spectrum, no state is provably collapsed onto neither.

---

## 00 — Properties are reductions of potential

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| A property reduces its domain | `potential_val_injective` | Exact | L | `Subtype.val : Potential P → α` is injective. Uses no axioms; relies on definitional proof irrelevance. |
| The reduction is not true by definition | `sigma_unit_bool_fst_not_injective` | Exact | L | The same claim can fail for `Type`-valued families, so it depends on `P` being `Prop`-valued. It does not always fail: `sigma_unit_unit_fst_injective`. |
| Excluding something strictly reduces | `potential_val_not_surjective_of_not` | Exact | L | `¬ P a` → `val` is not surjective. |
| A property that reduces nothing is no property | `forall_of_val_surjective`; equality form `pred_eq_true_of_val_surjective` (Ext) | Exact | L | `val` surjective → `P` holds everywhere; as an equality, `P = fun _ => True` (`propext`, `funext`). |
| Not being onto means something is excluded | none; `exists_not_of_not_surjective_imp_wem` | Missing (by design) | A | The converse "not surjective → `∃ a, ¬ P a`" is not constructively provable: as a schema over predicates on types it implies weak excluded middle (`exists_not_of_not_surjective_imp_wem`, no axioms). "Reduction" is witnessed by an excluded inhabitant, never inferred from a failure of surjectivity. |
| Assigning a further property reduces further | `refines_and_left` | Exact | L | `fun x => Q x ∧ P x` refines `Q`. |
| The order on states is "excludes at least as much" | `refines_def`, `refines_iff_exists_map` | Exact | L | Pointwise implication ⇔ an embedding of potentials that commutes with `val`. |
| Exclusion is native, not postulated | `incompat_def`, `Incompat.mono` | Exact | L | Built from `¬ p := p → False`. Persistence is a theorem. |
| The no-property state is coherent iff the domain is not refutably empty | `not_incompat_empty_iff` | Exact | L | `¬ Incompat (fun _ => False) ↔ ¬¬ Nonempty α`. |

## 01 — To have no properties is the state of maximal potential

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The no-property state is above every state | `refines_true`, `exists_map_potential_true` | Exact | L | Every `P` refines `fun _ => True`. |
| It is the *unique* maximum | `forall_of_forall_refines`; equality form `eq_true_of_forall_refines` (Ext) | Exact | L | A predicate refined by every predicate holds everywhere, i.e. agrees with `fun _ => True` at every point (no axioms); as an equality it uses `propext` and `funext`. |
| Its potential is the whole domain | `potential_true_iso`, `potential_true_val_surjective` | Exact | L | `{x : α // True} ≅ α`. |
| This holds per domain and per universe level | `anyThing_def`, `anyThing_of_def`, `anyThing_extend_def`, `AnyThing.extend_of` | Exact | A | Every predicate on a `Type u` extends to `Σ α : Type u, α`. See known limit 1. |
| At the level of claims, "excludes nothing" determines a claim only up to `¬¬` | `forall_imp_false_imp_not_iff_not_not` | Exact | L | `(∀ p, (q → p → False) → ¬ p) ↔ ¬¬ q`. |

## 02 — Subsingletons bear no distinguishing properties, since they support only the identity map

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Empty and Unit support only the identity map | `forall_apply_eq_self_iff_subsingleton` + core `instSubsingletonEmpty`, `instSubsingletonPUnit`; equality form `forall_eq_id_iff_subsingleton` (Ext) | Exact | L | Every endomap agrees with `id` at every point (no axioms); as an equality of maps, with `funext`. |
| They bear no distinguishing properties | `forall_pred_imp_iff_subsingleton` | Exact | L | No predicate separates two inhabitants. They still bear predicates: Unit bears all of `Prop` (`unit_pred_iso_prop`), Empty exactly one up to agreement at every point (`empty_pred_iff`). |
| "Since": only the identity ⇔ no distinguishing property | `forall_apply_eq_self_iff_subsingleton`, `forall_pred_imp_iff_subsingleton` | Exact, stronger | L | Both are equivalent to `Subsingleton`, so the "since" holds in both directions. |
| Empty and Unit are the extremes of the subsingleton spectrum, not all of it | `prop_iso_empty_or_unit_iff_em` (06), `iff_false_or_iff_true_iff_em` (03); equality form `eq_false_or_eq_true_iff_em` (Ext) | Exact | L | "Every proposition is isomorphic to Empty or to Unit" ⇔ excluded middle (no axioms), which the constructive schema does not assume. |
| Erasing distinctions yields a subsingleton that maps to `Nonempty α` | `quot_total_lift_eq`, `nonempty_of_quot_total`, `quot_total_imp_false_iff`; `quot_total_subsingleton` (Ext) | Exact | K | Without axioms: every map out of the quotient built by `Quot.lift` is constant. That its elements are equal needs `Quot.sound` (`quot_total_subsingleton`), because equality in a quotient does. See known limit 2 for the reverse direction. |

## 03 — Empty is trivial / vacuously total; Unit is non-trivial / integrally total

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Empty is vacuously total | `empty_forall_pred` | Exact | L | Every predicate holds of every inhabitant (there are none). |
| Empty is trivial | `empty_pred_iff`; equality form `empty_pred_eq` (Ext) | Exact | L | Any two predicates on Empty agree at every point, so ⊤ and ⊥ coincide; as an equality, with `funext`. |
| Unit is integrally total | `unit_pred_eq_const` | Exact | L | Every predicate on Unit is constant: no property holds of a proper part. Proved by `rfl` (eta for `Unit`), no axioms. |
| Unit is non-trivial | `unit_pred_iso_prop` | Exact | L | Unit's predicates are all of `Prop`. |
| Unit's reductions are the spectrum | `unit_potential_iso_plift` | Exact | L | `Potential (fun _ : Unit => p) ≅ PLift p`. |
| Empty and Unit are the extremes | `false_iso_empty`, `true_iso_unit`, `false_imp_and_imp_true` | Exact | L | `False → p → True` for every `p`. |
| Prior is initial, posterior is terminal | `isInitial_empty`, `isTerminal_unit` (04) | Exact | A | Exactly one map `Empty → X` and exactly one map `X → Unit`, for every `X`, up to agreement at every point (as equality of maps, with `funext`: `isInitial_iff_unique_eq`, Ext; into `Unit` even by `rfl`). |
| Initiality and terminality identify the extremes uniquely | `isInitial_iff`, `isoEmptyOfIsInitial`, `isTerminal_iff`, `nonempty_iso_unit_of_isTerminal` (04) | Exact | A | A type is initial iff it is empty, and then it is isomorphic to `Empty`; it is terminal iff it is an inhabited subsingleton, and then it is isomorphic to `Unit`. No axioms. |
| On the spectrum, prior = refuted and posterior = proved | `isInitial_prop_iff`, `isTerminal_prop_iff` (04) | Exact | A | `IsInitial p ↔ ¬ p` and `IsTerminal p ↔ p`. No axioms. |
| A domain's undifferentiated state is an extreme when decided | `nonempty_iff_false_of_empty`, `nonempty_iff_true_of_point`; equality forms `nonempty_eq_false`, `nonempty_eq_true` (Ext) | Exact | L | Empty domain ↦ `False`; inhabited domain ↦ `True` (up to `↔`; as equalities, with `propext`). |
| The spectrum does not collapse constructively | `iff_false_or_iff_true_iff_em`; equality form `eq_false_or_eq_true_iff_em` (Ext) | Exact | L | Collapsing it to the two extremes ⇔ excluded middle. |
| The interior is undecided, not a third value | `not_neither_iff_false_nor_iff_true`, `not_not_iff_false_or_iff_true`; equality forms `not_ne_false_and_ne_true`, `not_not_eq_false_or_eq_true` (Ext) | Exact | L | No `p` is provably neither extreme, and `¬¬ ((p ↔ False) ∨ (p ↔ True))` holds. |

## 04 — Prior and posterior are exchanged

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Empty is initial, Unit is terminal | `isInitial_empty`, `isTerminal_unit`; `exists_unique_map_from_empty_ext`, `exists_unique_map_to_unit`; `exists_unique_map_from_empty` (Ext) | Exact | A | `IsInitial`/`IsTerminal` state uniqueness pointwise and use no axioms; maps into `Unit` are even equal, by `rfl`. With `funext` pointwise uniqueness is uniqueness as equality of maps (`isInitial_iff_unique_eq`, `isTerminal_iff_unique_eq`, Ext). |
| Only Empty is initial, only Unit is terminal, up to isomorphism | `isInitial_iff`, `isoEmptyOfIsInitial`, `isInitial_of_iso_empty`, `isTerminal_iff`, `isoUnitOfIsTerminal`, `nonempty_iso_unit_of_isTerminal`, `isTerminal_of_iso_unit` | Exact | A | See known limit 5 for why the terminal isomorphism is stated with `Nonempty`. |
| The two orders are exact opposites on the spectrum | `outward_prop_iff`; also `unit_fun_iso`, `nonempty_fun_empty_iff`; `outward_imp_refines_iff_subsingleton` | Exact | L | `Outward p q ↔ (p → q)`: on `Prop`, the outward order is exactly reverse implication. Only there: on a domain `α`, the outward order on potentials implies refinement for all predicates iff `α` is a subsingleton. |
| Unit is maximal by refinement, Empty outwardly | `outward_false`, `outward_true`, `forall_outward_iff`, `outward_empty`, `outward_unit`; `refines_true` (01) | Exact | L | `Outward X Y` means `X` maps to every proposition `Y` maps to (`outward_iff`: ⇔ `X → Nonempty Y`). Each extreme is the other order's minimum. The outward maxima are exactly the empty types. |
| On domains, refinement implies the reversed outward order | `refines_precomp`, `outward_of_refines`, `outward_potential_true`, `outward_potential_false` | Exact | L | `fun _ => True` is the outward minimum among potentials; `fun _ => False` is outward-maximal. |
| …but not conversely | `outward_potential_iff`, `not_forall_outward_imp_refines`, `bool_outward_equiv_not_refines` | Exact | L | On potentials the outward order is `(∃ x, P x) → ∃ x, Q x`: it sees only inhabitation (counterexample on `Bool`). |
| The arrow Empty → Unit is forced | `empty_to_unit_eq_elim` | Exact | L | It is unique: `Empty.elim`. |
| It has a direction | `unit_to_empty_imp_false` | Exact | L | There is no map back. |
| It passes through every state | `comp_eq_empty_elim` | Exact | L | Every composite `Empty → PLift p → Unit` equals it. |
| It is Unit's full reduction, included back | `false_potential_iso_empty`, `val_comp_iso_eq_empty_elim` | Exact | L | — |
| Negation exchanges Empty and Unit | `true_false_iff_swapped_no_arrow`; `empty_fun_empty_ext_unique`, `unit_fun_empty_iso_empty`; `empty_fun_empty_iso_unit` (Ext) | Exact | L | On `Prop` by `¬`: `¬False ↔ True`, `¬True ↔ False`. On types by `X ↦ (X → Empty)`: `Unit → Empty ≅ Empty`, and `Empty → Empty` is inhabited with any two maps agreeing at every point; it is `≅ Unit` with `funext` (Ext). |
| The exchange is exact at the extremes | `true_false_iff_swapped_no_arrow`; for the interior `not_not_iff_self_iff_em` and core `not_not_not`; equality form `not_not_eq_iff_em` (Ext) | Exact | L | `¬False ↔ True` and `¬True ↔ False`. See known limit 3 for the interior. |
| The exchange carries one order into the other | `outward_not_of_imp`, `true_false_iff_swapped_no_arrow` | Exact | L | `p → q` gives `Outward (¬q) (¬p)`. Negation sends the refinement maximum `True` to the outward maximum `False`. |
| The arrow is the unique arrow fixed by the exchange | `iff_swapped_with_arrow_iff`, `mt_false_true_iff`, `precomp_elim_eq_elim_ext`, `type_swapped_with_arrow_iso_empty`, `type_swapped_with_arrow_unit_ext`; equality forms `swapped_with_arrow_iff`, `mt_false_true`, `precomp_elim_eq_elim`, `type_swapped_with_arrow_iso_unit` (Ext) | Exact | L | Negation acts on arrows by core `mt`. Among pairs it swaps (up to `↔`), only `(False, True)` carries an arrow (up to `↔`; as equalities with `propext`). On types, `X ↦ (X → Empty)` sends `Empty → Unit` to itself, and any pair `(X, Y)` it swaps up to isomorphism with a map `X → Y` has `X ≅ Empty`, and `Y` inhabited with its elements agreeing at every point under the isomorphism; `Y ≅ Unit` with `funext` (Ext). |
| Its direction distinguishes prior from posterior | `iff_swapped_iff`, `swapped_iff`, `true_false_iff_swapped_no_arrow`, `stable_iff_false_or_true_imp_wem` (03); equality forms `true_false_swapped_no_arrow`, `stable_eq_false_or_true_imp_wem` (Ext) | Exact | L | The swapped pairs are all `(p, ¬p)` with `¬¬p ↔ p`; `(True, False)` is swapped too but has no arrow. The stable `p` are not just the extremes: if they were, weak excluded middle would follow. |

## 05 — Entailment defined from incompatibility is refinement into `¬¬` (extension)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Incompatibility of two predicates is "no inhabitant has both" | `incompat_pair_iff` | Exact | L | `∀ x, ¬ (Q x ∧ R x)`. |
| Incompatibility is symmetric | `incompat_pair_comm` | Exact | L | — |
| `¬` is the weakest incompatible predicate | `incompat_pair_iff_refines_not` | Exact | L | `R` is incompatible with `Q` iff `R` refines `fun x => ¬ Q x`. |
| Entailment from incompatibility is refinement into `¬¬` | `incompatEntails_def`, `incompatEntails_iff` | Exact | L | `IncompatEntails P Q ↔ Refines P (fun x => ¬¬ Q x)`. |
| It is a preorder that extends refinement | `incompatEntails_refl`, `incompatEntails_trans`, `incompatEntails_of_refines` | Exact | L | — |
| It agrees with refinement exactly on `¬¬`-stable targets | `refines_of_incompatEntails`, `incompatEntails_imp_refines_iff_stable`, `incompatEntails_eq_refines_iff_dne_of_point`, `incompatEntails_eq_refines_iff_dne` | Exact | L | For a fixed `Q`: agreement for every `P` ⇔ `Q` is `¬¬`-stable. On any inhabited domain they agree on all predicates iff `∀ p, ¬¬ p → p` (on `Empty` they agree trivially). |
| It sees only the `¬¬`-shadow | `incompatEntails_not_not_left`, `incompatEntails_not_not_right` | Exact | L | It cannot tell `P` from `¬¬P` or `Q` from `¬¬Q`. |

## 06 — Every type lies between Empty and Unit (extension)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Every type lies on `Empty → X → Unit` | `factorization` | Exact | L | Both maps exist, are unique pointwise, and compose to `Empty.elim`. |
| `X` collapses onto the prior iff it is empty | `nonempty_iso_empty_iff` | Exact | L | — |
| `X` collapses onto the posterior iff it is an inhabited subsingleton | `nonempty_iso_unit_iff` | Exact | L | — |
| On truth values: `PLift p` is the prior iff `¬ p`, the posterior iff `p` | `plift_iso_empty_iff`, `plift_iso_unit_iff` | Exact | L | — |
| No truth value is provably collapsed onto neither | `not_neither_plift` | Exact | L | The type-level form of `not_neither_iff_false_nor_iff_true` (03). |

---

## Paper I's core for truth values in any Heyting algebra (`Potentiality/HeytingValued.lean`; refoundation, `REFOUNDATION.md` §3.1, 2026-12-21)

Not yet in Paper I's scope (excluded from `scripts/Inventory.lean`). Namespace
`Potentiality.HeytingAlg`. No axioms. "Every Heyting algebra" is external: Lean structures
`HeytingAlg H`; the internal truth values of a topos are covered through the standard semantics,
not by a theorem here. Completeness (infinite joins) is not assumed: `Bool` is not constructively
complete, and the core does not need it.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Truth values in a Heyting algebra, up to order | `HeytingAlg`, `HeytingAlg.Eqv`, `HeytingAlg.eqv_def`, `HeytingAlg.neg`, `HeytingAlg.neg_def` | Exact (definition) | L | A preorder with `⊥`, `⊤`, meets, joins and an implication right adjoint to the meet; equality of truth values is `≤` both ways, so no `propext`. |
| The outward order is the reverse of refinement, for any truth values | `HeytingAlg.Outward`, `HeytingAlg.outward_def`, `HeytingAlg.outward_iff_le`, `HeytingAlg.outward_bot`, `HeytingAlg.outward_top` | Exact | L | Generalizes `outward_prop_iff`. |
| Negation reverses refinement and stabilizes at the third application | `HeytingAlg.imp_inf_le`, `HeytingAlg.inf_neg_le_bot`, `HeytingAlg.neg_inf_le_bot`, `HeytingAlg.le_neg_neg`, `HeytingAlg.neg_le_neg`, `HeytingAlg.neg_neg_neg` | Exact | L | Generalizes `not_not_not` and the reversal-crossing of negation (Distinction 07). |
| Excluded middle is never refuted | `HeytingAlg.neg_neg_em` | Exact | L | `¬¬(a ⊔ ¬a) ≈ ⊤`. |
| The exchange has no fixed truth value | `HeytingAlg.top_le_bot_of_eqv_neg`, `HeytingAlg.le_bot_of_le_neg`, `HeytingAlg.top_le_neg_of_le_bot` | Exact | L | `a ≈ ¬a` forces `⊤ ≤ ⊥`. Generalizes `not_iff_not_self`. |
| The fixed arrow of the exchange is `⊥ → ⊤` | `HeytingAlg.swapped_with_arrow_iff` | Exact | L | Generalizes `iff_swapped_with_arrow_iff`. |
| Excluded middle is double negation elimination | `HeytingAlg.em_iff_dne` | Exact | L | Generalizes `not_not_iff_self_iff_em`. |
| Incompatibility-entailment is refinement into `¬¬`, for predicates valued in any Heyting algebra | `HeytingAlg.Refines`, `HeytingAlg.IncompatPair`, `HeytingAlg.IncompatEntails`, `HeytingAlg.refines_def`, `HeytingAlg.incompatPair_def`, `HeytingAlg.incompatEntails_def`, `HeytingAlg.incompatEntails_iff`, `HeytingAlg.inf_comm_le`, `HeytingAlg.inf_le_inf` | Exact | L | Generalizes module 05. |
| `Prop` is an instance, and the generic statements are Paper I's | `HeytingAlg.prop`, `HeytingAlg.prop_incompatEntails_iff`, `HeytingAlg.prop_em_iff`, `HeytingAlg.prop_bot_or_top_iff` | Exact | L | For `Prop`, excluded middle and the two-valued spectrum are each equivalent to `∀ p, p ∨ ¬ p` (as in modules 03–04). |
| `Bool` is an instance, where the spectrum collapses to two | `HeytingAlg.bool`, `HeytingAlg.bool_em`, `HeytingAlg.bool_dne`, `HeytingAlg.bool_bot_or_top`, `HeytingAlg.bool_not_top_le_bot` | Exact | L | The classical case: excluded middle and double negation elimination hold, every truth value is `⊥` or `⊤`, and `⊤ ≰ ⊥`. |

## Proof irrelevance, isolated (`Potentiality/SubsingletonPropositions.lean`; refoundation, `REFOUNDATION.md` §3.1, 2026-12-21)

Not yet in Paper I's scope (excluded from `scripts/Inventory.lean`). No axioms. Lean's definitional
proof irrelevance is used once, in `prop_subsingleton`; the results are stated for any type whose
elements are all equal, so they hold wherever propositions are subsingletons.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The one use of proof irrelevance: proofs of a proposition form a subsingleton | `IsSubsingleton`, `isSubsingleton_def`, `prop_subsingleton`, `plift_subsingleton` | Exact | L | — |
| A first projection is injective iff the fibres are subsingletons (00 generalized) | `psigma_fst_injective_iff`, `potential_val_injective'`, `psigma_unit_bool_fst_not_injective` | Exact | L | Unifies `potential_val_injective` (fibres `P x`) and `sigma_unit_bool_fst_not_injective` (fibre `Bool`). |
| The total quotient maps to `Nonempty` (02), through the one lemma | `nonempty_of_quot_total'` | Exact | K | — |
| Terminal subsingletons are the inhabited ones (03, 04, 06 generalized) | `isTerminal_iff_nonempty_of_subsingleton`, `nonempty_iso_unit_iff_of_subsingleton`, `isoUnitOfSubsingleton`, `isTerminal_prop_iff'`, `plift_iso_unit_iff'`, `true_iso_unit'` | Exact | A | The Prop cases recovered through `prop_subsingleton`. |
| Every subsingleton type is `≅ Empty` or `≅ Unit` iff excluded middle (06 generalized) | `subsingleton_iso_empty_or_unit_iff_em` | Exact | A | Generalizes `prop_iso_empty_or_unit_iff_em`. |

## Known limits

These rows are stated exactly, but the result is weaker than a classical or set-theoretic
reading might expect. They are consequences of Lean's foundations, not open work.

1. **No absolute maximum (01).** Maximality holds per domain and per universe level. Lean has no
   universe containing every `Type u`, so no single domain sits above all levels.
2. **Subsingleton types reach the spectrum in one direction only (02).** `Quot (fun _ _ : α => True)`
   maps to `Nonempty α`, but for `α : Type` the map back needs `Classical.choice` in general. For a
   proposition `α` the map back is immediate (`quot_total_of_nonempty_prop`). The spectrum lives
   in `Prop`.
3. **The exchange is lossy in the interior (04).** `¬¬¬p ↔ ¬p` (core `not_not_not`), but
   `¬¬p ↔ p` for every `p` is equivalent to excluded middle (`not_not_iff_self_iff_em`; with
   equality, `not_not_eq_iff_em`, Ext).
4. **Reduction is witnessed, not inferred (00).** "Not surjective → something is excluded" is not
   constructively provable.
5. **The terminal isomorphism exists but is built from a point (04).** `IsTerminal T` gives
   `Nonempty T`, a proposition; building an actual `Iso T Unit` needs an actual point `t : T`
   (`isoUnitOfIsTerminal h t`). Without one, the result is `Nonempty (Iso T Unit)`. For `T : Type`,
   extracting a point from `Nonempty T` would need `Classical.choice` in general; for a proposition
   `T` the proof is the point (`isoUnitOfIsTerminalProp`). The initial case has no such limit:
   `isoEmptyOfIsInitial` builds the isomorphism directly.

## Resolved items

1. **04, "of maximal potential"**: closed by the outward-order theorems.
2. **04, "arrow as exchange"**: closed by `swapped_with_arrow_iff` (now `iff_swapped_with_arrow_iff`, with the equality form in `Potentiality/Extensional.lean`); the arrow is the exchange's fixed arrow.
3. **02, "do not bear properties"**: reworded to "bear no *distinguishing* properties".
4. **01, claim-level maximum**: stated as "determines a claim only up to `¬¬`".
5. **00, coherence of the empty domain**: the `¬¬ Nonempty α` condition is stated.
6. **03, "prior/posterior"**: prior means initial, posterior means terminal. Both
   characterizations are proved without axioms: initial ⇔ empty ⇔ isomorphic to `Empty`, and
   terminal ⇔ inhabited subsingleton ⇔ isomorphic to `Unit`.

---

# Part II — Distinction (modules 05–08)

Declarations live in namespace `Distinction`. Wording decisions W3–W5 were approved (W3 on
2026-12-19, W4–W5 on 2026-12-20; W4 and W5 supersede W1 and W2); every row below is **Exact**
under the approved wording. The fixed point of the exchange (formerly 08) is module 19, after the
naturals are derived (15–18): it measures the ends by covers.

**Status.** Modules 05–08 use **no axioms** and do not use `Nat`: no named declaration reaches
`Nat`, also through the terms compiled from pattern matching (checked by `scripts/NatFree.lean`,
part of the audit); Lean's auto-generated `ctorIdx` and `sizeOf` auxiliaries are `Nat`-valued but
unused. The only axiom in the library is
`Quot.sound`, confined to `Distinction/Extensional.lean`: eight declarations built with
`funext`: the bridge `Code.eq_of_extEq` (extensional equality on a code is equality), six
equality forms of axiom-free extensional theorems in 05–08, and `empty_fun_empty_iso_unit_id`,
an `rfl` fact about the companion's isomorphism `Potentiality.empty_fun_empty_iso_unit`, which
itself uses `funext`. The approved wording changes are recorded under "Wording decisions" at the
end of this part.

**`Code`** is the syntax of types built from `Empty` by `→` alone: `empty | arrow a b`, with
`eval` giving the denoted type and `Code.Sub c d` saying that `c` occurs in `d`. `Code.ExtEq` is
agreement at every input. *Reducible* (`Reducible α`) means that some property on `α` fails at
some point: a strict reduction in the sense of Part I, 00.

## 05 — Empty → Empty is the first reduction of potentiality

Approved wording (W4, 2026-12-20): *Empty → Empty is the first reduction of potentiality: Empty
admits no reduction (every property holds throughout it); Empty → Empty is the first construction
from Empty on which a property can exclude something (its only map, the identity); every
construction that admits a reduction contains it; and the outward order is exactly the comparison
of whether reduction is possible.* The size form ("shortest") is kept, restated in 18 after `Nat`
is derived.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Empty's only map is the identity | `empty_endo_eq_id`, `empty_endo_ext_unique` | Exact | L | Every `f : Empty → Empty` agrees with `id`, and any two agree, pointwise. |
| Through it, Empty → Empty is the unit | `outward_empty_endo_iff`, `outward_to_empty_endo`; equality form `empty_endo_isTerminal`, `empty_fun_empty_iso_unit_id` (Extensional) | Exact | L | Extensionally it has exactly one element, `id`; with `funext` it is terminal and `≅ Unit`, sending `id` to `()`. |
| A reduction is a property that excludes something | `Reducible`, `reducible_def`, `reducible_iff_nonempty` | Exact (definition) | L | `Reducible α := ∃ P a, ¬ P a`: Part I's strict reduction. It is possible exactly on an inhabited domain. |
| Empty admits no reduction | `not_reducible_iff`, `forall_pred_holds_iff`, `Code.not_reducible_eval_empty` | Exact | A+N | Every property holds throughout `Empty` (Part I, 03); no property excludes anything. |
| Empty → Empty is the first construction from Empty on which a property can exclude something | `Code.Sub`, `Code.arrow_empty_empty_first_reducible`, `Code.sub_arrow_empty_empty_cases` | Exact (W4) | A+N | Its type admits a reduction, and no code occurring in it other than itself does. The excluded inhabitant is its only map, `id` (`false_excludes_empty_endo_id`). |
| Every construction that admits a reduction contains it | `Code.sub_of_reducible`, `Code.sub_arrow_empty_empty` | Exact (W4) | A+N | Every code other than `empty` contains `arrow empty empty`. Stronger than "shortest": every inhabited code has it as a part. |
| The outward order is exactly the comparison of whether reduction is possible | `outward_iff_reducible`, `outward_iff_refines_unit` | Exact (W4) | L | `Outward X Y ↔ (Reducible X → Reducible Y)`; equivalently refinement between the reductions `fun _ : Unit => Nonempty X` and `… Y` of the posterior. So the outward descent `Empty ⇝ Empty → Empty` (outward maximum to outward minimum) and the first reduction are one fact. |
| It is the first reduction of potentiality | `emptyEndoFalseIso`, `false_excludes_empty_endo_id`, `emptyEndoReduce`, `emptyEndoUnreduce`, `emptyEndo_reduce_unreduce`, `emptyEndo_unreduce_reduce_ext` | Exact (W4) | L | Reducing `Empty → Empty` by `False` excludes `id` and gives back `Empty`; reducing it by `p` keeps exactly `p`, so, up to pointwise agreement of maps, its reductions correspond to the spectrum of Part I (no exact isomorphism is stated). |
| Every distinction is a reduction | `ne_iff_exists_pred` | Exact | L | `x ≠ y` iff some property holds at `x` and is excluded at `y`. |
| It is the shortest code path to the unit, not merely to a subsingleton | `Code.eval_empty_subsingleton` | Exact | A+N | `empty` itself is already a subsingleton, so the claim is about the *inhabited* subsingleton. |
| It is the shortest code path to the unit, by size | `Code.size`, `Code.not_nonempty_eval_of_size_lt_three`, `Code.nonempty_eval_iff_of_size_le_three` (18) | Exact | A+N | Restated in 18, after `Nat` is derived: no code of size below 3 is inhabited; among codes of size at most 3, exactly `arrow empty empty` is. Longer codes also reach the unit, e.g. `arrow empty (arrow empty empty)`. |

## 06 — The ends of potentiality are the minimal binary: non-reinforcing mode / outward map vs. reinforcing mode / inward map

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Everything built from Empty by → is undifferentiated | `eval_extEq`; equality form `Code.eval_subsingleton` (Extensional) | Exact | A+N | Every code denotes an extensional subsingleton. |
| It is exactly two-valued: the ends | `decideEval`, `toEval`, `eval_imp_false`, `value_eq_true_iff_nonempty`, `value_eq_false_iff_imp_false`, `isoEmptyOfValueFalse`, `isInitial_eval_iff`, `maps_into_eval_of_value_true`; equality forms `Code.isoUnitOfValueTrue`, `Code.isTerminal_eval_iff` (Extensional) | Exact | A+N | Each code denotes either a type `≅ Empty` or an inhabited extensional subsingleton, decided by a computed `Bool`, with no excluded middle. |
| The ends are the types that admit no reduction and those that do | `Code.reducible_eval_iff` | Exact | A+N | A code's type admits a reduction (05) iff its value is `true`. |
| The binary is genuinely two | `not_iso_empty_unit`; `value` of `empty` and `arrow empty empty` | Exact | N | Both ends occur and are not isomorphic. |
| `→` acts as Boolean implication on the ends | `value`, `value_arrow_eq_false_iff` | Exact | N | The only empty arrow type is from an inhabited code to an empty one. |
| Non-reinforcing mode: leaving an undifferentiated state (`Empty →`) | `value_arrow_empty`, `nonempty_empty_fun`, `subsingleton_fun_apply_eq`, `not_exists_empty_fun_eq`, `exists_unit_bool_ne` | Exact | N | `Empty → B` is inhabited whatever `B` is. A map out of a subsingleton creates no distinctions in its image; out of `Empty` it reaches nothing; out of an inhabited subsingleton it is a genuine choice. |
| Reinforcing mode: returning to an undifferentiated state (`→ Unit`) | `value_arrow_unitCode`, `nonempty_fun_unit`, `fun_subsingleton_apply_eq`, `fun_subsingleton_eq_apply`, `fun_unit_surjective_iff` | Exact | N | `B → Unit` is inhabited whatever `B` is. A map into a subsingleton erases every distinction of its source, and any two such maps agree. |
| On the binary, the exchange is exact | `neg`, `value_neg`, `value_neg_neg`, `value_neg_ne` | Exact | N | `neg c := arrow c empty` flips the value, is an exact involution, and has no fixed value. Contrast `Potentiality.not_not_eq_iff_em`. |
| The exchange has no fixed point in `Prop` either | `not_iff_not_self`, `not_surjective_pred` | Exact | L | `¬ (p ↔ ¬ p)`, and Cantor's theorem for predicates as a corollary (Lawvere's fixed-point argument). |
| The minimal binary without syntax: the types reached from Empty by `→` are two-valued (refoundation, `REFOUNDATION.md` §3.2, 2026-12-21) | `Reached`, `reached_def`, `reached_empty`, `reached_arrow`, `reached_collapse`, `reached_outward_cases`, `reached_two_ends` | Exact | A | `Reached X E`: impredicative closure of `Empty` under `→`, carrying agreement at every input (so no `funext`). Each reached type is an extensional subsingleton and is empty or inhabited, as a proposition (`∨`); up to the outward order there are exactly the two ends `Empty` and `Empty → Empty`. No recursive data type. |
| The codes name exactly the reached types; the codes add the computed decision | `reached_eval`, `exists_code_of_reached`, `decideEval` | Exact | A+N | Every code's type is reached (with `Code.ExtEq`), and every reached type *is* (equality of types) the type of some code. Which end a code denotes is computed from the code (`value`); for a reached type it is only a proposition. |
| The first reduction without syntax: every reached type admitting a reduction contains `Empty → Empty` | `ReachedType`, `reachedType_def`, `AboveEndo`, `aboveEndo_def`, `aboveEndo_base`, `aboveEndo_arrow`, `reached_eq_empty_or_aboveEndo`, `reached_reducible_aboveEndo`, `reached_endo_first` | Exact | A | The L+A form of 05's `Code.sub_of_reducible`. "Contains `Empty → Empty`" (`AboveEndo`): the least class containing `Empty → Empty` and closed under `Y → Z` (with `Y`, `Z` reached) when one side is in it. Every reached type *is* `Empty` (equality of types) or contains `Empty → Empty`; `Empty → Empty` is reached and reducible, `Empty` is not reducible. |

## 07 — The exchange of potentiality is mediation: the binary modes are reconciled by a register switch

Registers on `Prop`: **isometric** = the refinement order (`p → q`); the **outward** order
(`Outward`). By `outward_prop_iff` (04), each is the reverse of the other. On covers, the
isometric register is composing with a cover and the radial register is reading against one;
the outward order is refinement up to reading (19, W5).

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| A reversal-crossing carries one register into the other | `ReversalCrossing`, `reversalCrossing_def` | Exact (definition) | L | `(p → q) → Outward (f q) (f p)`. |
| Crossing is reversal | `reversalCrossing_iff` | Exact | L | Carrying isometric into outward ⇔ reversing implication. |
| Negation is one example | `reversalCrossing_not`, `reversalCrossing_imp` | Exact | L | Every `(· → r)` is a reversal-crossing; negation is `r = False`. |
| The exchange is self-paired | `imp_comm_iff` | Exact | L | `(· → r)` is its own Galois partner. |
| Mediation: two crossings return to the register | `comp_monotone`, `imp_imp_of`, `imp_imp_imp_iff` | Exact | L | Two reversal-crossings compose to a map preserving each register; `(· → r)` twice is inflationary and stabilizes at the third application. |
| The register switch reconciles the two modes | `outward_true_image`, `outward_image_false`, `not_true_iff`, `not_false_iff` | Exact | L | A crossing sends `True` (target of the reinforcing mode) to the outward top of its image, and `False` (source of the non-reinforcing mode) to the outward bottom. Negation swaps them. |

## 08 — Self-relation has six forward couplings and a return flow

`X` is a piece of becoming and `Y` the rest of becoming. Internal self-relation is `X → X`;
external self-relation is `X → Y`. The return flow is `Unit → Unit`.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Forcedness of a coupling | `Forced`, `forced_def` | Exact (definition) | L | A map exists and any two agree pointwise. |
| Empty → Empty, Empty → X, X → Unit, Empty → Unit are forced | `forced_empty_empty`, `forced_empty`, `forced_unit`, `forced_empty_unit` | Exact | L | For every `X`. |
| Internal self-relation X → X | `nonempty_internal`, `forced_internal_iff` | Exact | L | Always inhabited by `id`; forced iff `X` is a subsingleton. |
| External self-relation X → Y is the free forward coupling | `not_forced_unit_empty`, `not_forced_unit_bool` | Exact | L | It can be empty, or have several maps. |
| Forced couplings absorb the external one | `path_from_empty`, `path_to_unit` | Exact | L | `Empty → X → Y` agrees with `Empty → Y`; `X → Y → Unit` with `X → Unit`. |
| The return flow Unit → Unit | `forced_unit_unit`, `unit_endo_ext_eq_id`, `empty_endo_eq_id`; equality form `unit_endo_iso_empty_endo` (Extensional) | Exact | L | Forced; like `Empty → Empty`, it has exactly one element up to pointwise agreement, `id`. |
| Unit → Unit is not itself Unit → Empty (W3) | `not_iso_unit_endo_unit_fun_empty` | Exact (W3) | L | They are not even isomorphic: `Unit → Unit` contains `id`, `Unit → Empty` contains nothing. The approved claim is the reduction row below. |
| Content reduces the ambient potential that hosts it | `unitEndoReduce`, `unitEndoUnreduce`, `reduce_unreduce`, `unreduce_reduce_ext`; equality form `unit_endo_potential_iso_plift` (Extensional) | Exact | L | Reducing `Unit → Unit` by a property `p` yields `p` itself. |
| Fully reduced, the return flow is Unit → Empty | `unit_endo_false_potential_iso`, `Potentiality.unit_to_empty_imp_false` | Exact | L | Reducing `Unit → Unit` by `False` yields a type `≅ Unit → Empty`. There is no *map* `Unit → Empty`: the return reaches it by reduction, not by a map. |
| In the binary | `value_couplings`, `value_unit_to_empty`, `value_arrow_eq_false_iff` (06) | Exact | N | The forced couplings, the internal one and the return flow are inhabited; `Unit → Empty` is not; the external coupling is empty exactly when `X` is inhabited and `Y` is empty. |

## Wording decisions (W1–W3 approved 2026-12-19; W4–W5 approved 2026-12-20)

None needed new Lean.

- **W1 (05), superseded by W4 on 2026-12-20; the size statement is kept (18).** "Empty → Empty is the shortest code path to the unit, and the unique shortest
  route to it, through Empty's only valid map (the identity)."
- **W2 (07, 08), superseded by W5 on 2026-12-20.** "The outward order is the support of the radial register; the radial register
  itself compares cross-readings of covers through isomorphism."
- **W3 (09, now 08).** "The return flow Unit → Unit, fully reduced, is Unit → Empty: content reduces the
  ambient potential that hosts it, and the return reaches Unit → Empty by reduction, not by a
  map."
- **W4 (05), approved 2026-12-20.** "Empty → Empty is the first reduction of potentiality: Empty
  admits no reduction (every property holds throughout it); Empty → Empty is the first
  construction from Empty on which a property can exclude something (its only map, the
  identity); every construction that admits a reduction contains it; and the outward order is
  exactly the comparison of whether reduction is possible." The author's reading: the subtype
  sense of reduction (Part I) and the outward sense are the same; all distinctions are
  reductions of potential, and Empty → Empty is the edge case where this first becomes possible.
  The size statement ("shortest") is kept, after `Nat` is derived (18).
- **W5 (07, 19), approved 2026-12-20.** "The isometric register is composing with a cover
  (translation); the radial register is reading against a cover (scaling). Refinement is
  unchanged by composing; the outward order is refinement up to reading, and its classes are
  rays. Same difference is isomorphism after composing; same ratio is isomorphism after
  reading." In Lean this is stated for covers (segments); "the outward order is refinement up to
  reading" fails for arbitrary types (`Outward Nat Unit` holds, but no `Seg k × Nat` with `k > 0`
  embeds in any `Seg l × Unit`).
- **Independent statement audit of the restructure, 2026-12-20.** Findings, all verified and
  fixed: the D05 containment proofs reached `Nat` through compiled `match` terms (rewritten with
  eliminators; `scripts/NatFree.lean` added to the audit); "derived" narrowed to "characterized"
  for `Nat` in the papers; "the outward order is refinement up to reading" restricted to finite
  types in the papers; "its reductions are the spectrum" qualified by pointwise agreement; minor
  labels and citations.
- **Build order, decided 2026-12-20.** The author's decision: `Nat` must not come in as an index
  before it is derived. In Lean, `Nat` is the built-in inductive type; it is *characterized* as
  the initial fixed point of the carry at the start of 15, and no named declaration before that
  uses it (`scripts/NatFree.lean`). The couplings (formerly 09) are now 08; and `count`, `Seg` and the pigeonhole principle come after it (formerly 15, 18 and
  the former `Counting` file); the size of codes is measured in 18; the weld (formerly 08) is 19,
  after reading; modules 19–37 are renumbered 20–38. Declaration names are unchanged.

---

# Part III — NumberTheory (modules 14–31)

Declarations live in namespace `NumberTheory`, with isomorphism combinators in
`NumberTheory/Isos.lean` (namespace `Potentiality.Iso`). Every declaration in 15–31 and in
`Isos` uses no axioms: each arithmetic identity is built as an explicit isomorphism, whose fields
are pointwise, so neither `funext` nor any `div`/`mod` lemma is needed.

**Discipline.** Titles say "is". In Lean each such claim is an *isomorphism* between a
self-relational construction and a segment `Seg n`, together with the statement that the
isomorphism class determines the number.

## 14 — The carry from emptiness reaches the numbers (title approved by the author 2026-12-21; placement kept)

No `Nat` (checked by `scripts/NatFree.lean`), no axioms. The unique-choice reframing was taken
up at the author's request and its rows (formerly marked proposed) were **approved by the author
2026-12-21**; see `REFOUNDATION.md` §0, §2.3.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The numbers are the types reached from `Empty` by the carry (Frege's ancestral) | `IsoInvariant`, `isoInvariant_def`, `IsNumber`, `isNumber_def`, `isNumber_empty`, `isNumber_carry`, `isNumber_iso`, `isoInvariant_isNumber`, `number_induction`, `Number` | Exact (definition) | A | Impredicative: quantifies over all isomorphism-invariant `P : Type → Prop`. |
| Equality of numbers is isomorphism (Hume's principle) | `Number.Eqv`, `Number.eqv_def`, `Number.eqv_refl`, `Number.eqv_symm`, `Number.eqv_trans` | Exact (definition) | A | A setoid, no quotient. |
| Peano's axioms | `Number.zero`, `Number.succ`, `Number.succ_ne_zero`, `Number.succ_inj`, `Number.succ_congr`, `Number.induction`, `Number.peano` | Exact | A | Up to `Number.Eqv`. Injectivity by `iso_of_iso_carry` (`X ⊕ 1 ≅ Y ⊕ 1 → X ≅ Y`, constructive for all types, via `back`). |
| Infinity is derived from the ambient, not posited | `Number.dedekind_infinite` | Exact | A | The successor is injective and misses zero. The posit used is the universe `Type` with `⊕`. |
| Each number is finite (pigeonhole) | `number_finite` | Exact | A | No number `X` has an injection `X ⊕ Unit → X`. |
| Arithmetic without recursion | `isNumber_sum`, `isNumber_prod`, `Number.add`, `Number.mul`, `Number.add_congr`, `Number.mul_congr`, `Number.add_comm`, `Number.add_assoc`, `Number.add_zero`, `Number.add_succ`, `Number.mul_comm`, `Number.mul_assoc`, `Number.mul_zero`, `Number.mul_succ`, `Number.mul_add`, `Number.prodAssocIso` | Exact | A | Closure under `⊕` and `×`; the semiring laws hold up to `Number.Eqv`, each an explicit isomorphism, and both operations respect `Number.Eqv`. |
| Uniqueness of initial carry-algebras (in one universe; not Dedekind's §132 itself, see Paper II) | `carryMapT`, `InitialCarry`, `InitialCarry.fold_self`, `InitialCarry.iso` | Exact | A | Two initial carry-algebras (folds into the same universe) are isomorphic. |
| the numbers compared by equality: canonical numbers | `IsCanon`, `isCanon_def`, `isCanon_empty`, `isCanon_carry`, `canon_induction`, `canon_cases`, `isNumber_of_isCanon`, `isoOfEq`, `empty_ne_carry`, `canon_eq_of_iso`, `Canon`, `Canon.zero`, `Canon.succ`, `Canon.alg`, `Canon.succ_ne_zero`, `Canon.succ_inj`, `Canon.induction`, `Canon.peano` | Exact | A | Isomorphic canonical types are *equal*, so Peano holds with Lean's equality, not a setoid. |
| Hume's principle becomes equality | `Canon.toNumber`, `Canon.eq_iff_eqv`, `Canon.exists_iso_of_isNumber`, `Canon.exists_eqv_toNumber` | Exact | A | Every number is isomorphic to exactly one canonical number. |
| the fold exists as a relation, with no posit | `Graph`, `graph_def`, `graph_empty`, `graph_carry`, `isCanon_of_graph`, `graph_cases`, `graph_empty_eq`, `graph_carry_eq`, `exists_graph`, `graph_unique`, `Canon.hom_graph`, `Canon.hom_unique` | Exact | A | Total and single-valued on canonical types; every map commuting with the carry lies in it, and two such maps agree pointwise. |
| **the posit of data is unique choice**: given it, the numbers are an initial carry-algebra | `UniqueChoice`, `uniqueChoice_def`, `Canon.fold`, `Canon.graph_fold`, `Canon.fold_eq_of_graph`, `Canon.initialCarry`, `Canon.initialCarry_alg` | Exact | A | `UniqueChoice` is a hypothesis (data: from `∃ x, P x ∧ ∀ y, P y → y = x`, the `x`), never an axiom. It holds in every topos, not in Lean (a metatheorem, not proved here). Type-theoretic form of the topos fact "a Dedekind-infinite object yields a natural numbers object" (Freyd; reference to verify). |

## 15 — Carrying self-relation is counting

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The carry adjoins one point | `carry` | Exact (definition) | L | `carry X := X ⊕ Unit`. |
| The carry is the granular coupling with a section | `coupling`, `carrySection`, `carry_coupling_section` | Exact | L | The adjoined point is a section of `carry X → Unit`. |
| The section and the passage are faithful | `carry_section_injective`, `carry_passage_injective` | Exact | L | — |
| The carried point is new | `carry_passage_ne_section` | Exact | L | No content passes to the adjoined point. |
| Carrying once more is one more | `segSuccIso` | Exact | N | `Seg (n + 1) ≅ carry (Seg n)`. |
| `Nat` is the initial fixed point of the carry, characterized before `Nat` is used | `natIsoCarry`, `carryMap`, `foldCarry`, `foldCarry_hom`, `foldCarry_unique` | Exact | N | `Nat ≅ carry Nat`; every carry-structure receives a map from `Nat` commuting with the carry, unique up to pointwise agreement. `Nat` is Lean's built-in inductive type; no earlier named declaration uses it (`scripts/NatFree.lean`; moved from 18, 2026-12-20). |
| Iterated carrying from Empty is counting | `carryType`, `count`, `count_zero`, `count_succ`, `countIsoSeg`, `nonempty_iso_count_iff` | Exact | A+N | `count` is the fold of the carry on types from `Empty` (`count 0 = Empty`, `count (n + 1) = carry (count n)`, by `rfl`); `count n ≅ Seg n`, and counts are isomorphic iff equal. |
| Covers sit in `Nat` as reductions, compared by maps | `Seg`, `Embeds`, `embeds_def`, `le_of_inj_nat`, `le_of_embeds_seg`, `embeds_seg_iff`, `nonempty_iso_seg_iff`, `nonempty_iso_seg_iff_embeds` | Exact | N | `Seg a := Potential (· < a)`. Embedding is `≤` (the forward direction is the pigeonhole principle, proved without axioms), isomorphism is `=`, and mutual embedding already gives an isomorphism. Formerly the separate `Counting` file. |
| The carry is the granular coupling *as a faithful section of content/the passage* | `coupling`, `carrySection`, `passage`, `carry_coupling_section`, `carry_section_injective`, `carry_passage_injective`, `carry_passage_ne_section` | Exact (reading confirmed 2026-12-19) | L | The coupling `carry X → Unit` has a faithful section (the adjoined point), and content passes faithfully into the carry, never to the adjoined point. |
| `Nat` is an initial carry-algebra (14's posit, instantiated) | `carryMap_eq_carryMapT`, `natInitialCarry` | Exact | A+N | By categoricity (14), unique up to isomorphism among initial carry-algebras folding into `Type`. |
| counting is a bijection onto the canonical numbers, as a proposition | `isCanon_count`, `countC`, `countC_eq_foldCarry`, `countC_injective`, `countC_surjective` | Exact | A+N | No hypothesis: injective by the pigeonhole (`nonempty_iso_count_iff`), surjective by induction on `Canon`. |
| **Given unique choice, the canonical numbers are an initial algebra isomorphic to `Nat`; reading off counts is exactly what that needs** (corrected 2026-12-21 after Paper II's audit: formerly "`Nat` adds to the numbers exactly the reading-off of counts", which overclaimed; corrected wording approved by the author 2026-12-21) | `CountOf`, `countOf_def`, `countOf_of_uniqueChoice`, `natIsoCanon`, `countOf_of_initialCarry`, `countOf_zero`, `countOf_succ`, `foldCarry_countOf_hom`, `initialCarry_of_countOf`, `initialCarry_of_countOf_alg` | Exact | A+N | `CountOf` (the inverse of `countC` as data) gives an initial carry-algebra structure on `Canon` with folds into every universe; conversely such a structure extending zero and successor (folds into `Type`) gives `CountOf`; unique choice gives `CountOf`, hence `Nat ≅ Canon`. Nothing shows that `Nat` yields `CountOf` or unique choice; `Canon` lives in `Type 1`. |

## 16 — Composing self-relation is addition

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Composing two covers is adding | `segAddIso` | Exact | N | `Seg (m + n) ≅ Seg m ⊕ Seg n`, built by carrying. |
| Composition determines the sum | `nonempty_iso_sum_seg_iff` | Exact | N | `Seg a ⊕ Seg b ≅ Seg c ↔ a + b = c`. |
| Laws of addition come from composition | `add_comm_of_iso` | Exact | N | Commutativity from swapping the two sides. |

## 17 — Reading self-relation is multiplication

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Reading one cover against another is multiplying | `segMulIso` | Exact | N | `Seg (a * b) ≅ Seg a × Seg b`, built from composition and carrying. |
| Reading determines the product | `nonempty_iso_prod_seg_iff` | Exact | N | `Seg a × Seg b ≅ Seg c × Seg d ↔ a * b = c * d`. |
| Laws of multiplication come from reading | `mul_comm_of_iso` | Exact | N | Commutativity from swapping the two readings. |

## 18 — The covers of self-relation are the naturals

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Covers are classified by naturals | `IsCover`, `isCover_def`, `isCover_count`, `isCover_seg`, `cover_index_unique` | Exact | A+N | Every natural names a cover; a cover names only one natural. The naturals are the initial fixed point of the carry (15). |
| Every natural lies in a cover | `mem_cover`; `embeds_seg_iff` (15) | Exact | N | Covers sit in `Nat` as reductions `Potential (· < n)` and grow with `n`. |
| Empty → Empty is the shortest code path to the unit, measured by size | `Code.size`, `Code.one_le_size`, `Code.three_le_size_arrow`, `Code.eq_empty_of_size_lt_three`, `Code.eq_empty_of_size_le_one`, `Code.not_nonempty_eval_of_size_lt_three`, `Code.eq_arrow_empty_empty_of_size_le_three`, `Code.nonempty_eval_iff_of_size_le_three` | Exact | A+N | Moved from 05 so that sizes are measured after `Nat` is derived. No code of size below 3 is inhabited; among codes of size at most 3, exactly `arrow empty empty` is. |

## 19 — Potentiality is in tension at the ½,0 weld: radial collapse to ½ and isometric collapse to zero, as the unique fixed point of the exchange

Formerly Distinction 08; moved after reading (2026-12-20) so that the ends are measured by covers
already derived (15–18) and the registers act on them by composing (16) and reading (17). The
declarations keep their names (namespace `Distinction`, except where marked `NumberTheory.`).

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The exchange has no fixed truth value | `not_iff_not_self` (06) | Exact | L | The collapse cannot happen at the level of truth values. |
| Its unique fixed cell is the arrow `False → True` | `Potentiality.iff_swapped_with_arrow_iff` (04); equality form `Potentiality.swapped_with_arrow_iff` (Part I, Ext) | Exact | L | Up to `↔`, no axioms (cited in Papers II and III); as an equality, with `propext`. |
| The exchange swaps the arrow's ends | `endProp`, `not_endProp_iff` | Exact | L | Negation acts on the ends as `!` on `Bool`. |
| Each end carries a cover | `Weight`, `xch`; `NumberTheory.IsCover`, `NumberTheory.cover_index_unique` (18), `NumberTheory.natIsoCarry`, `NumberTheory.foldCarry_unique` (15) | Exact | A+N | A weight assigns each end a natural; by 15 and 18 the naturals are exactly the covers built by carrying from `Empty`, up to isomorphism. `xch` is induced by `not_endProp_iff`. |
| Radial view: ratio; isometric view: difference | `Radial`, `Isometric`, `radial_scale`, `NumberTheory.radial_scale_iff` (21), `isometric_translate`, `NumberTheory.isometric_translate_iff` (20), `radial_xch`, `isometric_xch` | Exact (definitions) | N | Radial is invariant under scaling, isometric under translation; the exchange preserves both. |
| Radial view is isomorphism of cross-readings of covers | `NumberTheory.radial_iff_iso_cross_count`, `NumberTheory.radial_iff_iso_cross` | Exact | A+N | `Radial w v` ⇔ `count (w false) × count (v true) ≅ count (w true) × count (v false)`. |
| Radial collapse to ½ | `radial_fixed_iff`, `radial_fixed_iff_half`, `radial_fixed_iff_one`, `radial_fixed_unique`, `NumberTheory.radial_fixed_closed` (21), `NumberTheory.radial_fixed_iff_iso_count_ends` | Exact | A+N | The fixed weights are exactly those whose prior share is half the total (ratio 1); equivalently, the two ends' covers are isomorphic. Any two are related, and anything related to a fixed weight with positive ends is fixed, so apart from the degenerate zero weight they form one class. |
| Isometric collapse to zero | `isometric_fixed_iff`, `isometric_fixed_iff_zero`, `isometric_fixed_unique`, `isometric_fixed_iff_embeds_ends`, `isometric_fixed_iff_refines` | Exact | N | The fixed weights are exactly those in the class of zero; equivalently, each end embeds in (refines) the other. |
| The two collapses are one fixed point | `radial_fixed_iff_isometric_fixed`, `nonempty_iso_seg_iff_embeds` | Exact | N | Both are the weights with equal ends; for covers, mutual embedding already gives an isomorphism. |
| The zero weight is radially degenerate | `radial_zero` | Exact | N | Zero lies on every ray; isometrically it *is* the fixed class. |
| The refinement register sees how much | `refines_lt_iff`, `embeds_iff_refines`, `embeds_seg_iff` | Exact | N | Refinement between ends is `a ≤ b`, i.e. embedding of their covers. |
| The outward order sees only whether | `outward_lt_iff`, `outward_lt_scale`, `outward_two_one`, `outward_one_two`, `not_refines_two_one` | Exact | N | Outward between ends is `0 < a → 0 < b`, unchanged by scaling. |
| The isometric register is composing with a cover | `refines_lt_translate`, `embeds_compose_iff`, `isometric_iff_translate`, `iso_compose_iff`, `isometric_iff_compose_iso` | Exact (W5) | N | Refinement (embedding) of covers is unchanged by composing with a cover. Same difference iff composing each end with one cover makes the two weights' ends isomorphic (translation `w + k = v + l`). |
| The radial register is reading against a cover | `radial_iff_scale`, `embeds_read_iff`, `radial_iff_read_iso`, `NumberTheory.radial_iff_iso_cross`, `NumberTheory.radial_iff_iso_cross_count` | Exact (W5) | A+N | Same ratio iff reading each weight against one cover makes the ends isomorphic (scaling `k · w = l · v`, `k` and `l` not both zero); equivalently, the cross-readings are isomorphic. |
| The outward order is refinement up to reading, and its classes are rays | `outward_seg_iff_scale`, `outward_seg_iff_read_embeds`, `outward_equiv_seg_iff_ray`, `outward_lt_scale` | Exact (W5) | N | `Outward (Seg a) (Seg b)` iff `Seg k × Seg a` embeds in `Seg l × Seg b` for some `k > 0`, i.e. `k · a ≤ l · b`; outward-equivalent covers are exactly those on one ray (`k · a = l · b`, `k, l > 0`). Reading leaves it unchanged. |
| Composing changes the outward order | `outward_seg_not_translate` | Exact | N | `Seg 2` is outward-above `Seg 1`, but `Seg 1` is not outward-above `Seg 0`: the outward order is radial, not isometric. |
| The outward order compares single ends; the radial relation compares pairs | `radial_pos_iff`, `outward_ends_of_radial_fixed`, `outward_ends_w12`, `not_radial_fixed_w12`, `not_iso_ends_w12` | Exact (W5) | N | Weights with positive posterior on one ray have the same support, and a radially fixed weight has outward-equivalent ends, but weight `1, 2` has outward-equivalent ends without being fixed: each end is on the ray of every positive cover, while the pair `1, 2` has ratio ½, not 1. |
| Arithmetic used here, proved without axioms | `mul_self_inj'`, `add_self_inj'`, `add_left_cancel'`, `mul_assoc'`, `mul_left_comm'`, `le_of_add_le_add_right'`, `add_congr_nat`, `add_add_swap`, `embeds_congr` | Exact (lemmas) | N | Core's `Nat.mul_self_inj` carries `Classical.choice`, and `Nat.le_of_add_le_add_right` carries `propext`. |
| Maps are strictly finer than the outward order | `embeds_of_iso`, `outward_of_embeds`, `not_embeds_seg_two_one` | Exact | N | `Iso → Embeds → Outward`; `Seg 2` does not embed in `Seg 1` (pigeonhole). |

## 20 — The degree spectrum of self-relation are the integers

A weight `w` is read as the difference `w false − w true`; `Isometric` (same difference) is
equality of integers. The integers are a setoid, not a quotient type.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| `Isometric` is an equivalence on all weights | `isometric_refl`, `isometric_symm`, `isometric_trans` | Exact | N | Transitivity is cancellation of addition. |
| Integers are differences of covers | `isometric_iff_iso_cross_sum` | Exact | N | `Isometric w v ↔ Seg (w false) ⊕ Seg (v true) ≅ Seg (w true) ⊕ Seg (v false)`: the composition counterpart of the radial pairing. |
| Integer arithmetic | `mkW`, `zadd`, `zneg`, `zmul`, `zadd_congr`, `zneg_congr`, `zmul_congr`, `zmul_comm`, `zmul_zneg_left`, `zadd_zneg` | Exact | N | Sum, negation and product respect equality; every integer has an additive inverse; product is commutative and absorbs negation. |
| The exchange is negation; its only fixed integer is zero | `zneg`, `zneg_fixed_iff_zero` | Exact | N | `zneg := xch`. This is the isometric collapse of 19. |
| The naturals embed | `zofNat`, `zofNat_iso_iff`, `zofNat_add`, `zofNat_mul` | Exact | N | Faithfully, additively and multiplicatively. |
| Every integer is a natural or the exchange of one | `exists_zofNat_or_zneg` | Exact | N | — |
| The integers form a commutative ring | `zadd_comm_pt`, `zadd_assoc_pt`, `zmul_assoc_pt`, `zmul_zadd_pt`, `zadd_zero_pt`, `zmul_one_pt`, `zmul_comm`, `zadd_zneg` | Exact | N | The laws other than commutativity of `·` and additive inverses hold pointwise, hence up to `Isometric`; those two hold up to `Isometric`. |
| The integers are ordered | `zle`, `zle_def`, `zle_refl`, `zle_trans`, `zle_antisymm`, `zle_total`, `zle_congr`, `zle_zadd_right`, `zle_zero_zmul` | Exact | N | `zle w v` is `w false − w true ≤ v false − v true`: a total order up to `Isometric`, compatible with addition, with products of nonnegatives nonnegative. |
| The exchange reverses the integer order | `zle_zneg` | Exact | N | Negation is order-reversing: a reversal-crossing in the sense of 07. |

## 21 — The ratios of the covers of self-relation are the fractionals

Scope: the nonnegative fractionals (`Frac`) and the full rationals (`SFrac`), both as setoids.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Finite cancellation | `cancel_seg`, `cancel_cover`, `not_cancel_seg_zero` | Exact | A+N | For covers, `A × Seg c ≅ B × Seg c` with `0 < c` gives `A ≅ B`; `c = 0` must be excluded. |
| `Radial` is an equivalence on nonzero weights | `radial_refl`, `radial_symm`, `radial_trans`, `not_radial_trans_zero` | Exact | N | Transitive through any nonzero weight; not through the zero weight, which lies on every ray. |
| Nonzero weights up to `Radial` are the fractionals and one point at infinity | `radial_post_zero`, `radial_post_zero_closed`, `radial_scale_iff`, `Frac.toWeight` | Exact | N | Weights with positive posterior are fractions; those with zero posterior form a single class. |
| The fractionals | `Frac`, `Frac.Eqv`, `Frac.eqv_iff`, `Frac.eqv_refl`, `Frac.eqv_symm`, `Frac.eqv_trans` | Exact | N | Pairs with positive denominator, up to cross-multiplication: the setoid of nonnegative rationals. |
| Their arithmetic | `Frac.add`, `Frac.mul`, `Frac.add_congr`, `Frac.mul_congr`, `Frac.inv`, `Frac.mul_inv` | Exact | N | Sum and product are well defined on classes; every nonzero fraction has an inverse. |
| The naturals embed | `Frac.ofNat`, `Frac.ofNat_eqv_iff`, `Frac.ofNat_add`, `Frac.ofNat_mul` | Exact | N | Faithfully, additively and multiplicatively. |
| The exchange is the reciprocal | `Frac.inv_toWeight`, `Frac.eqv_inv_iff` | Exact | N | The inverse of a fraction is the exchange of its weight; a fraction is fixed by it iff it is `1` (prior share ½, as in 19). |
| The fractionals are the ratios of covers | `Frac.eqv_iff_iso_cross` | Exact | A+N | Two fractions are equal iff the cross-readings of their covers are isomorphic. |
| No quotient is used | — | Note | — | Equality in Lean's `Quot` needs `Quot.sound`; the fractionals are kept as a setoid so that every statement is axiom-free. |
| The full rationals | `SFrac`, `SFrac.Eqv`, `SFrac.eqv_def`, `SFrac.eqv_refl`, `SFrac.eqv_symm`, `SFrac.eqv_trans`, `isometric_scale`, `isometric_of_scale` | Exact | N | An integer numerator over a positive natural denominator, equal when cross-multiplication gives equal integers. Transitivity is cancellation of a positive scaling inside `Isometric`. |
| They form a field | `SFrac.add`, `SFrac.mul`, `SFrac.neg`, `SFrac.add_congr`, `SFrac.mul_congr`, `SFrac.neg_congr`, `SFrac.add_comm`, `SFrac.mul_comm`, `SFrac.add_assoc`, `SFrac.mul_assoc`, `SFrac.mul_add`, `SFrac.add_zero`, `SFrac.mul_one`, `SFrac.zero_ne_one`, `SFrac.add_neg`, `SFrac.exists_mul_inv`, `SFrac.eqv_of_eq`, `SFrac.eqv_of_scaled` | Exact | N | Every field axiom, up to equality of fractions: the operations respect equality; `+` and `·` are associative and commutative; `·` distributes over `+`; `0` and `1` are identities and differ; negatives exist, and inverses of nonzero elements. |
| They form an ordered field | `SFrac.le`, `SFrac.le_def`, `SFrac.le_refl`, `SFrac.le_trans`, `SFrac.le_antisymm`, `SFrac.le_total`, `SFrac.le_congr`, `SFrac.add_le_add_right`, `SFrac.mul_nonneg`, `SFrac.zero_le_one` | Exact | N | `≤` is a total order up to equality, respects equality, is compatible with addition, and products of nonnegatives are nonnegative. |
| The exchange reverses the order | `SFrac.neg_le_neg` | Exact | N | — |
| The exchange on the full rationals is negation; its only fixed point is zero | `SFrac.neg_fixed_iff`, `SFrac.eqv_zero_iff` | Exact | N | On the nonnegative fractionals the exchange is the reciprocal with fixed point `1` (`Frac.eqv_inv_iff`); on the full rationals it is negation with fixed point `0`. |
| They contain the integers and the nonnegative fractionals | `SFrac.ofInt`, `SFrac.ofInt_eqv_iff`, `SFrac.ofFrac`, `SFrac.ofFrac_eqv_iff` | Exact | N | Both embeddings are faithful. |

## 22 — Reading back self-relation is division with remainder

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Division with remainder, computed | `divModAux`, `div_mod_exists` | Exact | N | `a = b * q + r` with `r < b`, by recursion on `a`: each step adjoins one to the remainder, carrying into the quotient when it reaches `b`. |
| Quotient and remainder are unique | `div_mod_unique`, `lt_mul_succ` | Exact | N | — |
| Reading back: every cover is whole readings by `Seg b` and a smaller remainder | `segDivIso`, `cover_division`, `cover_division_unique` | Exact | N | `Seg a ≅ (Seg b × Seg q) ⊕ Seg r` with `r < b`, uniquely. Division is the inverse of reading. |
| Divisibility is having remainder zero, and is decidable | `Divides`, `divides_def`, `divides_iff_rem_zero`, `divides_zero_iff`, `decDivides` | Exact | N | — |
| Divisibility lemmas | `divides_refl`, `divides_trans`, `divides_mul_right`, `divides_add`, `divides_of_add_left` | Exact | N | — |
| Core `div`/`mod` is not used | — | Note | — | Its lemmas carry axioms, some `Classical.choice`. |

## 23 — The indecomposable self-covers of self-relation are the primes

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Indecomposable covers | `Decomposable`, `decomposable_def`, `IndecomposableCover`, `indecomposableCover_def`, `iso_seg_prod_iff`, `decomposable_iff` | Exact (definition) | N | `Seg n` is decomposable if it is a reading `Seg a × Seg b` with `1 < a`, `1 < b`; indecomposable if `1 < n` and every reading has a trivial factor. A reading of `Seg n` is exactly a factorization `n = a * b`. |
| The indecomposable self-covers are the primes | `IsPrime`, `isPrime_def`, `indecomposable_iff_prime` | Exact | N | — |
| The ends are neither prime nor composite | `seg_zero_imp_false`, `seg_one_iso_unit`, `ends_not_decomposable`, `ends_not_indecomposable` | Exact | N | `Seg 0` is empty (the prior); `Seg 1 ≅ Unit` (the posterior); neither is decomposable or indecomposable. |
| The covers built by carrying behave the same | `count_indecomposable_iff_prime` | Exact | A+N | Indecomposability of `count n` (15) is primality of `n`. |
| Primality is decidable without excluded middle | `decBoundedExists`, `decDecomp`, `decIsPrime`, `prime_or_decomposable`, `not_prime_of_decomp`, `prime_of_not_bounded` | Exact | N | `decIsPrime` computes the decision by bounded search; every `n > 1` is prime or decomposable, and not both. |
| The binary read against itself is the first decomposable cover | `prime_of_lt_four`, `prime_two`, `prime_three`, `decomposable_four`, `not_decomposable_lt_four` | Exact | N | `Seg 4 ≅ Seg 2 × Seg 2`; no cover of size below 4 is decomposable. |
| Every cover of size at least 2 has an indecomposable factor | `exists_prime_dvd` | Exact | N | — |
| Every cover of positive size is a reading of indecomposable covers | `prodL`, `AllPrime`, `exists_prime_factorization`, `segProd`, `segProdIso`, `exists_indecomposable_reading` | Exact | A+N | Existence of prime factorization, as numbers and as readings of covers. |
| There are infinitely many indecomposable covers | `fact`, `fact_pos`, `divides_fact`, `not_prime_dvd_succ`, `exists_prime_gt` | Exact | N | For every `n` there is a prime dividing `n! + 1` and exceeding `n`. |
| A prime has no divisor strictly between 1 and itself | `prime_no_mid_divisor` | Exact | N | — |
| Euclid's lemma | `euclid_aux`, `prime_dvd_mul` | Exact | N | `p ∣ a * b → p ∣ a ∨ p ∣ b` for prime `p`, by descent: dividing `p` by a smaller witness leaves a smaller witness (22). |
| An indecomposable cover dividing a reading divides one of its factors | `indecomposable_dvd_reading` | Exact | N | Cover form of Euclid's lemma. |
| A prime dividing a product of primes is one of them | `prime_dvd_prime`, `not_prime_dvd_one`, `MemL`, `prime_dvd_prodL` | Exact | N | — |
| Factorization is unique | `eraseL`, `indicator`, `countL`, `prodL_erase`, `allPrime_erase`, `count_erase`, `factorization_unique` | Exact | N | Two lists of primes with the same product contain every number equally often (same multiplicities). No permutation predicate is proved; core's bridge `List.perm_iff_count` uses `Classical.choice`. List membership, erasure and counting are defined directly, not taken from core's list library. |
| The fundamental theorem of arithmetic | `fundamental_theorem` | Exact | N | Existence and uniqueness together. |
| Readings by indecomposable covers are unique | `reading_unique` | Exact | A+N | Two readings of a cover by indecomposable covers use the same covers with the same multiplicities. |

## 24 — The readings of self-relation are the factorials

Outside Paper II's scope (sequel). Self-isomorphisms are compared **pointwise** (`Agree`), since
equality of isomorphisms would need `funext`; `SIso RA RB` is an isomorphism between types
carrying the relations `RA` and `RB`.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Isomorphisms up to a relation | `Agree`, `agree_def`, `PairRel`, `SIso`, `SIso.comp`, `SIso.symm`, `SIso.ofIso`, `SIso.toIso`, `SIso.ofIsoPair`, `SIso.pairLeft` | Exact (definitions) | L | Composition needs only transitivity of the end relations. |
| Removing the adjoined point from a self-isomorphism | `pickV`, `pick`, `pick_left`, `removePt` | Exact | N | The gap left by the adjoined point is closed by where the adjoined point goes. |
| Extending and swapping back | `decStep`, `decFun`, `decInvStep`, `decInvFun`, `decInv_dec`, `dec_decInv`, `extendSwap` | Exact | L | Needs decidable equality on `X`; built with `ite` and axiom-free `ite_eq_left/right`. |
| A self-isomorphism of `carry X` is where the adjoined point goes and a self-isomorphism of `X` | `autCarry`, `removePt_extendSwap`, `extendSwap_removePt`, `removePt_resp`, `extendSwap_resp` | Exact | N | Up to pointwise agreement. |
| The self-isomorphisms of `count n` and of `Seg n` number `n!` | `decEqCount`, `countFactIso`, `autCount`, `autConj`, `autSeg` | Exact | A+N | They correspond exactly to `Seg (fact n)`, up to pointwise agreement. |
| `n!` is the only such size | `aut_size_unique` | Exact | A+N | Any correspondence of the self-isomorphisms of `Seg n` with `Seg m` forces `m = fact n`. |

## 25 — The doubled register hosts mediation

Outside Paper II's scope (sequel). A **mediation** is a square root of the exchange: an operation
that, applied twice, is negation. This module is a first, rational version of the outline's
"the minimal host for mediation is the complex register".

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Every square is nonnegative | `zle_zero_zmul_self`, `SFrac.sq_nonneg` | Exact | N | For integers and rationals. |
| `−1` is negative | `SFrac.neg_one_not_nonneg` | Exact | N | — |
| The exchange has no square root among the rationals | `SFrac.no_sqrt_neg_one`, `SFrac.no_mediation` | Exact | N | No rational squares to `−1`, and no rational `r` has `r · (r · p) = −p` for every `p`. |
| The doubled register | `GQ`, `GQ.Eqv`, `GQ.eqv_def`, `GQ.eqv_refl`, `GQ.eqv_symm`, `GQ.eqv_trans`, `GQ.add`, `GQ.mul`, `GQ.neg` | Exact (definitions) | N | Pairs of rationals, compared componentwise; product `(a, b)(c, d) = (ac − bd, ad + bc)`. |
| It hosts a mediation | `GQ.rotate`, `GQ.rotate_rotate`, `GQ.rotate_congr` | Exact | N | The quarter turn `(a, b) ↦ (−b, a)` applied twice is negation, by definition. |
| `i` is the mediation | `GQ.i`, `GQ.mul_i_eqv_rotate`, `GQ.mul_congr_right`, `GQ.mul_i_mul_i`, `GQ.i_mul_i` | Exact | N | Multiplying by `i` is the quarter turn; twice is negation; `i · i = −1`. |
| The rationals embed, without gaining a mediation | `GQ.ofRat`, `GQ.ofRat_eqv_iff`, `GQ.i_not_rat`, `GQ.no_rat_sqrt_neg_one` | Exact | N | `i` is not an embedded rational, and no embedded rational squares to `−1`. |
| Identities used | `SFrac.zero_mul`, `SFrac.one_mul`, `SFrac.zero_add`, `SFrac.neg_zero` | Exact | N | — |
| Minimality: the only square roots of `−1` are `±i` | `GQ.sq_eqv_neg_one_iff` (27) | Exact | N | Proved in module 27. |
| Minimality over the reals (the outline's claim) | — | Missing | — | Needs the reals (halving tower). |

## 26 — The doubled register is a field

Outside Paper II's scope (sequel). All laws hold up to componentwise equality of Gaussian
rationals.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Rational identities used | `SFrac.neg_add`, `SFrac.neg_mul_left`, `SFrac.neg_mul_right`, `SFrac.neg_neg`, `SFrac.add_mul`, `SFrac.add_add_add_comm`, `SFrac.mul_zero`, `SFrac.mul_left_comm`, `SFrac.regroup`, `SFrac.re_assoc`, `SFrac.im_assoc` | Exact | N | — |
| Squares and sums of squares vanish only at zero | `SFrac.mul_key`, `SFrac.eq_of_sq_sum`, `SFrac.zmul_self_zero`, `SFrac.sq_eqv_zero`, `SFrac.le_add_of_nonneg`, `SFrac.eqv_zero_of_add_left`, `SFrac.eqv_zero_of_add_right` | Exact | N | `a² + b² = 2ab` forces `a = b` for naturals. |
| The Gaussian rationals are a commutative ring | `GQ.zero`, `GQ.one`, `GQ.add_congr`, `GQ.neg_congr`, `GQ.mul_congr`, `GQ.add_comm`, `GQ.add_assoc`, `GQ.add_zero`, `GQ.add_neg`, `GQ.mul_comm`, `GQ.mul_assoc`, `GQ.mul_one`, `GQ.mul_add`, `GQ.zero_ne_one` | Exact | N | — |
| Every nonzero element has an inverse: the conjugate over the norm | `GQ.norm`, `GQ.norm_eqv_zero`, `GQ.conj`, `GQ.mul_conj`, `GQ.exists_mul_inv` | Exact | N | The norm `a² + b²` vanishes only at zero; `z · conj z` is the norm; the inverse is `conj z` scaled by a rational inverse of the norm. Inverses are given as existence (the rational inverse of module 21 is existential). |

## 27 — The doubled register has exactly two scalar mediations

Outside Paper II's scope (sequel).

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Every integer is `±m` | `Signed`, `exists_signed`, `signed_mul`, `signed_eq_zero`, `eqv_zero_of_signed_zero` | Exact | N | — |
| A product is zero only if a factor is | `zmul_eqv_zero`, `SFrac.mul_eqv_zero` | Exact | N | For integers and rationals. |
| `x + x = 0` only for `x = 0`; `x² = 1` only for `x = ±1` | `SFrac.add_self_eqv_zero`, `SFrac.sq_eqv_one`, `SFrac.neg_mul_neg` | Exact | N | — |
| The square roots of `−1` are exactly `±i` | `GQ.neg_i_mul_neg_i`, `GQ.sq_eqv_neg_one_iff` | Exact | N | — |
| The doubled register has exactly two scalar mediations | `GQ.opMediator_mul_iff` (30), `GQ.stretchRotate`, `GQ.opMediator_stretchRotate`, `GQ.stretchRotate_not_mul` (31) | Exact (narrowing approved by the author 2026-12-20) | N | The multiplications that square to negation are exactly by `±i`. Non-scalar square roots of negation exist: `(a, b) ↦ (−2b, a/2)` is one and is not a multiplication (found by the Paper III audit, 2026-12-20). The original wording "exactly two mediations" was narrowed to scalar mediations and the module renamed accordingly. |

## 28 — Relating covers is exponentiation

Outside Paper II's scope (sequel). **Title and claim wording approved by the author 2026-12-20.**
Maps are compared **pointwise** (`FunAgree`), since equality of
maps would need `funext`.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Maps up to pointwise agreement, and their transport | `FunAgree`, `funAgree_def`, `funAgree_trans`, `SIso.precomp`, `SIso.postcomp`, `SIso.pairRight` | Exact (definitions) | L | Pre- and postcomposition with isomorphisms of sources and targets. |
| There is exactly one map out of `Empty` | `mapsEmpty` | Exact | N | The maps `Empty → Y` correspond to `Seg 1`, for every `Y`. |
| The first reduction counted: `Empty → Empty` is `0⁰ = 1` | `mapsEmptyEmpty` | Exact | N | The maps `Empty → Empty` correspond to `Seg (0 ^ 0)`; `0 ^ 0` reduces to `1`. |
| A map out of a carry is a map out of its content and where the adjoined point goes | `extendAt`, `mapsCarry` | Exact | L | Up to pointwise agreement. |
| Relating covers is exponentiation: the maps `Seg m → Seg n` number `n^m` | `mapsCount`, `mapsSeg` | Exact | A+N | They correspond exactly to `Seg (n ^ m)`, up to pointwise agreement. |
| `n^m` is the only such size | `maps_size_unique` | Exact | A+N | Any correspondence of the maps `Seg m → Seg n` with `Seg k` forces `k = n ^ m`. |
| Two map types between covers correspond iff their powers are equal | `nonempty_siso_maps_iff` | Exact | A+N | `Seg a → Seg b` and `Seg c → Seg d` correspond iff `b ^ a = d ^ c`. |
| The minimal binary is exponentiation on `{0, 1}` | `bit`, `codeCard`, `codeCard_def`, `codeCard_arrow`, `codeCountOfTrue`, `codeCountOfFalse`, `codeCountAt`, `codeCount` | Exact | A+N | Each `Code`, up to extensional equality, corresponds to `Seg (codeCard c)` with `codeCard c ∈ {0, 1}`; `codeCard (arrow a b) = codeCard b ^ codeCard a`, so Boolean implication is `b^a`. |

## 29 — Deciding potential is counting it

Outside Paper II's scope (sequel). **Title chosen and claim wording approved by the author
2026-12-20.** Predicates are compared **pointwise by `↔`** (`PredEqv`), since
equality of predicates would need `funext` and `propext`.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Decisions read as Booleans | `toBool`, `toBool_of`, `toBool_of_not`, `of_toBool`, `toBool_congr`, `toBool_decEq_true` | Exact | N | `toBool` is defined by matching on the decision. |
| Decided properties: a predicate with a decision at every point | `PredEqv`, `predEqv_def`, `predEqv_refl`, `predEqv_trans`, `Decided`, `decided_def`, `DecidedEqv` | Exact (definitions) | A | Decided properties are compared by their predicates only. |
| Decided properties are maps into the binary | `decidedBool` | Exact | N | Up to pointwise `↔` on one side and pointwise agreement on the other. |
| The decided properties of a cover of size `n` number `2^n` | `boolIsoSeg2`, `decidedSeg` | Exact | A+N | They correspond exactly to `Seg (2 ^ n)`. |
| `2^n` is the only such size | `decided_size_unique` | Exact | A+N | — |
| Counting all the properties of an inhabited type is excluded middle | `decOfSIsoPred`, `em_of_siso_pred`, `decEqSeg`, `em_of_count_pred` | Exact | N | If the predicates of an inhabited `X` correspond, up to pointwise `↔`, to any type with decidable equality (in particular any `Seg k`), then every proposition is decided, as data (`decOfSIsoPred`), hence `∀ p, p ∨ ¬p`. |
| The spectrum cannot be counted without excluded middle | `em_of_count_prop` | Exact | N | A correspondence of `Prop` (up to `↔`) with any `Seg k` gives `∀ p, p ∨ ¬p`. |
| With every proposition decided, all properties of a cover are counted; counting and deciding are interchangeable | `predCountOfDecidable`, `decOfCountPred`, `countPredOfDecidable`, `decOfSomeCountPred` | Exact | A+N | For `0 < n`, a count of the predicates of `Seg n` by some segment gives a decision `(p : Prop) → Decidable p`, and such a decision gives the count `Seg (2 ^ n)`, both as data (strengthened after the Paper III audit, 2026-12-20). From the proposition `∀ p, p ∨ ¬p` alone, building the data would need choice; that remark is not formalized. |
| The properties of the empty cover are counted outright | `predCountZero` | Exact | N | They correspond to `Seg 1 = Seg (2 ^ 0)`, with no hypothesis; so `0 < n` is needed above. |

## Infrastructure: a normalizer for commutative rings up to a relation (2026-12-20)

Not a framework claim; listed so that every cited name resolves and the method is recorded.
`NumberTheory/Ring.lean` (no imports) and `NumberTheory/RingInstances.lean`. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Commutative rings up to a relation, and their derived laws | `Ring.CRing`, `Ring.CRing.zero_add`, `Ring.CRing.one_mul`, `Ring.CRing.add_left_comm`, `Ring.CRing.mul_left_comm`, `Ring.CRing.add_mul`, `Ring.CRing.mul_zero`, `Ring.CRing.zero_mul`, `Ring.CRing.neg_unique`, `Ring.CRing.neg_neg`, `Ring.CRing.neg_zero`, `Ring.CRing.neg_add`, `Ring.CRing.neg_mul_left`, `Ring.CRing.neg_mul_right`, `Ring.CRing.neg_mul_neg`, `Ring.CRing.eqv_of_add_neg_eqv_zero` | Exact (definition and lemmas) | L | A structure bundling the operations, the relation and the laws. |
| Ring expressions and their evaluation | `Ring.Expr`, `Ring.v`, `Ring.numeral`, `Ring.eval`, `Ring.env` | Exact (definitions) | N | Variables, numerals (`n` read as `1 + ⋯ + 1`), `+`, `·`, `−`; `Ring.env` reads variable values from a list. |
| The check: flatten to signed monomials, sort, cancel | `Ring.norm`, `Ring.sortP`, `Ring.cancel`, `Ring.check` | Exact (definitions) | N | Computed by the kernel (`rfl`); structural recursion only. |
| Soundness: a successful check proves the identity in every commutative ring up to a relation | `Ring.eqv_of_check` | Exact | N | Only soundness is proved. A false identity fails to typecheck (tested: `a · b = a + b`). |
| Instances | `SFrac.cring`, `GQ.cring`, `Q5.cring` (31) | Exact | N | Rationals, Gaussian rationals, `ℚ(√5)`. |

### Rational tools for the limit step (`NumberTheory/RationalTools.lean`, 2026-12-20)

Infrastructure for Paper IV (stage 0). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Sign and magnitude of an integer, computed | `SFrac.signMag`, `SFrac.ofSignMag`, `SFrac.isometric_signMag`, `SFrac.sm`, `SFrac.eqv_signMag`, `SFrac.zneg_zneg_pt` | Exact | N | `a − b` as `±m` by structural recursion, without subtraction; every rational is `±m/d`. |
| Order: decidable `≤`, strict order | `SFrac.decLe`, `SFrac.lt`, `SFrac.lt_def`, `SFrac.le_of_lt`, `SFrac.lt_irrefl`, `SFrac.lt_of_lt_of_le`, `SFrac.lt_of_le_of_lt`, `SFrac.lt_congr`, `SFrac.lt_or_le`, `SFrac.add_le_add`, `SFrac.neg_nonpos`, `SFrac.nonpos_of_neg_nonneg`, `SFrac.eqv_zero_of_nonneg_of_neg_nonneg` | Exact | N | `lt p q := ¬ q ≤ p`; comparison is decided. |
| Order and addition | `SFrac.sub_add_cancel`, `SFrac.add_sub_cancel`, `SFrac.le_add_of_sub_le`, `SFrac.le_of_add_le_add_right`, `SFrac.add_le_add_left`, `SFrac.add_lt_add_right`, `SFrac.add_lt_add_left`, `SFrac.lt_add_of_pos`, `SFrac.sub_pos_of_lt` | Exact | N | Cancellation and strict monotonicity of addition. |
| Absolute value | `SFrac.abs`, `SFrac.abs_def`, `SFrac.abs_nonneg`, `SFrac.abs_cases`, `SFrac.abs_unique`, `SFrac.abs_congr`, `SFrac.abs_neg`, `SFrac.le_abs`, `SFrac.neg_le_abs`, `SFrac.abs_le`, `SFrac.abs_add_le`, `SFrac.abs_mul` | Exact | N | The unique nonnegative `±p`; triangle inequality; multiplicative. |
| A computed inverse | `SFrac.invOf`, `SFrac.inv`, `SFrac.inv_def`, `SFrac.mul_inv`, `SFrac.inv_congr` | Exact | N | A function (module 21 gave only existence); `p · inv p = 1` for `p ≠ 0`; respects equality on nonzero rationals; `inv 0 = 0`. |
| Numerals in the normalizer | `SFrac.eval_numeral` | Exact | N | The normalizer's numeral `n` evaluates to the rational `n`. |
| The Archimedean property and the dyadics | `two_pow_pos`, `le_two_pow`, `SFrac.le_ofNat_num`, `SFrac.dyadic`, `SFrac.dyadic_nonneg`, `SFrac.dyadic_pos`, `SFrac.dyadic_add_dyadic`, `SFrac.dyadic_le` | Exact | N | Every rational is below a natural; `1/2ⁿ⁺¹ + 1/2ⁿ⁺¹ = 1/2ⁿ`; below every positive rational lies a dyadic `1/2ᵈ`. |

## Registers and mediation: readings confirmed by the author (2026-12-20)

- **Registers.** The two orders of the minimal binary live in two registers: the **outward**
  order in the **radial** register (scaling), the **refinement** order in the **isometric**
  register (translation/rotation). On covers this is proved (19, W5): the isometric register is
  composing with a cover, the radial register is reading against one; refinement is unchanged by
  composing, and the outward order is refinement up to reading.
- **Ruling (author, 2026-12-23).** "The two registers" always means the two orders of the substrate on potential and
  distinction (04–07): the **outward** order (radial register) and the **refinement** order (isometric register). Coordinates,
  factors or operations of a later construction are not called registers; a claim about registers there says what the two
  orders see (as in 19 and 73).
- **Mediation** is the exchange of the two orders/registers of self-relation. **Each register
  cannot host its own mediator, so the other register must host it.**
- **Two presentations of a mediator, both defined in Lean:** the *point* mediator (the fixed
  point of the exchange swapping a pair: arithmetic mean isometrically, geometric mean radially)
  and the *operation* mediator (a square root of an exchange). That they are two presentations of
  the same content is proved for any pair (`mid_iff_opMediator`, 29: `m` mediates `{a, b}` iff
  acting by `m` twice is acting by `op a b`); relating them through `scaleAddress` is open.
- **`scaleAddress(s) = exp(2 log φ · s) = φ^(2s)`**: classically the one-parameter group
  isomorphism `(ℝ, +) ≅ (ℝ_{>0}, ×)`, normalized so that one full systole (`s = 1`) is `φ²`. So
  `scaleAddress(¼) = √φ`, the geometric mean of `1` and `φ`; and `i` is the geometric mean of
  `φ` and `ψ` (`φψ = −1`), whose arithmetic mean is `½` (`φ + ψ = 1`). Not yet formalized: needs
  `ℚ(√5)` for `φ, ψ`, and the reals for `scaleAddress` itself.
- **The halving tower (author's reading, 2026-12-20):** one tower with two presentations, isometric
  (the dyadic rationals `k/2ⁿ`, each level halving the last) and radial (the powers `φ^(k/2ⁿ)`, each
  level taking square roots); `scaleAddress` is expected to carry one presentation to the other.
  Not yet formalized; the formal statement is to be agreed before Paper IV's modules.
- **Apartness and approximate splitting (author's decision, 2026-12-20):** from the reals on, where
  equality is not decidable, distinctions are witnessed by apartness, and case splits use
  approximate splitting (`a < b → x < b ∨ a < x`), each where necessary.
- **Approved wording (2026-12-20):** mediating the isometric binary (√φ) "forces leaving `ℚ`";
  `i` "forces leaving the line". "The continuum" is reserved for the limit step (completing the
  tower of mediations), not for any single mediator.

## 30 — Each register hosts the other's mediator

Outside Paper II's scope (sequel). **Title approved by the author 2026-12-20**; the readings
above are the author's.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Point mediator: the fixed point of the exchange swapping a pair | `Mid`, `mid_def` | Exact (definition) | L | `Mid eqv op a b m` is `op m m ~ op a b`: for `+` the arithmetic mean, for `·` the geometric mean. |
| …it is the fixed point of the swap, isometrically | `SFrac.isoSwap`, `SFrac.isoSwap_fixed_iff` | Exact | N | `x ↦ (a + b) − x` fixes exactly the arithmetic means. |
| …and radially | `SFrac.radSwap_fixed_iff` | Exact | N | Given an inverse `y` of `m`, `(a · b) · y ~ m` iff `m · m ~ a · b`. The radial swap is stated through a supplied inverse, since rational inverses are existential (21). |
| Operation mediator: a square root of an exchange | `OpMediator`, `opMediator_def` | Exact (definition) | L | Respects the relation, and applied twice is the exchange. |
| The two registers' mediators correspond under a map from one operation to the other | `mid_map`, `mid_of_map` | Exact | L | A map sending `op₁` to `op₂` (e.g. sums to products, as `scaleAddress` does) and respecting the relation carries point mediators forward, and back if it reflects the relation. |
| The point and operation mediators are two presentations of the same content, for any pair | `mid_iff_opMediator`, `opMediator_congr`, `SFrac.radMid_iff_opMediator`, `SFrac.isoMid_iff_opMediator`, `GQ.radMid_iff_opMediator`, `GQ.isoMid_iff_opMediator` | Exact | N | For an equivalence `≈` and an associative operation with a unit that respects `≈` (the theorem's hypotheses): `m` is a point mediator of `{a, b}` iff acting by `m` twice is acting by `op a b`. Radially: `m` is a geometric mean of `a, b` iff multiplying by `m` is a square root of multiplying by `ab` (the author's statement, 2026-12-20); isometrically: `m` is an arithmetic mean iff translating by `m` is a square root of translating by `a + b`. Proved for the rationals and the Gaussian rationals. The operation side is *acting by an element*; operation mediators that are not actions need not correspond (e.g. `GQ.stretchRotate`). `scaleAddress` carries means of one register to means of the other on the tower and on the reals (37, 40–42). |
| …on `{1, −1}`, where multiplying by `ab = −1` is the exchange (negation) itself | `GQ.mul_neg_one`, `GQ.neg_one_eqv`, `GQ.mid_one_neg_one_iff_opMediator`, `GQ.opMediator_mul_iff` | Exact | N | In the doubled register, `m` is a point mediator of `1` and `−1` exactly when multiplying by `m` is an operation mediator of negation (reading approved by the author 2026-12-20); hence the scalings squaring to negation are exactly `±i`. |
| In a linear order a point mediator is unique | `fixed_unique_of_antitone`, `SFrac.isoSwap_antitone`, `SFrac.isoMid_unique` | Exact | N | An order-reversing map has at most one fixed point; so the arithmetic mean of two rationals is unique. |
| The refinement register cannot host its own mediator | `not_iff_not_self` (06), `no_opMediator_not` | Exact | L | Negation has no fixed point in `Prop`, and no map `Prop → Prop` respecting `↔` squares to negation (proved constructively). Class of maps: every map respecting `↔`. |
| The isometric register cannot host its own mediator; the radial register hosts it | `add_self_ne_add_self_succ`, `no_int_mid_zero_one`, `SFrac.half`, `SFrac.add_half_half`, `SFrac.mid_zero_one_half` | Exact | N | No integer is the arithmetic mean of `0` and `1`; among the ratios, `½` is. A statement about points (means), not about acts: as a bare map, negation of the integers has a square root (`Middle.bareRoot_mediates`, 67), but none preserving or reversing the order (`Middle.no_order_act_int`). |
| The radial register cannot host its own mediator | `two_mul_two_mul`, `half_sq_step`, `no_sq_eq_two_sq_aux`, `no_sq_eq_two_sq`, `SFrac.two`, `SFrac.no_sq_eqv_two`, `SFrac.no_mid_one_two`, `SFrac.no_mid_one_neg_one`, `SFrac.no_scalar_opMediator` | Exact | N | No rational is the geometric mean of `1` and `2` (`√2` is irrational, by descent through Euclid's lemma) or of `1` and `−1`; no rational scaling squares to negation. Class of maps: scalings. |
| The isometric register (rotation) hosts the radial mediator `i` | `GQ.mid_one_neg_one_i`, `GQ.opMediator_rotate` | Exact | N | `i` is a geometric mean of `1` and `−1` (the product `φψ` is also `−1`); the quarter turn is an operation mediator of negation. "Forces leaving the line" (approved wording). |
| Over `ℚ` the registers are not exchanged: `scaleAddress` needs the limit step | `SFrac.add_mul_half`, `SFrac.no_exp_reaches_two` | Exact | N | No map from the rationals that turns sums into products, respecting equality, reaches `2`: every rational has a half, but `2` has no rational square root. So no rational `scaleAddress`-like map is onto the positive rationals. |
| `√φ` is not rational, nor even in `ℚ(√5)` | `Q5.no_sqrt_phi`, `Q5.no_mid_one_phi` (31) | Exact | N | Proved in module 31. |
| `i` is the geometric mean of `φ` and `ψ` | `Q5.no_mid_phi_psi`, `Q5i.mid_phi_psi_i`, `Q5i.mid_phi_psi_neg_i` (31) | Exact | N | Proved in module 31: none in `ℚ(√5)`; in `ℚ(√5, i)` exactly `i` and `−i` (`Q5i.mid_phi_psi_iff`). |
| `scaleAddress` itself, `√φ = scaleAddress(¼)` | `Real.expR_phi_sq_dyad`, `Real.scaleDyad_one`, `Real.radial_two_mul_self` (36, 37, 41) | Exact | N | Done in modules 36–42: base `φ²` at `1/4` is `radial 2`, whose square is `φ`. |

## 31 — The golden binary is where the exchanges agree

Outside Paper II's scope (sequel). **Title chosen by the author 2026-12-20**; the four headline
claims (`φ + ψ = 1`, `φψ = −1`, `½` is their arithmetic
mean, `√φ ∉ ℚ(√5)`) are the author's. `Q5` is `ℚ(√5)` as pairs `a + b√5`, compared
componentwise.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| `√5` is irrational, so the pairs are a genuine extension | `prime_five`, `mul_mul_self_comm`, `prime_sq_step`, `no_sq_eq_prime_sq_aux`, `no_sq_eq_prime_sq`, `SFrac.no_sq_eqv_prime`, `SFrac.five`, `SFrac.no_sq_eqv_five` | Exact | N | No rational squares to any prime (descent through Euclid's lemma); `5` is prime by the computed decision `decIsPrime` of 23, evaluated by `rfl`. |
| `ℚ(√5)` as pairs | `Q5`, `Q5.Eqv`, `Q5.eqv_def`, `Q5.eqv_refl`, `Q5.eqv_symm`, `Q5.eqv_trans`, `Q5.ofRat`, `Q5.ofRat_eqv_iff`, `Q5.one`, `Q5.add`, `Q5.neg`, `Q5.mul`, `Q5.sqrt5`, `Q5.sqrt5_sq` | Exact (definitions) | N | `(a + b√5)(c + d√5) = (ac + 5bd) + (ad + bc)√5`; `√5 · √5 = 5`. |
| `ℚ(√5)` is a commutative ring | `Q5.zero`, `Q5.add_congr`, `Q5.neg_congr`, `Q5.mul_congr`, `Q5.add_assoc`, `Q5.add_comm`, `Q5.add_zero`, `Q5.add_neg`, `Q5.mul_comm`, `Q5.mul_one`, `Q5.mul_assoc`, `Q5.mul_add`, `Q5.cring` | Exact | N | Up to componentwise equality; the multiplicative laws are proved by the normalizer (`Ring.eqv_of_check`), with `5` as a variable. Inverses (a field) are not proved. |
| The golden pair | `Q5.phi`, `Q5.psi`, `Q5.phi_sq`, `Q5.psi_sq` | Exact | N | `φ = (1 + √5)/2`, `ψ = (1 − √5)/2`, both roots of `x² = x + 1`. |
| `φ + ψ = 1` | `Q5.phi_add_psi` | Exact | N | — |
| `φψ = −1` | `Q5.phi_mul_psi` | Exact | N | — |
| `½` is the arithmetic mean of `φ` and `ψ`: the isometric mediator is hosted | `Q5.mid_phi_psi_half` | Exact | N | `½ + ½ = φ + ψ`, with `½` rational. |
| `φ` and `ψ` have no geometric mean in `ℚ(√5)`: the radial mediator forces leaving the line | `Q5.re_sq_nonneg`, `Q5.no_sq_eqv_neg_one`, `Q5.no_mid_phi_psi` | Exact | N | A square's rational part `a² + 5b²` is nonnegative, so no square is `φψ = −1`. |
| `√φ` is not in `ℚ(√5)`: the binary `{1, φ}` lies in the register, its radial mediator does not | `Q5.no_sqrt_phi`, `Q5.no_mid_one_phi` | Exact | N | From `(a + b√5)² = φ`: `a² + 5b² = ½` and `2ab = ½`, hence `(a² − 5b²)² = ¼ − 5/4 = −1`, impossible. This is the norm argument `N(φ) = φψ = −1`, written out. |
| Auxiliary rational identities | `SFrac.sq_add_eqv`, `SFrac.sq_sub_eqv`, `SFrac.mul_sq_sq` | Exact | N | Proved by the normalizer; not used by the theorems (the identities inside `Q5.no_sqrt_phi` and `SFrac.no_golden_root` are inline normalizer calls). |
| `φ` is irrational (no rational root of `x² = x + 1`) | `SFrac.no_golden_root` | Exact | N | From `r² = r + 1`, `(2r − 1)² = 5`, contradicting `SFrac.no_sq_eqv_five`. |
| Where the golden binary comes from: the points where the isometric exchange `x ↦ 1 − x` (fixing `½`) and the radial exchange `x ↦ −1/x` (fixing `±i`) agree | `exchanges_agree_iff_cring`, `SFrac.add_neg_eqv_iff`, `SFrac.exchanges_agree_iff`, `SFrac.no_exchanges_agree`, `Q5.one_sub_phi`, `Q5.one_sub_psi`, `Q5.phi_mul_one_sub_phi` | Exact (reading adopted by the author through the module title, 2026-12-20) | N | In every commutative ring up to a relation (`exchanges_agree_iff_cring`), `x (1 − x) = −1` iff `x² = x + 1`; no rational satisfies it; in `ℚ(√5)`, both exchanges swap `φ` and `ψ`. So `{φ, ψ}` is the binary swapped by both exchanges at once; its isometric mediator is `½` and its radial mediators are `±i`, the respective fixed points. |
| `ℚ(√5, i)` as pairs `u + v√5` over the Gaussian rationals | `Q5i`, `Q5i.Eqv`, `Q5i.eqv_def`, `Q5i.eqv_refl`, `Q5i.eqv_symm`, `Q5i.eqv_trans`, `Q5i.ofQ5`, `Q5i.ofQ5_eqv_iff`, `Q5i.neg`, `Q5i.mul`, `Q5i.mul_congr`, `Q5i.i`, `Q5i.i_mul_i`, `Q5i.i_not_Q5` | Exact (definitions and facts) | N | `(u + v√5)(u' + v'√5) = (uu' + 5vv') + (uv' + vu')√5`; `i² = −1`; `i` is not in `ℚ(√5)`. Built over `GQ` so that the field laws of 26–26 apply. |
| Gaussian-rational facts used | `SFrac.decEqv`, `SFrac.five_ne_zero`, `GQ.decEqv`, `GQ.zero_mul`, `GQ.mul_zero`, `GQ.zero_add`, `GQ.neg_zero`, `GQ.add_self_eqv_zero`, `GQ.mul_eqv_zero`, `GQ.no_five_sq_eqv_neg_one` | Exact | N | Equality is decided by computation; a product is zero only if a factor is (by the inverse of 26, after deciding whether the first factor is zero); `5v² = −1` has no solution (`√5` irrational, squares nonnegative). |
| Adjoining `i` hosts the radial mediator of the golden binary | `Q5i.mid_phi_psi_i`, `Q5i.mid_phi_psi_neg_i` | Exact | N | `i · i = φ · ψ` and `(−i)(−i) = φ · ψ`. |
| …and `±i` are the only geometric means of `φ` and `ψ` in `ℚ(√5, i)` | `Q5i.mid_phi_psi_iff` | Exact | N | `z = u + v√5` with `z² = −1` forces `uv = 0`; `v = 0` gives `u = ±i` (27); `u = 0` gives `5v² = −1`, impossible. |

---

# Part IV — The limit step (modules 32–39)

Paper IV: the reals as the limit of the halving tower, `scaleAddress`, and the complex register.
Decisions recorded in Part III ("Registers and mediation"): regular
sequences with dyadic modulus, compared with Dedekind cuts; apartness and approximate splitting
where necessary; the halving tower has an isometric and a radial presentation.

## 32 — Halving self-relation is the dyadic tower

**Title approved by the author 2026-12-20; the claims (each level halves the last; `½` is the first
halving; the dyadics are dense in `ℚ`) are the author's.** The isometric presentation of the halving
tower. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The levels of the tower | `SFrac.dyad`, `SFrac.AtLevel`, `SFrac.atLevel_def`, `SFrac.IsDyadic`, `SFrac.isDyadic_def`, `SFrac.dyadic_eq_dyad`, `SFrac.atLevel_dyad`, `SFrac.atLevel_congr`, `SFrac.dyad_congr`, `two_pow_add` | Exact (definitions) | N | Level `n` is the rationals `k/2ⁿ`; dyadic = at some level. |
| Each level halves the last | `SFrac.dyad_eqv_double`, `SFrac.atLevel_succ`, `SFrac.atLevel_mono`, `SFrac.half_mul_dyad`, `SFrac.dyadic_add_dyadic` (RationalTools) | Exact | N | Every level lies in the next; halving carries level `n` into level `n + 1`; the step `1/2ⁿ⁺¹` is half the step `1/2ⁿ`. |
| The tower is generated by mediation | `SFrac.ofInt_zadd`, `SFrac.dyad_eqv_mul`, `SFrac.mid_consecutive`, `nat_even_or_odd`, `SFrac.int_even_or_odd`, `SFrac.atLevel_succ_cases` | Exact | N | Every point of level `n + 1` is a point of level `n` or the arithmetic mean (isometric mediator, 29) of two consecutive points of level `n`. |
| `½` is the first halving | `SFrac.half_first_halving` | Exact | N | `½` is the arithmetic mean of `0` and `1` (the level-`0` points), lies at level `1`, and not at level `0`. |
| The dyadics form a ring containing the integers, closed under halving | `SFrac.isDyadic_dyad`, `SFrac.isDyadic_congr`, `SFrac.isDyadic_ofInt`, `SFrac.isDyadic_neg`, `SFrac.dyad_add`, `SFrac.dyad_mul`, `SFrac.isDyadic_add`, `SFrac.isDyadic_mul`, `SFrac.isDyadic_half_mul` | Exact | N | Closed under `+`, `−`, `·`, halving; the integers are level `0`. |
| The tower does not exhaust the rationals | `SFrac.three_not_dvd_two_pow`, `SFrac.third`, `SFrac.not_isDyadic_third` | Exact | N | `1/3` is at no level. |
| The dyadics are dense in the rationals | `SFrac.le_dyadic_of_divMod`, `SFrac.exists_dyad_near_nat`, `SFrac.exists_dyad_near`, `SFrac.exists_dyadic_between` | Exact | N | Every rational is within `1/2ⁿ` of a point of level `n`; between any `p < q` lies a dyadic. |

## 33 — The limits of the halving tower are the reals

**Title approved by the author 2026-12-20.** Construction chosen by the author: regular sequences
with dyadic modulus (the comparison with Dedekind cuts is to follow). No axioms; no choice.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Rational distance and dyadic bounds | `SFrac.dist`, `SFrac.dist_def`, `SFrac.dist_nonneg`, `SFrac.abs_zero`, `SFrac.dist_self`, `SFrac.dist_comm`, `SFrac.dist_congr`, `SFrac.dist_triangle`, `SFrac.dist_add_add`, `SFrac.dist_neg`, `SFrac.abs_eqv_zero`, `SFrac.eqv_of_dist_eqv_zero`, `SFrac.dyadic_succ_lt`, `SFrac.dyadic_anti`, `SFrac.four`, `SFrac.four_succ_succ`, `SFrac.four_anti`, `SFrac.two_le_four`, `SFrac.eqv_zero_of_le_dyadic`, `SFrac.sub_le_of_le_add`, `SFrac.le_of_le_add_dyadic` | Exact | N | Auxiliary. A nonnegative rational below every `1/2ᵏ` is zero; `a ≤ b + 1/2ʲ` for all `j` gives `a ≤ b` (by the computed order of the rationals). |
| A near point of a level, computed | `SFrac.nearNat`, `SFrac.nearW`, `SFrac.nearDyad`, `SFrac.dist_nearDyad_le` | Exact | N | A point of level `n` within `1/2ⁿ`, from the computed division of 22 (truncating toward zero; not the nearest point, corrected 2026-12-20 after the Paper IV audit); no choice. |
| A real is a sequence regular along the halving tower | `Real`, `Real.seq`, `Real.reg` | Exact (definition) | N | `|xₘ − xₙ| ≤ 1/2ᵐ + 1/2ⁿ`. |
| Equality of reals, an equivalence | `Real.Eqv`, `Real.eqv_def`, `Real.eqv_refl`, `Real.eqv_symm`, `Real.eqv_trans`, `Real.eqv_of_pointwise`, `Real.eqv_of_close4` | Exact | N | For every `k`, the terms are eventually within `1/2ᵏ`. A setoid, not a quotient. |
| …agrees with Bishop's equality | `Real.eqv_of_close`, `Real.close_of_eqv` | Exact | N | Equal iff `|xₙ − yₙ| ≤ 2/2ⁿ` for every `n` (Bishop–Bridges, Lemma 2.3 in dyadic form). |
| The limits of the halving tower are the reals | `Real.towerSeq`, `Real.towerSeq_atLevel`, `Real.towerSeq_eqv` | Exact | N | Every real equals a real whose `n`-th term lies on level `n + 2` of the tower (computed). Conversely, a regular sequence of tower points is a real by definition. |
| The rationals embed faithfully | `Real.ofRat`, `Real.ofRat_eqv_iff` | Exact | N | Constant sequences. |
| Addition and negation: an abelian group up to equality | `Real.add`, `Real.neg`, `Real.zero`, `Real.add_congr`, `Real.neg_congr`, `Real.add_comm`, `Real.add_assoc`, `Real.add_zero`, `Real.add_neg` | Exact | N | `(x + y)ₙ = x_{n+1} + y_{n+1}`. |
| Rational tools for products | `SFrac.sub_nonneg_of_le`, `SFrac.le_of_sub_nonneg`, `SFrac.mul_le_mul_of_nonneg_right`, `SFrac.mul_le_mul_nonneg`, `SFrac.dist_mul_le`, `SFrac.ofNat`, `SFrac.ofNat_nonneg`, `SFrac.ofNat_add`, `SFrac.ofNat_mul`, `SFrac.mul_dyadic_le`, `SFrac.mul_four_le` | Exact | N | Auxiliary; `|pq − p'q'| ≤ B·|q − q'| + C·|p − p'|`. |
| Every real is bounded, computably | `Real.bound`, `Real.bound_def`, `Real.abs_le_bound` | Exact | N | `|xₙ| ≤ B(x)` for every `n`, where `B(x)` is the absolute value of the numerator of `x₀` plus `2` (earlier described as `⌈|x₀|⌉ + 2`, corrected 2026-12-20 after the Paper IV audit). |
| Multiplication: a commutative ring up to equality | `Real.four_nonneg`, `Real.dyadic_add_nonneg`, `Real.dist_le_four`, `Real.eqv_of_const_four`, `Real.mulShift`, `Real.mul`, `Real.one`, `Real.mul_congr`, `Real.mul_comm`, `Real.mul_one`, `Real.mul_assoc`, `Real.mul_add`, `Real.zero_ne_one`, `Real.ofRat_add`, `Real.ofRat_mul` | Exact | N | `(x y)ₙ = x_{n+s} y_{n+s}` with `s` the sum of the bounds. With the additive laws, every commutative-ring law holds up to equality; the rationals embed as a subring. Inverses, order and apartness are next. |
| Dedekind cuts | `Cut` | Exact (definition) | N | Two properties of the rationals (below, above), respecting equality, inhabited, rounded, disjoint, located. |
| Every real gives a Dedekind cut, without choice | `SFrac.lt_of_lt_of_lt`, `SFrac.lt_of_add_lt_add_right`, `SFrac.le_add_of_dist_le`, `SFrac.exists_room`, `Real.Below`, `Real.Above`, `Real.below_def`, `Real.above_def`, `Real.seq_le_add`, `Real.below_open`, `Real.above_open`, `Real.toCut` | Exact | N | `q` is below `x` if `q + 1/2ⁿ < xₙ` for some `n`. Locatedness compares rationals (a computed decision); no choice. |
| Equal reals give the same cut | `Real.below_of_eqv`, `Real.above_of_eqv` | Exact | N | One direction each; with symmetry of `Real.Eqv`, the cuts agree. |
| From a cut back to a real | `DecidedCut.toReal`, `DecidedCut.toCut_toReal` (34) | Exact | N | For a cut whose locatedness comes as a decision (data), with a rational below and above: proved in module 34. For an arbitrary cut (locatedness only a proposition) no real is constructed: that would need a choice principle. |
| The reals as a commutative ring for the normalizer | `Real.cring` | Exact (definition) | N | Ring identities between reals are proved by `Ring.eqv_of_check`. |

## 34 — The reals are distinguished by apartness

**Title approved by the author 2026-12-20.** The scope (order,
apartness, approximate splitting, inverses; the converse comparison with cuts) is the author's.
No axioms; no choice.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Rational tools | `SFrac.lt_of_add_lt_add_left`, `SFrac.le_add_of_le_sub`, `SFrac.le_sub_of_add_le`, `SFrac.dyadic_add_le_of_le`, `SFrac.not_eqv_zero_of_le_abs`, `SFrac.mul_pos`, `SFrac.mul_lt_mul_of_pos_left`, `SFrac.mul_lt_mul_of_pos_left.sub_nonpos_of_le`, `SFrac.dyadic_mul_two_pow`, `SFrac.abs_inv_le`, `SFrac.inv_sub_inv`, `SFrac.dist_inv_le` | Exact | N | Auxiliary. |
| Positivity | `Real.Pos`, `Real.pos_def`, `Real.pos_iff_below`, `Real.pos_congr`, `Real.pos_eventually`, `Real.pos_of_eventually`, `Real.pos_add`, `Real.dyadic_mul_dyadic`, `Real.pos_mul`, `Real.pos_one` | Exact | N | `1/2ⁿ < xₙ` for some `n` (Bishop); `0` below `x` in its cut; eventually bounded below by a dyadic; closed under sums and products. |
| A single gap suffices | `Real.pos_sub_of_gap` | Exact | N | If `aₙ > bₙ + 2/2ⁿ` at some `n`, then `a − b > 0`. |
| Order | `Real.Lt`, `Real.lt_def`, `Real.lt_congr'`, `Real.lt_irrefl'`, `Real.lt_trans'`, `Real.lt_add_right'`, `Real.pos_iff_lt` | Exact | N | `x < y` iff `y − x > 0`. |
| Approximate splitting | `Real.lt_or_lt_of_lt` | Exact | N | If `x < y`, then `x < z` or `z < y`; the case split compares rationals (decided). |
| Apartness, tight | `Real.Apart`, `Real.apart_def`, `Real.apart_symm`, `Real.apart_irrefl`, `Real.apart_congr`, `Real.apart_cotrans`, `Real.not_apart_of_eqv`, `Real.eqv_of_not_apart`, `Real.eqv_iff_not_apart` | Exact | N | Symmetric, irreflexive, cotransitive; equal iff not apart (no excluded middle: each index is decided). |
| A real is invertible exactly when it is apart from zero | `Real.abs_eventually_of_apart_zero`, `Real.invOfBound`, `Real.mul_invOfBound`, `Real.exists_inv_of_apart_zero`, `Real.ofNat_succ_pos`, `Real.apart_zero_of_mul_eqv_one`, `Real.apart_zero_iff_invertible` | Exact | N | Given the bound as data the inverse is computed: `(1/x)ₖ = 1/x_{(k+N)+2j}`. From apartness (a proposition) the inverse is given as an existence statement. |
| A decided cut gives a real, and its cut is the original cut | `DecidedCut`, `DecidedCut.lower_of_le`, `DecidedCut.upper_of_le`, `DecidedCut.lt_of_lower_upper`, `DecidedCut.Bracket`, `DecidedCut.Bracket.len`, `DecidedCut.quarter`, `DecidedCut.quarter_nonneg`, `DecidedCut.two_quarters_lt_one`, `DecidedCut.len_pos`, `DecidedCut.Bracket.delta`, `DecidedCut.delta_nonneg`, `DecidedCut.Bracket.inner_lt`, `DecidedCut.Bracket.stepOf`, `DecidedCut.Bracket.step`, `DecidedCut.Bracket.stepOf_len`, `DecidedCut.Bracket.stepOf_l`, `DecidedCut.Bracket.stepOf_u`, `DecidedCut.start`, `DecidedCut.iter`, `DecidedCut.iter_l_mono`, `DecidedCut.iter_u_anti`, `DecidedCut.len_nonneg`, `DecidedCut.iter_len_three`, `DecidedCut.iter_len_le`, `DecidedCut.ofNat_le`, `DecidedCut.lenBound`, `DecidedCut.idx`, `DecidedCut.len_idx_le`, `DecidedCut.dist_l_le_len`, `DecidedCut.u_le_l_add`, `DecidedCut.toReal`, `DecidedCut.below_toReal_iff`, `DecidedCut.above_toReal_iff`, `DecidedCut.toCut_toReal` | Exact | N | Narrow the bracket by asking about the points a quarter in from each end (length × 3/4; three steps at least halve it), and read the lower ends at steps `3(n + M)`. With `Real.toCut`: sequences give cuts freely; cuts give sequences exactly when locatedness is decided. |
| A real decides its cut; a cut is the cut of a real exactly when its locatedness can be given as a decision | `Real.locate`, `Real.lowerPt`, `Real.upperPt`, `Real.below_lowerPt`, `Real.above_upperPt`, `DecidedCut.ofReal`, `DecidedCut.ofReal_toCut`, `Real.toDecidedCut`, `Real.toDecidedCut_toCut` | Exact | N | Added 2026-12-20 after the Paper IV audit, which found "exactly when" proved in one direction only. The locatedness of a real's cut is computed (`PSum`, data) by one comparison of rationals; every cut agreeing pointwise with a real's cut is a decided cut with that cut. With `DecidedCut.toReal` and `DecidedCut.toCut_toReal`, both directions are constructions. Not claimed: a real from an arbitrary cut (locatedness only a proposition). Prior work: the construction from a decided cut is the one behind HoTT book §11.4 (an untruncated decision of locatedness) and Booij's *locators* (2020). |

## 35 — The limits of the reals are reals

**Title approved by the author 2026-12-20.** Completeness with the
fixed modulus of the tower; no axioms, no choice.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Distance between reals (Bishop's form) | `Real.DistLe`, `Real.distLe_def`, `Real.four_eqv_mul`, `Real.distLe_of_slack`, `Real.distLe_zero_iff`, `Real.distLe_congr` | Exact | N | `|x − y| ≤ ε` iff `|xₖ − yₖ| ≤ ε + 2/2ᵏ` for all `k`; any constant slack suffices; distance `0` is equality. |
| A regular sequence of reals converges | `Real.IsRegSeq`, `Real.isRegSeq_def`, `Real.Tendsto`, `Real.tendsto_def`, `Real.lim`, `Real.tendsto_lim` | Exact | N | The limit is the diagonal `(X_{n+2})_{n+2}`, with `|Xₙ − lim X| ≤ 1/2ⁿ`. |
| Limits are unique and respect equality | `Real.tendsto_unique`, `Real.tendsto_congr`, `Real.lim_congr` | Exact | N | — |
| Every real is the limit of its own terms | `Real.tendsto_ofRat_seq` | Exact | N | As constant reals. |

## 36 — Radial halving is taking square roots

**Title approved by the author 2026-12-20.** The radial
presentation of the halving tower (the author's reading: one tower, two presentations). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| A computed integer square root | `isqrtGo`, `isqrt`, `not_le_of_ble_false`, `isqrtGo_spec`, `isqrt_spec` | Exact | N | `⌊√N⌋² ≤ N < (⌊√N⌋ + 1)²`, by a downward search. |
| Fractions with natural numerators; nonnegative parts | `SFrac.natFrac`, `SFrac.natFrac_nonneg`, `SFrac.le_natFrac_iff`, `SFrac.mul_natFrac`, `SFrac.dd_pp`, `SFrac.posPart`, `SFrac.clamp`, `SFrac.clamp_nonneg`, `SFrac.clamp_eqv_half`, `SFrac.clamp_eqv_of_nonneg`, `SFrac.abs_half_mul`, `SFrac.half_add_self`, `SFrac.abs_sub_abs_le`, `SFrac.dist_clamp_le`, `SFrac.dist_clamp_self_le` | Exact | N | Auxiliary; `q⁺ = (q + |q|)/2` does not increase distances. |
| Rational brackets of square roots | `SFrac.sqrtDen_pos`, `SFrac.sqrtRad`, `SFrac.sqrtApprox`, `SFrac.sqrtUpper`, `SFrac.sqrtApprox_nonneg`, `SFrac.sqrtUpper_nonneg`, `SFrac.sqrtApprox_sq_le`, `SFrac.lt_sqrtUpper_sq`, `SFrac.sqrtUpper_le` | Exact | N | `s² ≤ q⁺ < t²`, `t ≤ s + 1/2ⁿ`. |
| Nonnegative brackets of near values are near | `SFrac.lt_of_sub_pos`, `SFrac.mul_self_lt_mul_self`, `SFrac.sq_add_sq_le`, `SFrac.le_of_brackets`, `SFrac.dist_le_of_brackets` | Exact | N | If `|A − B| ≤ δ²` then the brackets lie within `δ + e`. |
| Square roots of reals | `Real.NonNeg`, `Real.nonNeg_def`, `Real.sqrtIdx`, `Real.dyadic_sqrtIdx`, `Real.dyadic_le_add_left`, `Real.dyadic_le_add_right`, `Real.sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_congr`, `Real.sqrt_mul_self` | Exact | N | For `x ≥ 0`, `(√x)² = x`; `√x ≥ 0`; respects equality. |
| Nonnegative square roots are unique | `Real.nonNeg_ofRat`, `Real.nonNeg_mul_self`, `Real.not_pos_zero`, `Real.pos_add_nonneg`, `Real.not_lt_of_sq_eqv`, `Real.eqv_of_mul_self_eqv`, `Real.sqrt_mul_self_eqv` | Exact | N | Via tightness of apartness (34). |
| The golden ratio as a real | `Real.sqrt5`, `Real.sqrt5_mul_self`, `Real.phi`, `Real.phi_nonneg`, `Real.phi_mul_self` | Exact | N | `φ = (1 + √5)/2`, `φ² = φ + 1` (one normalizer identity plus three vanishing terms). |
| The radial tower: each level squares to the last and is the geometric mean of 1 and the last | `Real.radial`, `Real.radial_nonneg`, `Real.radial_succ_mul_self`, `Real.radial_mid` | Exact | N | Levels `φ², φ, √φ, …`, matching the isometric levels `1, ½, ¼, …` (32). |
| `√φ` is the geometric mean of 1 and φ | `Real.radial_one`, `Real.radial_two_mul_self`, `Real.mid_one_phi_radial_two` | Exact | N | `√φ` (absent from `ℚ(√5)`, 31) exists as a real. |
| One tower, two presentations, carried by `scaleAddress` | `Real.scaleDyad`, `Real.scaleDyad_one`, `Real.scaleDyad_add`, `Real.mid_scaleDyad` (37); `Real.scale_iso_phi_sq`, `Real.mid_expR`, `Real.mid_logR` (40–42) | Exact | N | On the tower's points (37) and, since 2026-12-21, on the continua: `scaleAddress` is an isomorphism `(ℝ, +) ≅ (ℝ>0, ×)` carrying means to means both ways (42). |

## 37 — Scale addressing carries the isometric mediator to the radial

Title approved by the author 2026-12-20. `scaleAddress(s) = φ^{2s}`, defined on the points of the
halving tower: the address of `k/2ⁿ` is `(radial n)ᵏ`, the `k`-th power of the `n`-th radial level
(36). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Natural powers of a real | `Real.pow`, `Real.pow_zero`, `Real.pow_succ`, `Real.pow_one`, `Real.pow_congr`, `Real.pow_add`, `Real.pow_add_self` | Exact (definitions and lemmas) | N | `x^(k+l) = x^k x^l` and `x^(k+k) = (x·x)^k`, up to equality of reals. |
| The scale address of a tower point | `Real.scaleDyad`, `Real.scaleDyad_def`, `Real.scaleDyad_zero` | Exact (definition) | N | `scaleDyad k n = (radial n)ᵏ`, the address of `k/2ⁿ`; the address of `0` is `1`. |
| It is well defined on the tower | `Real.scaleDyad_double`, `Real.scaleDyad_shift` | Exact | N | `2k/2ⁿ⁺¹` and `k/2ⁿ` (more generally `k·2ᵐ/2ⁿ⁺ᵐ` and `k/2ⁿ`) have the same address. |
| One tower, two presentations | `Real.scaleDyad_one`, `Real.scaleDyad_one_zero` | Exact | N | The isometric level `1/2ⁿ` goes to the radial level `n`, and `1` to `φ²`. |
| Scale addressing turns sums into products | `Real.scaleDyad_add` | Exact | N | For points of one level: the address of `(k + l)/2ⁿ` is the product of the addresses. |
| It carries the isometric mediator to the radial mediator | `Real.mid_scaleDyad`, `Real.mid_scaleDyad_consecutive` | Exact | N | If `m` is the arithmetic mean of `k` and `l`, the address of `m/2ⁿ` is a geometric mean of the addresses of `k/2ⁿ` and `l/2ⁿ`; in particular the midpoint `(2k+1)/2ⁿ⁺¹` of consecutive points goes to the radial mediator of their addresses. |
| `scaleAddress` on all reals, an isomorphism `(ℝ, +) ≅ (ℝ>0, ×)` | `Real.expR`, `Real.logR`, `Real.scale_iso`, `Real.scale_iso_phi_sq` (40–42) | Exact | N | Proved 2026-12-21 in modules 40–42: maps both ways up to equality, for any base `b > 1`, with `φ²` the normalization (the author's reading, 2026-12-20). |

## 38 — The radial mediator forces the complex register

Title approved by the author 2026-12-20. `ψ = 1 − φ`, so `φ + ψ = 1` and `φψ = −1`. `Cpx` is pairs
of reals compared componentwise. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The reals do not host the radial mediator of the golden binary | `Real.no_sqrt_neg_one`, `Real.psi`, `Real.phi_mul_psi`, `Real.no_mid_phi_psi`, `Real.phi_add_psi`, `Real.mid_phi_psi_half` | Exact | N | No real squares to `−1`; since `φψ = −1`, `φ` and `ψ` have no geometric mean among the reals. |
| The complex register | `Cpx`, `Cpx.Eqv`, `Cpx.eqv_def`, `Cpx.eqv_refl`, `Cpx.eqv_symm`, `Cpx.eqv_trans`, `Cpx.ofReal`, `Cpx.zero`, `Cpx.one`, `Cpx.add`, `Cpx.neg`, `Cpx.mul`, `Cpx.i` | Exact (definitions) | N | `(a, b)(c, d) = (ac − bd, ad + bc)`; `i = (0, 1)`. |
| It is a commutative ring containing the reals | `Cpx.add_congr`, `Cpx.neg_congr`, `Cpx.mul_congr`, `Cpx.add_assoc`, `Cpx.add_comm`, `Cpx.add_zero`, `Cpx.add_neg`, `Cpx.mul_comm`, `Cpx.mul_one`, `Cpx.mul_assoc`, `Cpx.mul_add`, `Cpx.cring`, `Cpx.ofReal_eqv_iff`, `Cpx.ofReal_mul` | Exact | N | Up to componentwise equality; the reals embed faithfully and multiplicatively. |
| It hosts the radial mediator, off the line | `Cpx.i_mul_i`, `Cpx.i_not_real` | Exact | N | `i · i = −1`, and `i` is not a real. |
| It hosts exactly two radial mediators | `Cpx.mul_self_eqv_neg_one_iff`, `Cpx.mid_phi_psi_iff`, `Cpx.apart_zero_of_mul_self_eqv`, `Cpx.eqv_zero_of_mul_eqv_zero`, `Cpx.neg_i_mul_neg_i` | Exact | N | The square roots of `−1`, and the geometric means of `φ` and `ψ`, are exactly `i` and `−i`. The case split uses apartness (`b² = 1 + a² > 0`, so `b` is invertible, hence positive or negative), not decided equality. |
| The radial mediator *forces* the complex register | the rows above; `Cpx.initial_host`, `Cpx.exists_hom_iff_commutes`, `Cpx.lift_injective` (39) | Exact (reading chosen and wording approved by the author 2026-12-20) | N | Read as initiality with injectivity, for all rings, commutative or not (module 39): every ring extending the reals that hosts the radial mediator of `φ, ψ`, with the mediator commuting with the reals, receives the complex register by exactly one ring map that extends the reals and sends `i` to the chosen mediator, faithfully when the ring is nontrivial. The commuting condition is necessary, not a restriction of the proof: the complex register is commutative, so any such map forces it (`Cpx.commutes_of_hom`); it holds in every commutative ring and whenever the reals are central (e.g. the quaternions). Before module 39 this row was Partial. |

## 39 — The complex register is the initial host of the radial mediator

Title approved by the author 2026-12-20, with the reading of "forces" chosen the same day:
**initiality with injectivity**, extended at the author's request (2026-12-20) to
**noncommutative hosts**. A *ring* is `Ring.NCRing`: an associative ring with `1` up to a
relation, not necessarily commutative (every `Ring.CRing` is one, `Ring.CRing.toNCRing`). An
*extension of the reals* is such a ring `K` with a ring map `f : Ring.Hom Real.ring K`; a *host*
of the radial mediator is an extension with a geometric mean `m` of `f φ` and `f ψ`. The statement
has the same shape as N15's characterization of `Nat` (`foldCarry_hom`, `foldCarry_unique`): a
map exists, and every map with the same properties agrees with it pointwise. No axioms (Lean's
generated, unused injectivity lemmas of structures aside).

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Rings, not necessarily commutative, and ring maps | `Ring.NCRing`, `Ring.CRing.toNCRing`, `Ring.NCRing.mul_zero`, `Ring.NCRing.zero_mul`, `Ring.NCRing.neg_mul_left`, `Ring.NCRing.neg_mul_right`, `Ring.NCRing.neg_mul_neg`, `Ring.NCRing.mul_mul_swap`, `Ring.NCRing.mul_mul_mul_sq`, `Ring.Hom`, `Ring.Hom.map_zero`, `Ring.Hom.map_neg`, `Real.ring`, `Cpx.ring` | Exact (definitions) | N | Ring maps respect the relations, sums, products and `1`; `0` and negation follow. The normalizer is for commutative rings only, so the noncommutative steps are written out. |
| In every extension of the reals, the radial mediator of `φ, ψ` is a square root of `−1` | `Cpx.mid_phi_psi_iff_mul_self` | Exact | N | Since `φ ψ = −1` (`Real.phi_mul_psi`, 38). |
| The complex register is a host | `Cpx.ofRealHom`, `Cpx.ofRealHom_toFun`, `Cpx.ofReal_neg_one`, `Cpx.i_mul_i_neg_one`, `Cpx.mid_phi_psi_iff` (38) | Exact | N | The reals on the line are a ring map into `Cpx`, and `±i` are the means. |
| A host receives the complex register exactly when its mediator commutes with the reals | `Cpx.exists_hom_iff_commutes`, `Cpx.commutes_of_hom` | Exact | N | Necessity: `Cpx` is commutative, so a ring map out of it extending `f` with `i ↦ m` gives `f x · m ≈ m · f x`. Automatic in commutative hosts and when the reals are central. |
| …by the lift | `Cpx.lift`, `Cpx.lift_def`, `Cpx.lift_congr`, `Cpx.lift_add`, `Cpx.lift_mul`, `Cpx.liftHom`, `Cpx.liftHom_toFun`, `Cpx.lift_ofReal`, `Cpx.lift_i` | Exact | N | `a + b i ↦ f a + f b · m` is a ring map extending `f` and sending `i` to `m`, when `m · m = −1` and `m` commutes with the reals. |
| …in exactly one way | `Cpx.eqv_add_mul_i`, `Cpx.eqv_lift_of_extends` | Exact | N | Every point is `a + b i`, so every ring map extending `f` and sending `i` to `m` agrees with the lift at every point, up to the relation of `K`. |
| …faithfully, when the host is nontrivial | `Cpx.lift_injective`, `Cpx.eqv_zero_of_lift_eqv_zero`, `Real.pos_mul_self_of_apart_zero` | Exact | N | If `¬ 1 ≈ 0` in `K`, the lift reflects the relation. If `f a + f b · m ≈ 0` then `f (a² + b²) ≈ 0`; were `a` or `b` apart from `0`, `a² + b²` would be positive, hence invertible, giving `1 ≈ 0`. Tightness (34) then gives `a ≈ 0` and `b ≈ 0`; no equality of reals is decided. |
| The complex register is the initial host | `Cpx.initial_host`, `Cpx.initial_host_of_comm` | Exact | N | Existence, uniqueness and faithfulness together, for every host whose mediator commutes with the reals; for commutative hosts with no condition. |
| Every ring map from the complex register picks a mediator | `Cpx.Hom.map_i_mul_self`, `Cpx.Hom.restrict`, `Cpx.Hom.mid_map_i` | Exact | N | A ring map `h` sends `i` to a geometric mean of `h φ` and `h ψ`; with uniqueness, ring maps out of `Cpx` over `f` correspond to the mediators of `f φ, f ψ` that commute with the reals. |
| Exactly two ring maps when the host has exactly two mediators | `Cpx.hom_cases`, `Cpx.lift_neg_ne`, `Cpx.not_eqv_neg_of_mul_self`, `Cpx.commutes_neg`, `Ring.Hom.not_two_eqv_zero`, `Real.two_mul_half` | Exact | N | If the means are exactly `j` and `−j`, every ring map extending `f` agrees with the lift at `j` or at `−j`; in a nontrivial host they differ at `i` (`j ≈ −j` would give `1 + 1 ≈ 0`, while `1 + 1` has the inverse `f ½`). Echoes the two scalar mediations of 27. |
| In the complex register itself: the identity and conjugation | `Cpx.conj`, `Cpx.conj_def`, `Cpx.lift_ofRealHom_i`, `Cpx.lift_ofRealHom_neg_i`, `Cpx.conjHom`, `Cpx.conjHom_eqv`, `Cpx.hom_over_reals_cases` | Exact | N | The ring maps `Cpx → Cpx` fixing the reals are exactly the identity and conjugation, up to agreement at every point, and the two differ at `i`. |
| A noncommutative host: the quaternions | `Quad`, `Quad.hadd`, `Quad.hneg`, `Quad.hmul`, `Quat`, `Quat.Eqv`, `Quat.eqv_def`, `Quat.ofReal`, `Quat.i`, `Quat.j`, `Quat.k`, `Quat.add`, `Quat.neg`, `Quat.mul`, `Quat.ring`, `Quat.ofRealHom`, `Quat.ofReal_mul_comm`, `Quat.i_mul_i`, `Quat.j_mul_j`, `Quat.k_mul_k`, `Quat.i_mul_j`, `Quat.j_mul_i`, `Quat.not_mul_comm_i_j`, `Quat.one_not_eqv_zero`, `Real.one_not_eqv_neg_one` | Exact | N | Hamilton's product on real quadruples is a ring up to componentwise equality (laws by the normalizer, componentwise: `Quat.evalQ`, `Quat.eqv_of_check`); the reals are central; `i j = k` and `j i = −k`, so the ring is not commutative. |
| In a noncommutative host the mediator is not two-fold | `Quat.host_of_mul_self`, `Quat.three_embeddings`, `Quat.i_not_eqv_j`, `Quat.i_not_eqv_k`, `Quat.j_not_eqv_k` | Exact | N | Every square root of `−1` in the quaternions is a geometric mean of `φ, ψ` and the image of `i` under an injective ring map from `Cpx` over the reals; `i`, `j`, `k` are three pairwise different ones. So "exactly two" (27, 38) is a fact of commutative hosts. |
| Scope | — | — | — | Hosts are associative rings with `1`. Nonassociative hosts (e.g. the octonions, outline module 13) are outside the statement. `Cpx` is not shown to be a field here (open problem 3's second half). |

## Infrastructure: the order of the reals (`NumberTheory/RealOrder.lean`, 2026-12-21)

Groundwork for scale addressing on all reals and the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)` (author's
decision, 2026-12-21: included in Paper IV). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Nonnegativity is not being negative | `Real.nonNeg_iff_not_pos_neg` | Exact | N | `x ≥ 0 ↔ ¬ (−x > 0)`; the converse direction decides a comparison of rationals at each index. |
| Nonnegativity respects equality and is closed under sums and products | `Real.nonNeg_congr`, `Real.nonNeg_zero`, `Real.nonNeg_one`, `Real.nonNeg_of_pos`, `Real.nonNeg_add`, `Real.nonNeg_mul`, `Real.eqv_zero_of_nonNeg_of_nonNeg_neg`, `Real.nonNeg_of_le` | Exact | N | Products through square roots: `x y = (√x √y)²`. |
| The order of the reals | `Real.Le`, `Real.le_def`, `Real.le_iff_not_lt`, `Real.not_lt_of_le`, `Real.le_of_not_lt`, `Real.le_congr'`, `Real.le_refl'`, `Real.le_of_eqv`, `Real.le_trans'`, `Real.le_antisymm'`, `Real.le_of_lt'`, `Real.lt_of_lt_of_le'`, `Real.lt_of_le_of_lt'`, `Real.le_zero_iff_nonNeg`, `Real.pos_of_pos_of_le` | Exact | N | `x ≤ y` iff `y − x ≥ 0` iff `¬ y < x`; transitive by approximate splitting, antisymmetric up to equality by tightness. |
| The order respects addition and multiplication by nonnegatives | `Real.add_le_add_right'`, `Real.add_le_add'`, `Real.mul_le_mul_of_nonNeg_left`, `Real.mul_le_mul'` | Exact | N | — |
| It extends the order of the rationals | `Real.le_ofRat_iff`, `Real.lt_ofRat_iff` | Exact | N | — |
| Squares and square roots | `Real.mul_self_lt_mul_self`, `Real.mul_self_le_mul_self`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.one_le_sqrt`, `Real.sqrt_one` | Exact | N | Squaring is strictly monotone on nonnegative reals; `√` is monotone and multiplicative; `1 ≤ x ⇒ 1 ≤ √x`. |

## 40 — Radial halving of every base is the dyadic exponential (title approved by the author 2026-12-21)

Stage 1 of the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`: module 37's scale addressing generalized to any base
`b ≥ 1` and integer numerators. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Positivity of a factor; computed inverses of reals at least 1 | `Real.pos_of_mul_pos_of_pos`, `Real.half_le_abs_seq_of_one_le`, `Real.invOfOneLe`, `Real.mul_invOfOneLe`, `Real.pos_of_one_le`, `Real.invOfOneLe_pos` | Exact | N | `ab > 0`, `b > 0` ⇒ `a > 0` (via invertibility and apartness); a real `≥ 1` has terms `≥ ½` from index 2, so its inverse is computed. |
| The tower of a base | `Real.tower`, `Real.tower_zero`, `Real.tower_succ`, `Real.tower_nonneg`, `Real.tower_succ_mul_self`, `Real.one_le_tower`, `Real.one_lt_tower` | Exact | N | `t₀ = b`, `tₙ₊₁ = √tₙ`; each level squares to the last; `≥ 1` for `b ≥ 1`, `> 1` for `b > 1`. |
| The tower of `1/b` is inverse to the tower of `b` | `Real.tower_mul_tower_inv` | Exact | N | Level by level, since `√c √b = √(cb) = √1`. |
| For `b = φ²` the tower is the radial tower | `Real.tower_phi_sq` | Exact | N | Equality of terms (same recursion). |
| Powers | `Real.pow_one_eqv`, `Real.pow_mul_distrib`, `Real.pow_pos`, `Real.pow_mul_pow_absorb`, `Real.one_le_pow`, `Real.one_lt_pow_succ` | Exact | N | Auxiliary. |
| The dyadic exponential | `Real.dexp`, `Real.dexp_def`, `Real.dexp_ofNat`, `Real.dexp_zero`, `Real.dexp_one` | Exact (definition) | N | Integer `k = k₊ − k₋` at level `n` ↦ `tₙ^{k₊} (1/tₙ)^{k₋}`; `0 ↦ 1`, `1 ↦ b`. |
| It is well defined and compatible with refining the tower | `Real.dexp_congr`, `Real.dexp_refine` | Exact | N | Equal integers give equal values; `2k/2ⁿ⁺¹` and `k/2ⁿ` give the same value. |
| Sums to products; positive; strictly increasing | `Real.dexp_add`, `Real.dexp_pos`, `Real.dexp_lt_dexp` | Exact | N | Strictly increasing in the numerator for `b > 1`. |
| Means to means | `Real.mid_dexp` | Exact | N | If `m + m = k + l`, the value at `m/2ⁿ` is a geometric mean of those at `k/2ⁿ`, `l/2ⁿ`. |
| The normalization `φ²` gives module 37 | `Real.one_le_phi_sq`, `Real.dexp_phi_sq` | Exact | N | At natural numerators, `dexp (φ²) k n ≈ scaleDyad k n`. |

## 41 — The limits of scale addressing are scale addressing (title approved by the author 2026-12-21)

Stage 2 of the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`: the dyadic exponential of module 40 extended to all
reals, for any base `b ≥ 1`. No axioms; no choice.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Closeness of reals and its calculus | `Real.Close`, `Real.close_def`, `Real.close_symm`, `Real.close_congr`, `Real.close_mono`, `Real.close_trans`, `Real.close_of_eqv'`, `Real.close_add`, `Real.close_of_distLe`, `Real.distLe_of_close`, `Real.exists_dyadic_lt_of_pos`, `Real.eqv_of_close_dyadic`, `Real.eqv_of_close_mul`, `Real.le_of_le_add_slack`, `Real.close_of_close_slack`, `Real.close_mul_of_nonNeg` | Exact | N | Two-sided bounds by rationals; bridges to module 35's distance; reals close at every dyadic precision are equal; vanishing slack; products of nonnegative bounded reals. |
| Bernoulli's bound on the tower | `Real.tower_sub_one_le` | Exact | N | `tₙ − 1 ≤ (b − 1)/2ⁿ`. |
| Powers | `Real.natR`, `Real.pow_sub_one_le`, `Real.pow_nonneg`, `Real.pow_le_pow_of_le`, `Real.natR_pow`, `Real.pow_le_pow_add` | Exact | N | `xʲ − 1 ≤ j(x − 1)xʲ` for `x ≥ 1`. |
| Lipschitz and monotonicity at and across levels | `Real.dexp_le_dexp_add`, `Real.sub_le_of_mul_pow`, `Real.dexp_add_sub_le`, `Real.refineW`, `Real.dexp_refineW`, `Real.dyad_refineW`, `Real.exists_nat_of_zle`, `Real.dyad_sub_eqv`, `Real.dexp_le_of_dyad_le`, `Real.dexp_sub_le_of_zle`, `Real.close_dexp`, `Real.close_dexp_dexp`, `Real.dexp_le_dexp_of_dyad_le`, `Real.dexp_le_pow`, `Real.lip_bound` | Exact | N | Raising a tower point by `j/2ᴺ` raises the value by at most `(j/2ᴺ)(b − 1)` times the new value; points at different levels are compared after refining both to the sum of the levels. |
| Approximants and the extension | `Real.apxW`, `Real.apx`, `Real.apx_def`, `Real.apxVal`, `Real.dist_apx_apx`, `Real.apx_le_bound`, `Real.expBound`, `Real.lipC`, `Real.lipC_bound`, `Real.close_apxVal`, `Real.expSeq`, `Real.expSeq_close`, `Real.expSeq_reg`, `Real.expR`, `Real.expR_def`, `Real.tendsto_expR`, `Real.close_apxVal_expR` | Exact (definition) | N | `E(x)` is the limit of the values of `x`'s approximants at the tower's levels, shifted by a computed natural to be regular. |
| It respects equality and agrees with the tower | `Real.expR_congr`, `Real.expR_dyad`, `Real.expR_dyadic`, `Real.expR_zero`, `Real.expR_one`, `Real.close_expR_dexp` | Exact | N | `E(k/2ᴺ) = dexp b k N`; `E(0) = 1`, `E(1) = b`, `E(1/2ᵏ) = tₖ`. |
| It turns sums into products, and means into means, on all reals | `Real.expR_add`, `Real.mid_expR`, `Real.dyad_zadd` | Exact | N | `E(x + y) = E(x) E(y)`; an arithmetic mean goes to a geometric mean. |
| It is positive and bounded | `Real.expR_ge`, `Real.expR_pos`, `Real.expR_le_pow`, `Real.neg_bound_le_apx` | Exact | N | `(1/b)ᴹ ≤ E(x) ≤ bᴹ` with `M = bound x + 1`. |
| For `b > 1` it is strictly increasing and injective | `Real.one_le_expR`, `Real.one_lt_expR`, `Real.expR_lt`, `Real.eqv_of_expR_eqv` | Exact | N | `x < y ⇒ E(x) < E(y)`; `E(x) = E(y) ⇒ x = y` by tightness. |
| The normalization `φ²` | `Real.expR_phi_sq_dyad` | Exact | N | At the tower's points, scale addressing for the base `φ²` is module 37's `Real.scaleDyad`. |

## 42 — The continua of the two registers are one (title approved by the author 2026-12-21)

Stage 3: the logarithm and the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`, maps both ways up to equality, for
every base `b > 1`, with `φ²` the normalization (the author's reading, 2026-12-20; `ℝ>0` the plain
subtype `{y // Pos y}` with bounds found by search, chosen 2026-12-21). No axioms; no choice.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Unbounded search for a computed decision | `natSearchFrom`, `natSearch_acc`, `natSearch`, `SFrac.decLt`, `SFrac.room_spec` | Exact | N | Recursion on accessibility; termination from an existence statement. Prior art: Coq's `ConstructiveEpsilon` (same relation, same method). Not Markov's principle: the existence is proved, not doubly negated. |
| Positivity and approximate splitting as data | `Real.posIdx`, `Real.posBound`, `Real.split` | Exact | N | `Real.split` returns `PSum` (a computed choice), where module 34's `Real.lt_or_lt_of_lt` gives `∨`. |
| Cuts and the order | `Real.seq_sub_le`, `Real.le_seq_add`, `Real.below_iff_lt`, `Real.above_iff_lt`, `Real.dyadic_succ_add_le`, `Real.lt_ofRat_up`, `Real.ofRat_down_lt`, `Real.exists_ofRat_between`, `Real.eqv_of_lt_iff` | Exact | N | `q` below `x` iff `q < x`; equal cuts give equal reals. |
| More on scale addressing | `Real.expR_add_dyadic`, `Real.lipX`, `Real.expR_mul_le_lipX`, `Real.expR_add_dyadic_sub_le`, `Real.expR_sub_sub_dyadic_le`, `Real.lt_of_expR_lt`, `Real.expR_le`, `Real.dyadic_succ_le_of_bound`, `Real.one_add_le_pow`, `Real.expR_ofNat`, `Real.expR_neg_mul`, `Real.baseIdx`, `Real.one_add_le_base`, `Real.natR_mul_two_pow_dyadic` | Exact | N | Lipschitz steps up and down; reflection `E(x) < E(y) ⇒ x < y`; Bernoulli's growth. |
| The logarithm as a decided cut | `Real.logHi`, `Real.lt_expR_logHi`, `Real.posIdxOf`, `Real.logLo`, `Real.expR_logLo_lt`, `Real.lower_up`, `Real.upper_down`, `Real.logCut`, `Real.logDCut`, `Real.logR`, `Real.logR_def`, `Real.lt_logR_iff`, `Real.logR_lt_iff` | Exact (definition) | N | Lower `q` iff `E(q) < y`, upper iff `y < E(q)`; locatedness decided by `Real.split`; the logarithm is `DecidedCut.toReal` (module 34). Thesis 1's construction builds the inverse of thesis 2's map. |
| The round trips | `Real.eqv_expR_of_cut`, `Real.expR_logR`, `Real.logR_expR` | Exact | N | `E(log y) = y` and `log(E x) = x`, up to equality. |
| The logarithm respects equality, products to sums, means to means | `Real.logR_congr`, `Real.logR_mul`, `Real.mid_logR` | Exact | N | A geometric mean goes to an arithmetic mean. |
| **The isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`** | `PosReal`, `PosReal.Eqv`, `PosReal.eqv_def`, `PosReal.mul`, `Real.expPos`, `Real.logPos`, `Real.expPos_val`, `Real.expPos_congr`, `Real.logPos_congr`, `Real.logPos_expPos`, `Real.expPos_logPos`, `Real.expPos_add`, `Real.logPos_mul`, `Real.scale_iso` | Exact | N | For every base `b > 1`: maps both ways respecting equality, inverse up to equality, sums to products and products to sums. Prior work: Bishop–Bridges 1985, ch. 2 §7, prove `exp` (power series) and `ln` (integral) mutually inverse, so the isomorphism is in substance known; ours differs in construction (tower of square roots; the logarithm as a decided cut) and in being axiom-free. |
| The normalization `φ²` | `Real.pos_phi`, `Real.one_lt_phi_sq`, `Real.scale_iso_phi_sq` | Exact | N | `φ² > 1`; the isomorphism for the base `φ²` agrees with module 37's scale addressing at the tower's points. |
| `scaleAddress` on all reals, an isomorphism `(ℝ, +) ≅ (ℝ>0, ×)` (row 37) | `Real.scale_iso_phi_sq`, `Real.expR_phi_sq_dyad`, `Real.mid_expR`, `Real.mid_logR` | Exact | N | Formerly Missing in row 37; now proved (modules 40–42). |

---

# Part IV: Geometry (library `Geometry`)

Decided by the author 2026-12-21: geometry is the priority; a separate library `Geometry`, whose
modules that need no `Nat` (point, line, from the void) will take the free numbers 09–14 and whose
modules that need the reals continue from 43; the Cayley–Dickson tower first; for "three spatial
axes and one parametric axis" the two readings are below, reconciled in module 46.
Namespace `Geometry` (open it, with `NumberTheory`, for the names below). No axioms in any
hand-written declaration (the generated `mk.injEq` lemmas of the new structures use `propext`,
as everywhere else in the project).

## 43 — Self-doubling is the binary applied to itself (title approved by the author 2026-12-21)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Rings with conjugation, neither associative nor commutative | `Ops`, `StarRing`, `StarRing.Comm`, `StarRing.Assoc`, `StarRing.ConjTriv`, `StarRing.comm_def`, `StarRing.assoc_def`, `StarRing.conjTriv_def` | Exact (definition) | L | Up to a relation; `conj` is an involution that respects sums and `1` and reverses products. |
| Self-doubling: the double is again such a ring | `Ops.double`, `Ops.double_mul`, `Ops.double_conj`, `StarRing.double`, `StarRing.double_eqv`, `StarRing.double_toOps`, `CD`, `Ops.iter`, `StarRing.iter`, `StarRing.iter_zero`, `StarRing.iter_succ` | Exact | A+N | `(a, b)(c, d) = (ac − d̄b, da + bc̄)`, `(a, b)* = (a*, −b)` (Cayley–Dickson). The laws are proved once, for every ring with conjugation. |
| The double is the old ring plus one new unit `ℓ`, which acts on the old ring by its conjugation | `StarRing.inl`, `StarRing.ell`, `StarRing.double_split`, `StarRing.ell_mul_ell`, `StarRing.conj_ell`, `StarRing.ell_mul_inl`, `StarRing.inl_mul`, `StarRing.inl_add`, `StarRing.inl_neg`, `StarRing.inl_conj`, `StarRing.inl_one`, `StarRing.inl_zero`, `StarRing.eqv_of_inl_eqv`, `StarRing.inl_congr`, `StarRing.inl_mul_ell`, `StarRing.ell_comm_iff`, `StarRing.ell_anti_iff` | Exact | L | Every element is `a + bℓ`; `ℓ² = −1`, `ℓ* = −ℓ`, `ℓa = a*ℓ` (so `ℓ` anticommutes with every `a` with `a* = −a`). |
| Each doubling adjoins one unit `ℓ` not in the old ring, which together with the old ring gives everything | `StarRing.IsInl`, `StarRing.isInl_def`, `StarRing.isInl_inl`, `StarRing.isInl_add`, `StarRing.isInl_neg`, `StarRing.isInl_conj`, `StarRing.isInl_mul`, `StarRing.not_isInl_ell`, `StarRing.double_split`, `Real.il`, `Real.not_one_unit` | Exact | A+N | The old ring is closed under every operation and does not contain `ℓ` (when `1 ≠ 0`); together with `ℓ` it gives everything. `ℓ` is not the only root of `−1` outside the old ring (at level 2, `iℓ` is another). |
| A doubling is commutative iff the ring is commutative with trivial conjugation | `StarRing.double_comm_iff`, `StarRing.ell_mul_inl'` | Exact | L | For every ring with conjugation. |
| A doubling is associative iff the ring is associative and commutative | `StarRing.double_assoc_iff`, `StarRing.toCRing`, `StarRing.conj_u`, `StarRing.conj_v`, `StarRing.inl_mul_snd` | Exact | N | For every ring with conjugation; the converse direction by the normalizer. |
| The doubling tower of the reals | `Real.star`, `Real.cd`, `Real.cd_zero`, `Real.cd_succ`, `Real.star_comm`, `Real.star_assoc`, `Real.star_conjTriv`, `Real.cd_one_not_eqv_neg_one`, `Real.cd_one_not_eqv_zero` | Exact (definition) | A+N | Levels 0–4 are `ℝ, ℂ, ℍ, 𝕆, 𝕊` (levels 1 and 2 identified with modules 38–39 in module 44). |
| The first doubling loses the order: `−1` becomes a square | `Real.cd_zero_no_sqrt_neg_one`, `Real.cd_ell_mul_ell` | Exact | A+N | Read as: no real squares to `−1`; at every level above 0 the new unit does. (An order with nonnegative squares is then impossible; "ordered ring" is not defined here.) |
| The second doubling loses commutativity, permanently | `Real.cd_one_comm`, `Real.cd_one_assoc`, `Real.cd_not_conjTriv`, `Real.cd_not_comm` | Exact | A+N | Level 1 is commutative and associative, but its conjugation is not trivial; so no level from 2 on is commutative. |
| The third doubling loses associativity, permanently | `Real.cd_two_assoc`, `Real.cd_not_assoc` | Exact | A+N | Level 2 is associative; no level from 3 on is. |
| **The unending tower is a lattice of doublings** (the author's "the infinite tower becomes a lattice", 2026-12-23) | `StarRing.Part`, `StarRing.part_succ`, `StarRing.IsSub`, `StarRing.part_isSub`, `StarRing.part_le_iff`, `StarRing.part_and_iff`, `StarRing.part_le_or`, `StarRing.part_or_least`, `StarRing.part_mono`, `StarRing.part_all`, `StarRing.part_none`, `StarRing.part_compl`, `StarRing.part_count`, `StarRing.code`, `StarRing.code_lt`, `StarRing.code_onto`, `StarRing.code_congr`, `StarRing.code_inj`, `StarRing.nat_add_right_cancel`, `StarRing.iter_one_ne`, `StarRing.gen`, `StarRing.gen_mem_iff`, `Real.cd_lattice` | Exact (each level; all levels together: 74) | A+N | A choice of doublings gives a part of each level. Parts meet in the shared choices, generate the joined ones and have complements; when 1 ≠ 0 (true over ℝ) they are ordered as the choices and there are exactly 2ⁿ at level n. Audited 2026-12-23. |
| Each part is a copy of the level that counts its choices, and skipping the next doubling changes nothing | `StarRing.chosen`, `StarRing.Copy`, `StarRing.part_copy`, `StarRing.part_stable`, `StarRing.up`, `StarRing.part_up` | Exact | A+N | An injective map preserving all operations, with exactly the part as its values (existence). All levels together: 74. |

## 44 — Self-doubling is capped at the octonions (title approved by the author 2026-12-21)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Reflection through the tower | `OpsHom`, `OpsHom.double`, `OpsHom.iter`, `exprOps`, `evalHom`, `Real.cd_toOps`, `evalCD`, `evalCD_zero`, `evalCD_one`, `evalCD_add`, `evalCD_mul`, `evalCD_neg`, `checkCD`, `bool_and_left`, `bool_and_right`, `eqv_of_checkCD`, `ofFn`, `unitE`, `varsE`, `nsqE`, `eval_nsqE`, `eval_mul` | Exact (tool) | A+N | Evaluation of expressions commutes with the doubled operations at every level; a componentwise normalizer check proves identities at every level. |
| Level 1 is the complex register (38), level 2 the quaternions (39) | `Real.toCpx`, `Real.ofCpx`, `Real.toCpx_ofCpx`, `Real.ofCpx_toCpx`, `Real.toCpx_eqv_iff`, `Real.toCpx_one`, `Real.toCpx_add`, `Real.toCpx_mul`, `Real.toQuat`, `Real.ofQuat`, `Real.toQuat_ofQuat`, `Real.ofQuat_toQuat`, `Real.toQuat_eqv_iff`, `Real.toQuat_one`, `Real.toQuat_add`, `Real.toQuatE`, `Real.toQuat_mul` | Exact | A+N | Bijections preserving and reflecting equality, `1`, sums and products: `((a, b), (c, d)) ↦ a + bi + cj + dk` turns the doubled product into Hamilton's. |
| The sum of squares | `Real.nsq`, `Real.nsq_congr`, `Real.nsq_zero`, `Real.unit` | Exact (definition) | A+N | `nsq` is the sum of the squares of the components; `unit n i` the `i`-th unit at level `n`. |
| Level 3 (octonions) keeps division: no zero divisors | `Real.octEnv`, `Real.oct_nsq_mul`, `Real.oct_pos_nsq_mul`, `Real.oct_division`, `Real.smul`, `Real.smulE`, `Real.oct_conj_mul_mul`, `Real.oct_mul_conj_mul`, `Real.oct_mul_conj`, `Real.oct_mul_conj'`, `Real.smul_congr`, `Real.smul_smul`, `Real.one_smul`, `Real.unsmul`, `Real.no_zero_div` | Exact | A+N | The eight-square identity `|xy|² = |x|²|y|²`, hence (constructively) `|x|² > 0`, `|y|² > 0` give `|xy|² > 0`; and in the usual form, `xy = 0` with `x ≠ 0` gives `y = 0` (46). Division: for `|a|² > 0`, each of `ay = b`, `ya = b` has exactly one solution. |
| …but is not associative, by an explicit triple | `Real.oct_assoc_counterexample` | Exact | A+N | `(e₁e₂)e₄ = e₇`, `e₁(e₂e₄) = −e₇`. |
| Level 4 (sedenions) loses division | `Real.sed_zero_divisor`, `Real.sed_not_nsq_mul`, `Real.sed_not_cancel`, `Real.zero_div_up` | Exact | A+N | `(e₁ + e₁₀)(e₄ − e₁₅) = 0` with both factors of positive sum of squares; so the sum of squares is not multiplicative. Every level from 4 on has zero divisors (`Real.zero_div_up`, 46). |
| **Alternativity is kept at level 3 and lost at level 4** | `Real.oct_left_alt`, `Real.oct_right_alt`, `Real.sed_alt_witness`, `Real.sed_not_alt`, `Real.sed_not_right_alt` | Exact | A+N | `(xx)y = x(xy)` and `(yx)x = y(xx)` for octonions; fails for the sedenions `e₁ + e₁₀`, `e₄ − e₁₅`. Levels above 4 are not treated. |

## Outline claim: "Self-relation has three spatial axes and one parametric axis" (wording open)

The author's wording: each doubling gains one new independent direction; after three doublings the
next would lose a structural property (associativity breaks at the third); this pins three spatial
axes, which are the three doublings, not three copies of a line.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Each doubling gains one new independent direction | `StarRing.double_split`, `StarRing.not_isInl_ell`, `StarRing.isInl_mul` | Partial | L | True of *generators*: each doubling adjoins one unit `ℓ`. False of dimensions: they double (1, 2, 4, 8, 16), so level `n` has `2ⁿ − 1` imaginary units, not `n`. |
| Reading (A): `ℍ = ℝ ⊕ ℝ³`, one real (parametric) and three imaginary (spatial) axes; the cap is the last associative doubling | `Real.cd_two_assoc`, `Real.cd_not_assoc`, `Real.toQuat_mul`, `Quat.i_not_eqv_j`, `Quat.i_not_eqv_k`, `Quat.j_not_eqv_k`, `Quat.host_of_mul_self` | Partial | A+N | Proved: level 2 (two doublings) is Hamilton's quaternions, associative, with imaginary units `i, j, k`; level 3 is not associative. Under this reading the three axes come from *two* doublings (`2² − 1 = 3`), not three. The square roots of `−1` in `ℍ` are exactly the unit imaginary quaternions (45), and space is the imaginary quaternions (55). |
| Reading (B): three doublings adjoin three generators `i, j, ℓ`; associativity breaks at the third; the cap is the last division doubling | `Real.cd_not_assoc`, `Real.oct_nsq_mul`, `Real.oct_pos_nsq_mul`, `Real.sed_zero_divisor`, `StarRing.double_split`, `Real.oct_division`, `Real.zero_div_up` | Partial | A+N | Proved: one new unit per doubling; level 3 is not associative but has no zero divisors; level 4, and every level above, has zero divisors; the octonions have division. Under this reading the three "axes" are generators of an 8-dimensional algebra. |
| (A) and (B) reconciled (module 46) | `Real.three_axes_reconciled`, `Quat.third_axis_forced`, `Real.assoc_ij_iff` | Exact | A+N | The author's reading is closer to (B), with (A) and (B) to be reconciled from first principles (2026-12-21). At level 3, `i, j, ℓ` are three mediators, spatial, pairwise anticommuting; in `ℍ` the third axis is forced (whatever anticommutes with `i` and `j` is a real multiple of `k = ij`), while the third doubling adjoins `ℓ` independently; every two of `i, j, ℓ` lie in an associative copy of `ℍ` (A's `1 + 3`), the three together are not associative (B), and `(ij)m = i(jm)` exactly for `m` in the old ring. |
| One parametric axis (module 46) | `Real.cd_conj_fixed_iff`, `Real.cd_conj_neg_iff`, `Real.cd_split` | Exact | A+N | At every level the reversal (conjugation) fixes exactly the real line and negates exactly the elements of real part `0`; every element is a real plus such an element. |
| **Exactly three doublings keep the sum of squares multiplicative** (the floor and the cap) | `Real.NsqMul`, `Real.nsqMul_def`, `Real.nsq_inl`, `Real.nsqMul_of_succ`, `Real.nsqMul_down`, `Real.nsqMul_iff`, `Real.exactly_three` | Exact | A+N | Reading approved by the author 2026-12-22 (the floor is the ambient negation). What is counted is doublings, not imaginary units (level 3 has seven): at the floor (the reals) `−1` has no square root; each doubling above it adjoins a new unit outside the old level whose square is `−1`; the sum of squares is multiplicative at level `n` iff `n ≤ 3` (level 3 by the eight-square identity, downward since each level sits in the next with the same sum of squares; level 4 fails by the sedenion zero divisor, hence every level `≥ 4`). |

## 45 — The mediator is a Hopf fibration (title from the author's outline, 2026-12-21)

The quaternions of module 39 (level 2 of the tower, module 44). `q̄` is `conj`, `|q|²` is `nsq`.
No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Conjugation, norm, the 3-sphere, the sphere of unit imaginaries, the Hopf map | `Quat.conj`, `Quat.nsq`, `Quat.imSq`, `Quat.NormOne`, `Quat.normOne_def`, `Quat.UnitImag`, `Quat.unitImag_def`, `Quat.hopf`, `Quat.hopf_def`, `Quat.smul`, `Quat.ofCpx`, `Quat.OnCircle`, `Quat.onCircle_def` | Exact (definition) | N | `hopf q = q i q̄`. Spheres are stated as equations up to equality of reals (`nsq q = 1`). |
| The radial mediators of the quaternions form a sphere | `Quat.mul_self_components`, `Quat.mul_self_eqv_neg_one_iff`, `Quat.mid_phi_psi_iff_unitImag` | Exact | N | `m² = −1` iff real part `0` and `b² + c² + d² = 1`; equivalently `m` is a geometric mean of `φ, ψ` (module 39). Constructive: if the real part were apart from `0` it would be invertible, the imaginary part `0`, and `a² = −1`. |
| The Hopf map sends the 3-sphere to the sphere of mediators | `Quat.hopf_re`, `Quat.imSq_hopf`, `Quat.hopf_unitImag`, `Quat.hopf_mul_self` | Exact | N | Real part `0`, `|hopf q|² = |q|⁴`; so `hopf q` squares to `−1`. |
| …onto | `Quat.hopf_onto`, `Quat.hopf_qPlus`, `Quat.hopf_qMinus`, `Quat.qPlus`, `Quat.qMinus`, `Quat.tPlus`, `Quat.tMinus`, `Quat.exists_inv_sqrt`, `Quat.sq_inv_aux`, `Quat.lt_neg_one_one`, `Quat.mod_eqv`, `Quat.mod_eqvE` | Exact | N | For every unit imaginary `p = xi + yj + zk` some `q` with `|q|² = 1` has `hopf q = p`. Approximate splitting decides `x > −1` (apart from `−i`) or `x < 1` (apart from `i`); then `q = (1 + x − zj + yk)/√(2(1+x))` or `q = (−z + yi + (1−x)j)/√(2(1−x))`. The choice is a proposition (`∨`), so this is existence, not a continuous section (that none exists over the whole sphere is classical and not formalized). |
| The fibres are circles | `Quat.hopf_fiber`, `Quat.hopf_mul_ofCpx`, `Quat.normOne_mul_ofCpx`, `Quat.circle_injective`, `Quat.complex_of_hopf_eqv_i`, `Quat.hopf_ofCpx` | Exact | N | For `|q|² = |q'|² = 1`: `hopf q = hopf q'` iff `q' = qc` with `c = a + bi`, `a² + b² = 1`; `c ↦ qc` is injective and stays on the 3-sphere; the unit circle is what fixes `i` (`c i c̄ = |c|² i`, and conversely a unit `c` with `c i c̄ = i` is complex). |
| Over each of two charts the 3-sphere is the chart times the circle | `Quat.chart_plus`, `Quat.chart_minus` | Exact | N | Where `x > −1` (or `x < 1`), every point is a chosen point over its image times one point of the circle. The algebraic form of "fibration"; continuity is not stated. |
| Identities used (four-square identity and conjugations) | `Quat.nsq_mul`, `Quat.nsq_conj_mul`, `Quat.mul_conj_mul`, `Quat.conj_mul_mul`, `Quat.hopf_conj_mul`, `Quat.conj_hopf_mul`, `Quat.two_sq_eqv`, `Quat.conj_congr`, `Quat.hopf_congr`, `Quat.smul_eqv_of_eqv_one`, `Quat.mul_eqv_one`, `Quat.eqv_zero_of_add_self`, `Quat.eqv_zero_of_mul_eqv_zero`, `Quat.eqv_zero_of_sq_add_sq`, `Quat.eqv_zero_of_mul_self` | Exact | N | By the normalizer, through `rfl` rewriting lemmas (`Quat.evalQ_hopfE` and others) so that no real is unfolded. |
| "The binary is two registers and the reversal of both must negate, forcing a twist, i.e. the radial register's mediator is `i`" | — | Missing | — | Needs a precise statement (module 67 covers part of it: `Middle.quarter_neg_eqv_mul_i`, `Middle.no_order_act_real`; candidate: an orientation-reversing self-map of the binary squaring to negation is `±i`, module 27). |

## 46 — Self-relation has three spatial axes and one parametric axis (title from the author's outline, 2026-12-21)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| One parametric axis: the reversal fixes exactly the real line, at every level | `Real.ofRealCD`, `Real.re`, `Real.cd_eqv_zero_of_add_self`, `Real.cd_neg_eqv_self_iff`, `Real.cd_conj_fixed_iff`, `Real.cd_conj_neg_iff`, `Real.im`, `Real.cd_split` | Exact | A+N | `x* = x` iff `x` is the real `re x` on the axis of `1`; `x* = −x` iff `re x = 0` (the spatial part). |
| Three spatial axes `i, j, ℓ` at level 3: mediators, spatial, pairwise anticommuting | `Real.unit_mul_eqv`, `Real.unit_mul_self`, `Real.unit_anticomm`, `Real.unit_conj`, `Real.oct_three_axes`, `Real.four_axes` | Exact | A+N | `i = e₁`, `j = e₂`, `ℓ = e₄`; checked by the normalizer through the tower. These are the adjoined generators; the listed properties do not single them out (`e₃` has them too). Requires `evalCD_conj` (module 44). |
| In `ℍ` the third axis is forced; the third doubling adjoins it independently | `Real.oct_k_forced`, `Real.oct_ell_independent`, `Quat.third_axis_forced`, `Real.assoc_ij_iff`, `Real.toQuat_conj`, `Real.nsq_toQuat` | Exact | A+N | In `ℍ` whatever anticommutes with `i` and `j` is a real multiple of `k`; `k = e₃` lies in the old ring and `ℓ` does not. Independence is non-associativity: `(ij)m = i(jm)` iff `m` lies in the old ring. |
| Every two of `i, j, ℓ` lie in an associative copy of `ℍ` | `Real.embIJ`, `Real.embIL`, `Real.embJL`, `Real.embIJE`, `Real.embILE`, `Real.embJLE`, `Real.evalCD_embIJE`, `Real.evalCD_embILE`, `Real.evalCD_embJLE`, `Real.embIJ_mul`, `Real.embIL_mul`, `Real.embJL_mul`, `Real.QuatEmbedding`, `Real.embIJ_embedding`, `Real.embIL_embedding`, `Real.embJL_embedding`, `Real.QuatEmbedding.assoc`, `Real.emb_units`, `Real.pairs_in_copies`, `Real.choiceIJ`, `Real.choiceIL`, `Real.choiceJL`, `Real.embIJ_part`, `Real.embIL_part`, `Real.embJL_part`, `Real.gen_units`, `Real.emb_conj` | Exact | A+N | Injective maps preserving equality, `1`, sums and products, sending `i, j` to `(i, j)`, `(i, ℓ)`, `(j, ℓ)`; the product is associative on each image. |
| The two readings reconciled | `Real.three_axes_reconciled`, `Real.anti_assoc` | Exact | A+N | Packages the rows above, the pairs in their copies included, with `(ij)ℓ = −i(jℓ)`. |
| **No zero divisors up to level 3, and some at every level from 4** | `Real.nsq_nonneg`, `Real.not_pos_nsq`, `Real.no_zero_div`, `Real.zero_div_up` | Exact | A+N | `xy = 0` and `x ≠ 0` give `y = 0` for `n ≤ 3`; from level 4 up by the sedenion pair, carried along the doublings. |
| **A square root of −1 mediates negation through level 3, not at level 4** | `Real.oct_root_mediates`, `Real.sed_root_not_mediator`, `Real.rootE`, `Real.sedYE` | Exact | A+N | Multiplying on the left by m twice is negation whenever m² = −1 in the octonions (left alternativity; below that, associativity). At level 4 some m has m² = −1 without this. Added after the audit of Paper V, 2026-12-23. |

## 47 — Halving the turn is the tower of rotations (title approved by the author 2026-12-21; stage 1 of "A self-relating line is the phase circle")

The full turn is normalized to `1` (dyadic angles `k/2ⁿ` of a turn). **The author's reading (2026-12-21): `1` and `2π` are the two presentations of a full turn from the two registers of the minimal binary: `1` is the radial presentation, supported by the outward order; `2π` is the isometric presentation (arc length), supported by the refinement order.** The radial count `1` is what these modules use; the isometric `2π` is in modules 48–50 (row below). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Powers, conjugates, the circle as a group | `Circle.halfR`, `Circle.nonNeg_halfR`, `Circle.pow`, `Circle.conj`, `Circle.pow_congr`, `Circle.pow_add`, `Circle.one_pow`, `Circle.mul_pow`, `Circle.pow_mul`, `Circle.pow_add_self`, `Circle.conj_mul_self`, `Circle.conj_mul_self_eqv_one`, `Circle.onCircle_mul`, `Circle.onCircle_one`, `Circle.onCircle_pow`, `Circle.eqv_one_of_pow_mul` | Exact | N | The unit circle (`Quat.OnCircle`, module 45) is closed under products (two-square identity); `z̄ z = 1` on it, so powers cancel. |
| Halving an angle | `Circle.Quarter`, `Circle.halfAngle`, `Circle.half_algebra`, `Circle.half_product`, `Circle.halfAngle_algebra`, `Circle.halfAngle_mul_self`, `Circle.halfAngle_quarter` | Exact | N | For `c + si` on the circle with `0 ≤ c ≤ 1`, `s ≥ 0`: `√((1+c)/2) + √((1−c)/2) i` is again such a point and squares to it. Square roots of nonnegative reals only. |
| The tower of rotations: each level squares to the one below | `Circle.rotUp`, `Circle.rot`, `Circle.quarter_i`, `Circle.rotUp_quarter`, `Circle.rot_succ_mul_self`, `Circle.rot_onCircle`, `Circle.rot_succ_pow_add_self`, `Circle.rot_pow_two_pow` | Exact | N | `1, −1, i, √i, …`; `tₙ^(2ⁿ) = 1`. The circle's twin of the radial tower (module 36). |
| The kernel is the integers | `Circle.neg_one_not_eqv_one`, `Circle.rot_succ_pow_odd`, `Circle.even_or_odd`, `Circle.two_pow_succ_mul`, `Circle.rot_pow_eqv_one_iff`, `Circle.rot_pow_eqv_one_iff.kernel` | Exact | N | `tₙᵏ = 1` iff `2ⁿ ∣ k`. Purely algebraic: an odd power of `tₙ₊₁` equal to `1` gives `(−1)^odd = 1` after squaring `n` times. |
| The dyadic angles: refinement, sums to products, period, faithful modulo whole turns | `Circle.cexpD`, `Circle.cexpD_def`, `Circle.cexpD_onCircle`, `Circle.cexpD_refine`, `Circle.cexpD_add`, `Circle.cexpD_period`, `Circle.cexpD_eqv_iff`, `Circle.cexpD_half_quarter` | Exact | N | `k/2ⁿ ↦ tₙᵏ` (natural `k`; every dyadic angle has a natural representative modulo a turn). Two angles at a level give the same point iff they differ by whole turns. |
| "A self-relating line is the phase circle" (outline title) | `Circle.phase_circle`, `Circle.cexpR_onto`, `Circle.cexpR_eqv_iff`, `Circle.cexpR_add` | Exact | N | Proved in module 53: `e : ℝ → S¹` (angles in turns) lands on the circle, turns sums into products, identifies two angles exactly when they differ by an integer (50), and is onto (53): `ℝ/ℤ ≅ S¹`. The cover and lifting are module 54. |
| The two presentations of a full turn: `1` (radial, outward order) and `2π` (isometric, refinement order) | `Circle.cexpR_one`, `Circle.cexpR_eqv_one_iff`, `Circle.twoPi`, `Circle.per_le_twoPi`, `Circle.absC_cexpR_sub_le`, `Circle.twoPi_least`, `Circle.polyLen_le` | Exact | N | The author's reading (2026-12-21), `2π` as the arc length approved 2026-12-22. Radial: the turn is `1`, the generator of the kernel of `e` (47, 49, 50). Isometric: its length is `2π`, the limit of the inscribed perimeters (48), and the Lipschitz constant of `e` (49). |

## 48 — The isometric presentation of the turn is its arc length (title approved by the author 2026-12-22; formerly "The chords of the tower shrink with its levels"; stage 2 of the phase circle)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Order helpers | `Circle.le_of_mul_self_le`, `Circle.sqrt_le_of_le_mul_self`, `Circle.le_of_mul_le_mul_pos`, `Circle.le_add_of_nonNeg` | Exact | N | Squares compare nonnegatives; cancelling a positive factor. |
| The modulus of a complex number | `Circle.nsqC`, `Circle.nsqC_def`, `Circle.absC`, `Circle.absC_def`, `Circle.nonNeg_nsqC`, `Circle.absC_nonneg`, `Circle.absC_mul_self`, `Circle.nsqC_congr`, `Circle.absC_congr`, `Circle.nsqC_mul`, `Circle.absC_mul`, `Circle.nsqC_conj`, `Circle.absC_conj`, `Circle.absC_of_onCircle`, `Circle.re_le_absC`, `Circle.neg_re_le_absC`, `Circle.im_le_absC`, `Circle.neg_im_le_absC`, `Circle.absC_add_le`, `Circle.CClose`, `Circle.cclose_def`, `Circle.cclose_of_absC_le` | Exact | N | `|z| = √(x² + y²)`: multiplicative, `1` on the circle, triangle inequality (from `Re(z w̄) ≤ |z w̄|`). |
| **The chord bound** `|t_N − 1| ≤ 8/2ᴺ` (`N ≥ 2`) | `Circle.sub1`, `Circle.qC`, `Circle.fourR`, `Circle.pow4`, `Circle.qC_congr`, `Circle.qC_onCircle`, `Circle.add1`, `Circle.sub1_mul_self`, `Circle.nsqC_add1`, `Circle.qC_mul_self`, `Circle.nonNeg_fourR`, `Circle.nonNeg_pow4`, `Circle.chord_step`, `Circle.qC_le_two`, `Circle.chord_invariant`, `Circle.pow4_mul_dyadic`, `Circle.chord_le` | Exact | N | Stated as `|rotUp m − 1| ≤ 2/2ᵐ`. From `q(w²) = q(w)(4 − q(w))` on the circle by the division-free invariant `4ᵐ q ≤ 4 − q` (the circumscribed perimeters never exceed the square's `8`). |
| Telescoping on the circle | `Circle.absC_zero_like`, `Circle.absC_pow_sub_one_le` | Exact | N | `|zᵏ − 1| ≤ k|z − 1|` for `|z| = 1`. |
| Integer angles | `Circle.cexpW`, `Circle.cexpW_def`, `Circle.cexpW_onCircle`, `Circle.pow_mul_pow_absorb`, `Circle.rot_mul_conj`, `Circle.cexpW_congr`, `Circle.cexpW_add`, `Circle.conj_mul`, `Circle.conj_congr`, `Circle.cexpW_refine`, `Circle.cexpW_refineW`, `Circle.cexpW_ofNat` | Exact | N | `k/2ⁿ ↦ tₙ^{k₊} t̄ₙ^{k₋}` for integers `k` (`Weight`): equal integers, equal points; sums to products; refinement; natural `k` gives `cexpD`. |
| Lipschitz at one level | `Circle.absC_cexpW_sub_le`, `Circle.absC_cexpW_sub_le_chord`, `Circle.eight_dyadic` | Exact | N | `|e(k) − e(K)| ≤ j · 2/2ᵐ` at level `m + 2` when `k = K + j`; sharper, `≤ j |t_{m+2} − 1|`. |
| The inscribed perimeters | `Circle.twoPowR`, `Circle.nonNeg_twoPowR`, `Circle.ofRat_dyadic_add`, `Circle.twoPowR_mul_dyadic`, `Circle.chord`, `Circle.per`, `Circle.per_def`, `Circle.chord_nonneg`, `Circle.qC_rel`, `Circle.side_eq` | Exact (definition) | N | `P_m = 2^{m+2} |t_{m+2} − 1|`: the perimeter of the regular inscribed `2^{m+2}`-gon, whose sides are all equal. |
| **They do not decrease, grow by at most `4/2ᵐ` a step, and are at most `8`** | `Circle.arc_step`, `Circle.arc_step_at`, `Circle.per_mono`, `Circle.per_mono_add`, `Circle.per_mono_le`, `Circle.per_step_aux`, `Circle.per_succ_le`, `Circle.eightR`, `Circle.per_le_eight`, `Circle.four_le_per_zero` | Exact | N | From `c² = q(4 − q)`, `c'² = q`: `c ≤ 2c'` and `0 ≤ 2c' − c ≤ q`, division-free. |
| **They converge; their limit is `2π`** | `Circle.four_eight_aux`, `Circle.per_telescope`, `Circle.arcSeq`, `Circle.eight_halvings`, `Circle.eight_dyadic_three'`, `Circle.arc_diff`, `Circle.arc_close`, `Circle.arc_reg`, `Circle.twoPi`, `Circle.twoPi_def`, `Circle.close_arcSeq_twoPi`, `Circle.le_of_forall_le_add`, `Circle.per_le_twoPi`, `Circle.twoPi_le_eight`, `Circle.four_le_twoPi`, `Circle.four_sqrt_two_le_twoPi`, `Circle.nonNeg_twoPi`, `Circle.polyLen_le`, `Circle.polyLen`, `Circle.lip_real`, `Circle.algA`, `Circle.algB`, `Circle.algC` | Exact (definition of `2π`) | N | Telescoping gives a regular sequence (module 35); `2π` is its limit, the arc length of the turn: every inscribed perimeter is `≤ 2π`, and `4 ≤ 2π ≤ 8` (Archimedes). It is the arc length: no polygon inscribed at increasing angles is longer than `2π` times the angle it spans (`Circle.polyLen_le`, 50). |

## 49 — The limits of the turn are the phase circle (title approved by the author 2026-12-22; stage 2 of the phase circle, the extension)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Closeness of complex numbers | `Circle.cclose_symm`, `Circle.cclose_trans`, `Circle.cclose_mono`, `Circle.cclose_congr`, `Circle.eqv_of_cclose_mul`, `Circle.cclose_of_cclose_slack`, `Circle.sq_le_of_close`, `Circle.sum_sq_le`, `Circle.absC_le_of_cclose`, `Circle.absC_sub_comm`, `Circle.absC_le_sub_add`, `Circle.eqv_of_cclose_zero` | Exact | N | Coordinatewise closeness and the modulus, both ways. |
| Lipschitz at the tower, across levels | `Circle.natR_mul_le`, `Circle.cclose_cexpW`, `Circle.cclose_cexpW_cexpW` | Exact | N | Tower points within `e` have points within `8e` (levels `≥ 2`). |
| **The extension** to all reals | `Circle.eSeq`, `Circle.eight_dyadic_three`, `Circle.eSeq_cclose`, `Circle.reSeq_reg`, `Circle.imSeq_reg`, `Circle.cexpR`, `Circle.cexpR_def`, `Circle.cclose_eSeq_cexpR`, `Circle.sixteen_dyadic`, `Circle.cclose_cexpR_cexpW`, `Circle.dist_seq_apx_le`, `Circle.cclose_cexpR_apx`, `Circle.eight_add` | Exact (definition) | N | `e(θ)` is the limit (module 35, in each coordinate) of the points at `θ`'s approximants (module 41); key estimate: `θ` within `e` of a tower point `p` gives `e(θ)` within `8e` of `e(p)`. |
| It agrees with the tower and respects equality | `Circle.cexpR_dyad`, `Circle.cexpR_congr` | Exact | N | At `K/2ᵐ⁺²`, `e` is `cexpW K (m + 2)`. |
| It lands on the unit circle | `Circle.cexpR_onCircle` | Exact | N | `|e(θ)| = 1`. |
| It turns sums into products, with period one turn | `Circle.absC_mul_sub_le`, `Circle.cexpR_add`, `Circle.cexpR_one`, `Circle.cexpR_zero`, `Circle.cexpR_add_one` | Exact | N | `e(θ + φ) = e(θ) e(φ)`; `e(0) = e(1) = 1`; `e(θ + 1) = e(θ)`. A homomorphism `(ℝ, +) → (S¹, ·)`. |
| **Its least Lipschitz constant is `2π`** | `Circle.natR_eight`, `Circle.twoPi_le_natR`, `Circle.le_of_forall_le_add_mul`, `Circle.absC_cexpW_le_twoPi`, `Circle.final_bound_aux`, `Circle.absC_cexpR_sub_le`, `Circle.twoPi_least`, `Circle.chord_as_e`, `Circle.dy1` | Exact | N | `|θ − φ| ≤ e` (as `DistLe`) gives `|e(θ) − e(φ)| ≤ 2π e`, and any constant that serves is at least `2π`. |

## 50 — The whole turns are the only returns (title approved by the author 2026-12-23; stage 2 of the phase circle, the kernel)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Natural-number facts | `Circle.two_pow_succ`, `Circle.not_dvd_small` | Exact | N | `0 < k + 1 ≤ 2ᵐ⁺¹` is not a multiple of `2ᵐ⁺²`. |
| The first quarter of every level lies in the closed first quadrant | `Circle.quarter_congr`, `Circle.quarter_one`, `Circle.rot_pow_quarter`, `Circle.i_mul_re`, `Circle.i_mul_im`, `Circle.pow_quarter_add`, `Circle.upper_of_quarter`, `Circle.square_one_aux`, `Circle.quarter_step`, `Circle.quarter_all` | Exact | N | `t_{m+2}ᵏ` for `k ≤ 2ᵐ`; a point leaving the quadrant would square to `1` one level down, forbidden by module 47's exact kernel. Hence the first half is in the upper half-plane. |
| Between a quarter and three quarters of a turn the point is far from `1` | `Circle.one_le_absC_far` | Exact | N | `|tᵏ − 1| ≥ 1` for `2ᵐ ≤ k ≤ 3·2ᵐ` at level `m + 2`. |
| No return between `5/16` and `5/8` of a turn | `Circle.c7`, `Circle.ofRat_neg`, `Circle.zle_of_dyad_le`, `Circle.lower_of_close`, `Circle.upper_of_close`, `Circle.close_apx`, `Circle.not_cexpR_eqv_one` | Exact | N | Via the approximant of level 7 and module 49's estimate. |
| Doubling | `Circle.sj`, `Circle.le_of_add_self_le`, `Circle.small_base`, `Circle.small_of_cexpR_eqv_one` | Exact | N | `e(δ) = 1`, `δ ≤ 5/8` give `δ ≤ (5/16)/2ʲ` for every `j`. |
| **The kernel is the integers** | `Circle.intR`, `Circle.intR_def`, `Circle.cexpR_intR`, `Circle.cexpR_neg_eqv_one`, `Circle.cexpR_sub_intR`, `Circle.eqv_intR_of`, `Circle.neg_le_neg'`, `Circle.le_of_neg_le`, `Circle.le_neg_of_lt`, `Circle.shift_bounds`, `Circle.sub_intR_zadd`, `Circle.cexpR_eqv_one_iff` | Exact | N | `e(θ) = 1` iff `θ = K` for an integer `K`. The integer is found by rounding with approximate splitting among three candidates (an existence, not a continuous choice). |
| **Two angles give the same point iff they differ by an integer** | `Circle.cexpR_eqv_iff` | Exact | N | `e(θ) = e(φ)` iff `θ − φ` is an integer: `ℝ/ℤ → S¹` is injective. |

## 09 — The ambient is locally and globally extended to points (title from the author's outline; library `Geometry`, `Nat`-free)

Reading approved by the author 2026-12-22: a point is an element of an affine space (Mathlib's
`AddTorsor V P`), here up to relations. No `Nat` (checked by `scripts/NatFree.lean`), no axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Groups and affine spaces | `AddGrp`, `Torsor` | Exact (definition) | L | `Torsor G P`: `vadd`, `vsub`, `0 +ᵥ p = p`, `(v + w) +ᵥ p = v +ᵥ (w +ᵥ p)`, `(p −ᵥ q) +ᵥ q = p`, `(v +ᵥ p) −ᵥ p = v`, nonempty: Mathlib's `AddTorsor` up to relations. |
| Undifferentiated as a whole: any two points are related by a translation, which is unique | `Torsor.SameOrbit`, `Torsor.sameOrbit_def`, `Torsor.sameOrbit_total`, `Torsor.free`, `Torsor.vadd_eqv_iff` | Exact | L | Transitive and free action. |
| Undifferentiated at every position: no point is distinguished | `Torsor.invariant_iff`, `Torsor.invariant_everywhere`, `Torsor.shift`, `Torsor.shift_base`, `Torsor.shift_equivariant`, `Torsor.shift_vsub` | Exact | L | A property respecting equality and preserved by translations holds at one point iff at every point; and any point is carried to any other by a map commuting with translations and keeping every difference. |
| An origin makes points vectors; changing the origin adds a constant vector | `Torsor.toVec`, `Torsor.ofVec`, `Torsor.toVec_def`, `Torsor.ofVec_def`, `Torsor.ofVec_toVec`, `Torsor.toVec_ofVec`, `Torsor.toVec_vadd`, `Torsor.vsub_chasles`, `Torsor.toVec_change` | Exact | L | Inverse identifications carrying translation to addition; two origins differ by a constant vector (Chasles). |
| Every group is an affine space over itself | `AddGrp.selfTorsor`, `AddGrp.selfTorsor_vadd`, `AddGrp.selfTorsor_vsub` | Exact | L |  |

## 51 — Gluing the carries of self-relation is a line (title from the author's outline)

Reading approved by the author 2026-12-22: the line through `p`, `q` is Mathlib's
`line[ℝ, p, q] = affineSpan ℝ {p, q}`. Up to relations. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Real vector spaces and affine subspaces | `RVec`, `RVec.IsAffineSubspace`, `AddGrp.eqv_zero_of_eqv_add_self`, `AddGrp.neg_unique`, `RVec.zero_smul`, `RVec.neg_smul`, `RVec.sub_smul`, `RVec.vsub_vadd_vadd` | Exact (definition) | N | Mathlib's `Module ℝ V` and `AffineSubspace` (closed under `c (p₁ −ᵥ p₂) +ᵥ p₃`), up to relations. |
| **The line through `p` and `q` is the affine span of `{p, q}`** | `RVec.line`, `RVec.line_def`, `RVec.line_left`, `RVec.line_right`, `RVec.line_isAffine`, `RVec.line_minimal`, `RVec.line_iff_span`, `RVec.line_degenerate` | Exact | N | `{t (q −ᵥ p) +ᵥ p}` contains `p`, `q`, is an affine subspace, and lies in every affine subspace containing both. If `q` is `p` it is that one point. |
| **Gluing the carries is the line**: the least affine subspace containing every carry of `p`; closed under carrying, both ways | `RVec.line_carry_forward`, `RVec.line_carry_back`, `RVec.carryPt`, `RVec.carryPt_eqv`, `RVec.carryPt_line`, `RVec.line_intR`, `RVec.line_iff_carries` | Exact | N | The `n`-th forward carry is `n (q −ᵥ p) +ᵥ p`; every integer multiple of the step lies on the line. |
| The real line | `Real.addGrp`, `Real.rvec`, `Real.line_zero_one` | Exact | N | `ℝ` is a real vector space and an affine space over itself; the line through `0` and `1` is all of `ℝ`. |

## 52 — The half turn passes once from unity to the exchange (title approved by the author 2026-12-22; formerly "The shadow of the turn decreases on the half turn"; stage 2 of the phase circle, the order)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Far from `1` on `(9/32, 5/8]` | `Circle.halfQ`, `Circle.half_le_absC_far` | Exact | N | `|e(y) − 1| ≥ 1/2` there (module 50's tower estimate, at level 7). |
| Doubling and the chord lower bound | `Circle.absC_sub1_add_self`, `Circle.tj`, `Circle.lt_add_self`, `Circle.chord_lower`, `Circle.pos_ofRat_dyadic`, `Circle.chord_pos_of` | Exact | N | `|e(2x) − 1| ≤ 2|e(x) − 1|`; `|e(x) − 1| ≥ 1/2ʲ⁺¹` on `((9/32)/2ʲ, 5/8]`; positive at every rational in `(0, 5/8]`. |
| The sine is positive on the open half turn | `Circle.nsqC_sub1_mul_self`, `Circle.pos_fourR`, `Circle.pos_im_sq_of`, `Circle.pos_of_mul_self_pos`, `Circle.dyad_le_of_zle`, `Circle.dyad_half`, `Circle.dyad_zero`, `Circle.sub_le_of_le_of_nonneg`, `Circle.exists_dyad_half`, `Circle.im_nonneg`, `Circle.cexpR_neg_conj`, `Circle.chord_symm`, `Circle.pos_ofRat_of_lt`, `Circle.im_pos` | Exact | N | `|e(2x) − 1|² = 4(Im e(x))²`; `Im e(x) ≥ 0` on `[0, 1/2]` (every real, by dyadic points inside `[0, 1/2]`); `Im e(t) > 0` at rationals in `(0, 1/2)`; `e(−h) = conj e(h)`; chords symmetric. |
| **Strict decrease of the shadow** | `Circle.re_diff_aux`, `Circle.half_facts`, `Circle.re_lt_re` | Exact | N | For rationals `0 ≤ q < r ≤ 1/2`: `Re e(r) < Re e(q)`, as `Re e(q) − Re e(r) = 2 Im e((q+r)/2) Im e((r−q)/2)`. |

## 53 — A self-relating line is the phase circle (title from the author's outline; completes stage 2)

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Helpers | `Circle.eR`, `Circle.eR_def`, `Circle.eR_congr`, `Circle.re_le_one`, `Circle.neg_one_le_re`, `Circle.eR_zero`, `Circle.eR_half`, `Circle.re_lip`, `Circle.eight_dyadic_le`, `Circle.mid_facts`, `Circle.halfQ_add`, `Circle.halfQ_pos`, `Circle.mid_lt`, `Circle.close_add_dyadic`, `Circle.pos_combine`, `Circle.sub_le_of_le_add'`, `Circle.sub_le_of_sub_le'`, `Circle.sub_le_trans`, `Circle.sub_le_of_le_left`, `Circle.sq_eq_of_circle` | Exact | N | The shadow moves by at most `8e` when the angle moves by `e`. |
| **The angle of a point as a decided cut** | `Circle.angleLower`, `Circle.angleUpper`, `Circle.angleLower_def`, `Circle.angleUpper_def`, `Circle.angleLower_congr`, `Circle.angleUpper_congr`, `Circle.angle_disjoint`, `Circle.angleLower_up`, `Circle.angleUpper_down`, `Circle.angleLower_of_lt`, `Circle.angleUpper_of_lt`, `Circle.angleLocate`, `Circle.angleDCut`, `Circle.angle`, `Circle.angle_def`, `Circle.lt_angle_iff`, `Circle.angle_lt_iff`, `Circle.angle_nonneg`, `Circle.angle_le_half` | Exact (definition) | N | Lower: `q < 0`, or `q ∈ [0, 1/2]` and `Re w < Re e(q)`; upper symmetric. Locatedness decided as data (rational comparison and `Real.split`, module 42), by module 52's strict decrease. The angle lies in `[0, 1/2]`. It is the angle with the real part of `w`; an angle of `w` itself when `Im w ≥ 0` (next row). |
| **The angle returns the point** | `Circle.re_cexpR_angle`, `Circle.cexpR_angle` | Exact | N | `Re e(angle w) = Re w`; with `Im w ≥ 0`, `e(angle w) = w` (unique nonnegative square roots). |
| **Onto** | `Circle.sum_nonneg_of`, `Circle.onto_of_rot`, `Circle.cexpR_eighth`, `Circle.cexpR_quarter`, `Circle.rot3_re_im`, `Circle.im_rot_aux`, `Circle.cexpR_onto` | Exact | N | Every point of the circle is `e(θ)`: approximate splitting of the real and imaginary parts at `±1/2` gives four overlapping arcs of 150°, each rotated into the upper half by `e(±1/8)` or `e(±3/8)`. An existence (`∃`): the choice of arc is a proposition. |
| **`ℝ/ℤ ≅ S¹`** | `Circle.phase_circle` | Exact | N | Homomorphism, kernel the integers, onto: a bijective homomorphism of setoids. Onto is an existence; no inverse map is constructed. |
| An angle of every point, computed; `2π` as the least upper bound of the inscribed lengths over a turn | `Circle.angleData`, `Circle.angleOfRot`, `Circle.polyLen_le_fin`, `Circle.regular`, `Circle.regular_one`, `Circle.regular_e`, `Circle.regular_mono`, `Circle.regular_ends`, `Circle.polyLen_regular`, `Circle.polyLen_per`, `Circle.natR_add_nat`, `Circle.natR_two_pow`, `Circle.twoPi_sup` | Exact | N | Added after the audit of Paper VI, 2026-12-23. The computed angle may depend on the representing sequences; it is not claimed to respect equality. |
| **The phase circle is a line with its carries identified** (wording approved by the author 2026-12-23) | `RVec.circle_from_line`, `RVec.wrap_iff`, `RVec.pointAt`, `RVec.SameUpToCarries`, `RVec.Step`, `Real.step_zero_one` | Exact | N | For any line of a real affine space (51) whose step is not degenerate (different multiples differ): its points at t and s go to the same point of the circle iff an integer multiple of the step leads from one to the other, and every point of the circle is reached. The carries that glue the line (51) are the ones identified here. |
| The shadow strictly decreases at all real angles of the half turn | `Circle.re_lt_re_real`, `Circle.re_le_re_real`, `Circle.half_facts_le` | Exact | N | Strengthens 52's `Circle.re_lt_re` (rational angles). |

## 54 — The mediator enforces coherence as a cover on the phase circle (title from the author's outline; stage 3)

Reading approved by the author 2026-12-22: paths are maps with an explicit modulus of continuity;
path lifting; the winding number as the change of a lift. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **The cover is locally trivial** | `Circle.quarterR`, `Circle.i_onCircle`, `Circle.sa`, `Circle.sa_def`, `Circle.cexpR_sa`, `Circle.sa_bounds`, `Circle.eqv_of_cexpR_eqv_near`, `Circle.la`, `Circle.la_def`, `Circle.Near`, `Circle.near_def`, `Circle.cexpR_mul_neg`, `Circle.near_center`, `Circle.cexpR_la`, `Circle.sub_mul_right`, `Circle.close_add_left`, `Circle.locally_trivial`, `Circle.sa_close` | Exact | N | For `Re w ≥ 0` the small angle `sa w = angle(i w) − 1/4` has `e(sa w) = w` and `|sa w| ≤ 1/4` (a local inverse); Turned to any centre `e(φ)`, `la φ` is a continuous local inverse on the closed half circle around it, and the angles of `w` there are exactly `la φ w + K`, one for each integer `K`. `e` is injective on intervals of length `5/8`. |
| Discrete paths and their lifts | `Circle.DPath`, `Circle.conj_onCircle`, `Circle.DPath.stepQ`, `Circle.DPath.stepQ_onCircle`, `Circle.DPath.stepA`, `Circle.DPath.cexpR_stepA`, `Circle.DPath.wind`, `Circle.DPath.lift`, `Circle.DPath.conj_mul_self'`, `Circle.DPath.cexpR_wind`, `Circle.DPath.lift_eqv`, `Circle.DPath.cexpR_lift`, `Circle.DPath.lift_sub` | Exact | N | Points of the circle with steps of at most a quarter turn; the lift from any angle over the starting point lies over the path; its change is the winding (the sum of the step angles). |
| **Uniqueness of discrete lifts** | `Circle.DPath.near_of_steps`, `Circle.DPath.quarter_add_le`, `Circle.DPath.lift_unique` | Exact | N | Every sequence over the path with the same start and steps of at most a quarter turn is the lift. |
| **The winding number of a discrete loop is an integer** | `Circle.DPath.wind_int` | Exact | N | By the kernel (module 50). |
| The `n`-fold loop winds `n` times | `Circle.nLoop`, `Circle.zadd_zofNat`, `Circle.nLoop_wind`, `Circle.everyCorner_wind`, `Circle.la_zero` | Exact | N | `t^{nk}` at level `m + 2`, `n ≤ 2ᵐ`, over `2^{m+2}` steps. |
| Continuous paths and lifts | `Circle.UnifCont`, `Circle.unifCont_def`, `Circle.IsLift`, `Circle.isLift_def`, `Circle.dyad_one`, `Circle.exists_dyad_unit`, `Circle.grid_mem`, `Circle.grid_close`, `Circle.uc_congr`, `Circle.cexpR_sub_eqv_one`, `Circle.close_sub`, `Circle.zero_mem`, `Circle.one_mem` | Exact (definition) | N | Functions on `[0, 1]` with a modulus `ω` (`|s − t| ≤ 1/2^{ω n} ⇒ |f s − f t| ≤ 1/2ⁿ`); `θ` is a lift of `γ` when `e(θ t) = γ t`. |
| **Uniqueness of continuous lifts** | `Circle.lift_unique` | Exact | N | Two lifts with moduli that agree at `0` agree on `[0, 1]` (their difference is integer-valued and continuous, hence constant along a fine grid). |
| **The winding number of a loop** is an integer and independent of the continuous lift | `Circle.wind_int`, `Circle.wind_indep` | Exact | N | `θ 1 − θ 0`. Independence is for lifts with a modulus of continuity; without one it fails. |
| `t ↦ e(n t)` winds `n` times | `Circle.circleLoop_wind` | Exact | N | Lift `t ↦ n t`, modulus `k ↦ k + n`. |
| **Existence of a continuous lift** for every path with a modulus, from any angle over its start | `Circle.lift_exists_from`, `Circle.lift_exists`, `Circle.PathMod`, `Circle.pathMod_def`, `Circle.pm_congr`, `Circle.liftC`, `Circle.liftC_def`, `Circle.sT`, `Circle.sT_mem`, `Circle.sT_close`, `Circle.sT_zero`, `Circle.sT_top`, `Circle.stepT`, `Circle.stepT_onCircle`, `Circle.stepT_re`, `Circle.stepT_close`, `Circle.windT`, `Circle.cexpR_windT`, `Circle.windT_close`, `Circle.liftC_isLift`, `Circle.liftC_unifCont`, `Circle.sa_congr`, `Circle.sa_sub_le`, `Circle.sa_close`, `Circle.angle_congr`, `Circle.re_nonneg_of_close`, `Circle.close_mul_left`, `Circle.close_mul_right`, `Circle.absC_conj_sub`, `Circle.pow_tj_le`, `Circle.c7_36_nonneg`, `Circle.c7_36_le_one`, `Circle.sub_swap`, `Circle.lift_unique`, `Circle.cexpR_eqv_iff` | Exact | N | Added 2026-12-22. A map `γ : ℝ → S¹` (on the circle at every real) with a modulus `ω` on `[0, 1]` (`Circle.PathMod`: `|s − t| ≤ 1/2^{ω n} ⇒ |γ s − γ t| ≤ 1/2ⁿ`) and an angle `θ₀` with `e(θ₀) = γ(0)` has a lift with modulus `n ↦ ω(n + ω 4 + 3)` and `θ(0) = θ₀` (`Circle.lift_exists_from`). Construction (`Circle.liftC`): `θ(t) = θ₀ + Σⱼ sa(γ(s_{j+1}) γ(s_j)*)` over the samples `s_j = t j/2^{ω 4}`, whose steps turn by at most a quarter; `Circle.lift_exists` gives it with `θ(0) − θ₀` an integer, and shifting by that integer (`e(−K) = 1`) starts it at `θ₀`. With `Circle.lift_unique`, the lifts of a path correspond to the angles over `γ(0)`, which differ by whole turns (`Circle.cexpR_eqv_iff`): path lifting for `e : ℝ → S¹`. Stage 3 complete. |

## 55 — The mediators span space and turn it (title approved by the author 2026-12-22; formerly "The plane and space are affine over the registers")

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **The plane**: `ℝ²` (the complex register) as a real vector space and an affine space, directions `1`, `i` | `Plane.addGrp`, `Plane.smul`, `Plane.rvec`, `Plane.plane`, `Plane.coords`, `Plane.indep` | Exact | N | Up to relations. |
| **Space**: `ℝ³` as a real vector space and an affine space, the three axes as directions | `Vec3`, `Vec3.Eqv`, `Vec3.eqv_def`, `Vec3.zero`, `Vec3.add`, `Vec3.neg`, `Vec3.smul`, `Vec3.e1`, `Vec3.e2`, `Vec3.e3`, `Vec3.dot`, `Vec3.dot_def`, `Vec3.cross`, `Vec3.addGrp`, `Vec3.rvec`, `Vec3.space`, `Vec3.coords`, `Vec3.indep`, `Vec3.dot_axes` | Exact | N | The axes span, are independent, and are orthonormal. |
| **Space is the imaginary quaternions; the axes are `i, j, k`** | `Vec3.toQuat`, `Vec3.toQuat_e1`, `Vec3.toQuat_e2`, `Vec3.toQuat_e3`, `Vec3.toQuat_eqv_iff`, `Vec3.toQuat_add`, `Vec3.toQuat_mul`, `Vec3.cross_e1_e2`, `Vec3.mul_self_iff`, `Vec3.toQuat_onto`, `Quat.mul_self_eqv_neg_one_iff` | Exact | N | The quaternion product of two vectors is `−(v · w) + v × w` (`ij = k` is `e₁ × e₂ = e₃`); every quaternion with real part `0` is a vector of space, and the unit vectors are exactly the mediators (45). |
| **Rotations of space by unit quaternions** | `Vec3.conjAct`, `Vec3.rot`, `Vec3.rotE`, `Vec3.rotE_real`, `Vec3.rot_real`, `Vec3.nsq_conj`, `Vec3.nsq_toQuat`, `Vec3.nsq_split`, `Vec3.dot_rot`, `Vec3.rot_add`, `Vec3.rot_e1`, `Vec3.dot_rot_e1`, `Vec3.toQuat_rot`, `Vec3.conj_mul_self`, `Vec3.cancel_mid`, `Vec3.conj_mul_conj`, `Vec3.conjAct_mul`, `Vec3.conj_real_add`, `Vec3.rot_products`, `Vec3.rot_cross`, `Vec3.rot_dot`, `Vec3.rot_smul`, `Vec3.rot_congr`, `Vec3.conj_mul`, `Vec3.rot_mul`, `Vec3.rot_one`, `Vec3.rot_conj_rot` | Exact | N | `v ↦ q v q̄` keeps space, preserves sums, real multiples, the dot product and the cross product (so orientation); a product of quaternions is the composite, and `q̄` undoes `q`; every rotation of space arises so (`Axis.rotation_is_spin`, 72); the axis `e₁ = i` is moved by the Hopf map (45) to a unit vector. |

## 56 — The ambient is in equilibrium between its duals (title approved by the author 2026-12-22)

Finite configurations of integer points (core `Int`, computed by `rfl`; equality on `Int` through
`Int.decEq`, since `==` on `Int` and catch-all matches bring `Classical.choice`). The author's
outline: cuboctahedron as ambient, cube as outward order, octahedron as mediator; the
flex–dual–flex cycle (jitterbug) is the Eisenstein flex (module 58).

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Integer points, the unit box, the four polyhedra | `Poly.P3`, `Poly.intEq`, `Poly.dot3`, `Poly.add3`, `Poly.sub3`, `Poly.smul3`, `Poly.peq`, `Poly.n2`, `Poly.d2`, `Poly.sum3`, `Poly.mem3`, `Poly.box`, `Poly.oct`, `Poly.cubo`, `Poly.cube`, `Poly.rhomb`, `Poly.oct_eq`, `Poly.counts` | Exact (definition) | N | Octahedron, cuboctahedron, cube: the points of `{−1, 0, 1}³` of length² `1`, `2`, `3`; rhombic dodecahedron = cube ∪ 2·octahedron. `6, 12, 8, 14` vertices. |
| **The octahedron is the mediator** | `Poly.oct_eq`, `Vec3.neg_dot_self`, `Vec3.oct_mediators` | Exact | N | `±e₁, ±e₂, ±e₃` are `±i, ±j, ±k`, each squaring to `−1`. There are no integer points of length² 1 outside the unit box: `sq_sum_eqv_one_iff` (module 57, over the integers of module 20). |
| **The cuboctahedron is the sums of two orthogonal mediators** | `Poly.cubo_sums`, `Poly.sums_cubo` | Exact | N |  |
| **Vector equilibrium: radius = edge** | `Poly.cubo_equilibrium`, `Poly.cubo_degree` | Exact | N | Length² `2`; distinct vertices at distance² `≥ 2`, nearest at `2`; four neighbours each (`24` edges). |
| Faces of the cuboctahedron | `Poly.cubo_faces` | Exact | N | `8` triangles (towards cube vertices), `6` squares (towards octahedron vertices). |
| **The cube and the octahedron are dual** | `Poly.cube_shape`, `Poly.cube_oct_dual` | Exact | N | Octahedron vertices are centres of the cube's square faces; cube vertices are centres of the octahedron's triangles. |
| **The rhombic dodecahedron and the cuboctahedron are dual** | `Poly.rhomb_cubo_dual` | Exact | N | Each cuboctahedron vertex is the normal of a rhombic face (two cube and two doubled-octahedron vertices). |
| Kissing number `12` | `Poly.cubo_equilibrium` | Partial | N | Twelve spheres of radius `√2/2` centred at the cuboctahedron's vertices (length `√2`) touch a central one of the same radius and pairwise do not overlap (distance `≥ √2` = twice the radius). That thirteen is impossible (Schütte–van der Waerden) is out of reach. |
| The flex–dual–flex cycle (jitterbug) | `Jitter.Flex` (58) | Exact (definition approved) | N | Definition approved by the author 2026-12-22 (the Eisenstein flex); formalized in module 58. |
| The faces are regular triangles and squares, the dual's faces have equal sides, and "directly above" is the covering relation | `Poly.cuboFace`, `Poly.cubo_faces_regular`, `Poly.rhomb_faces_equal_sides`, `Poly.ble3s`, `Poly.covers3`, `Poly.adj_covers` | Exact | N | Added after the audit of 2026-12-23: every edge of the cuboctahedron lies on exactly two of the 14 planes. |
| **The cube is the outward order** on three covers (the author's outline: "cube as outward order") | `Poly.outward_order_is_cube`, `Poly.Cov3`, `Poly.Outward3`, `Poly.outward3_def`, `Poly.inhab`, `Poly.inhab_iff`, `Poly.imp_pos_iff`, `Poly.outward_seg_iff`, `Poly.cls`, `Poly.ble3`, `Poly.and3_iff`, `Poly.outward3_iff`, `Poly.eq_of_imp_imp`, `Poly.imp_refl`, `Poly.outward3_equiv_iff`, `Poly.bit`, `Poly.rep`, `Poly.inhab_bit`, `Poly.cls_rep`, `Poly.classes`, `Poly.classes_length`, `Poly.sgn`, `Poly.vertex`, `Poly.bdiff`, `Poly.one3`, `Poly.adj`, `Poly.beq'`, `Poly.classes_cube`, `Poly.adj_one_way`, `Poly.bottom_top`, `Distinction.outward_lt_iff` | Exact | N | Formal reading approved by the author 2026-12-22. With a cover on each of the three axes, the outward order (module 19: it sees only whether a cover is inhabited) has exactly eight classes, empty or inhabited on each axis, the minimal binary of module 06 once per axis; ordered axis by axis, as `(±1, ±1, ±1)` they are the vertices of the cube `Poly.cube`, one class is a step above another exactly along an edge of the cube, and all-empty and all-inhabited are opposite vertices. |
| **The two tetrahedra in the cube** | `Poly.neg3`, `Poly.par`, `Poly.tetra`, `Poly.tetraNeg`, `Poly.tetra_eq`, `Poly.tetraNeg_eq`, `Poly.pairs`, `Poly.tetra_halves`, `Poly.tetra_neg`, `Poly.flip3`, `Poly.odd3`, `Poly.tetra_classes`, `Poly.tetra_dual`, `Poly.tetra_within_means`, `Poly.tetra_across_means` | Exact | N | Reading approved by the author 2026-12-22. The cube's vertices split by parity into two regular tetrahedra T and −T (edge² 8), the classes with an odd and an even number of inhabited axes; flipping every axis, which is negation, exchanges them; the faces of T have normals −T (T's dual is −T); the edge midpoints of T (and of −T) are exactly ±e₁, ±e₂, ±e₃, the octahedron (means within); every cube edge joins T to −T and their midpoints are exactly the cuboctahedron (means across). Finite checks over core `Int`, as elsewhere in module 56. |

## 57 — The integral mediators are the vertices of the octahedron (title approved by the author 2026-12-22)

Added 2026-12-22 (the author: "classify the integral mediators over the project's integers"). The
integers are module 20's (weights up to `Isometric`), with no bound on the components; the
quaternions are module 39's `Quad` with Hamilton's product. Integral means components in the
integers (Lipschitz quaternions); the Hurwitz order (all components in `ℤ` or all in `ℤ + ½`) is module
65's; it adds no mediator, since a half-integral element has real part in `ℤ + ½`, never `0` (a remark, not
formalized). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The integers are a commutative ring (for the normalizer) | `zcring` | Exact (tool) | N | From the pointwise laws of module 20. |
| Every integer is a natural or its negative, with magnitudes multiplying | `IsPM`, `isPM_def`, `exists_isPM`, `zmul_self_of_isPM`, `isPM_zmul`, `isPM_double`, `eqv_zero_of_isPM_zero`, `isPM_zero_of_eqv_zero` | Exact | N | `IsPM x n`: `x = n` or `x = −n`; squares are squares of magnitudes; an integer is `0` iff its magnitude is. |
| The arithmetic in the naturals | `eq_zero_of_add_self`, `eq_zero_or_one_of_sq_le_one`, `three_sq_eq_one`, `mediator_nat` | Exact | N | Three squares summing to `1` are `1, 0, 0` in some order; `a² + 1 = b² + c² + d²` with `ab = ac = ad = 0` forces `a = 0`. (Core's `Nat.succ_ne_zero` carries `propext`; `Nat.noConfusion` is used.) |
| **Integer vectors of length `1` are `±e₁, ±e₂, ±e₃`** | `sq_sum_eqv_one_iff` | Exact | N | `b² + c² + d² = 1` iff one component is `±1` and the others `0`: the octahedron of module 56 (`Poly.oct_eq`), with no box restriction. |
| Integral quaternions | `ZQuat`, `ZQuat.Eqv`, `ZQuat.eqv_def`, `ZQuat.one`, `ZQuat.i`, `ZQuat.j`, `ZQuat.k`, `ZQuat.neg`, `ZQuat.mul`, `ZQuat.eqv_refl`, `ZQuat.eqv_symm`, `ZQuat.eqv_trans`, `ZQuat.mul_congr`, `ZQuat.IsAxisUnit`, `ZQuat.isAxisUnit_def` | Exact (definition) | N | `a + bi + cj + dk` with integer components, componentwise equality; `IsAxisUnit q`: `q` is one of `±i, ±j, ±k`. |
| The six axis units square to `−1` | `ZQuat.i_mul_i`, `ZQuat.neg_i_mul_neg_i`, `ZQuat.j_mul_j`, `ZQuat.neg_j_mul_neg_j`, `ZQuat.k_mul_k`, `ZQuat.neg_k_mul_neg_k` | Exact | N | By computation. |
| **The integral mediators are exactly `±i, ±j, ±k`** | `ZQuat.mul_self_eqv_neg_one_iff`, `ZQuat.mul_self_components`, `ZQuat.real_part_move`, `ZQuat.axis_of_isPM` | Exact | N | `q² = −1` iff `IsAxisUnit q`. From `q² = (a² − b² − c² − d²) + 2a(bi + cj + dk)`: `ab = ac = ad = 0` and `a² + 1 = b² + c² + d²`, so `a = 0` and `b² + c² + d² = 1`. |
| The integers sit in the reals as a ring, faithfully | `intR_eqv_iff`, `intR_zadd`, `intR_zmul`, `intR_zneg`, `intR_zero`, `intR_one` | Exact | N | `Circle.intR` (module 50) respects and reflects equality, and respects sums, products, negation, `0`, `1`. |
| Integral quaternions sit in the real quaternions | `ZQuat.toQuat`, `ZQuat.toQuat_def`, `ZQuat.toQuat_eqv_iff`, `ZQuat.toQuat_mul`, `ZQuat.toQuat_neg_one` | Exact | N | Componentwise `Circle.intR`; respects and reflects equality, turns products into products. |
| **The integer points of the mediator sphere of `ℍ` are `±i, ±j, ±k`** | `ZQuat.toQuat_mul_self_eqv_neg_one_iff`, `ZQuat.unitImag_toQuat_iff`, `Quat.mul_self_eqv_neg_one_iff` (45) | Exact | N | A real quaternion with integer components squares to `−1` (equivalently, is a unit imaginary quaternion, module 45) iff it is one of the six. |

## Decisions 2026-12-22: the weld on the circle, the jitterbug

Agreed with the author 2026-12-22, together with the titles of 52, 55, 56, 57 and 58; formalized
since, as each row says.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **The phase circle carries the weld to the exchange** (module 53) | `Circle.weld_to_exchange`, `Circle.oneSub`, `Circle.oneSub_def`, `Circle.oneSub_congr`, `Circle.oneSub_zero`, `Circle.oneSub_one`, `Circle.oneSub_oneSub`, `Circle.halfR_add_halfR`, `Circle.oneSub_fixed_iff`, `Circle.halfR_eqv_dyad`, `Circle.cexpR_halfR`, `Circle.neg_one_mul`, `Circle.halfTurn_eqv_neg`, `Circle.halfTurn_halfTurn`, `Circle.eqv_zero_of_neg_eqv`, `Circle.halfTurn_no_fixed`, `Circle.cexpR_neg_quarter`, `Circle.cexpR_quarter`, `Circle.mul_self_eqv_cexpR_halfR_iff`, `Circle.rotation_sqrt_halfTurn_iff`, `Cpx.mul_self_eqv_neg_one_iff` | Exact | N | Wording approved by the author 2026-12-22: "½, the fixed point of exchanging the two ends of a turn (θ ↦ 1 − θ), goes to e(½) = −1, the half turn, which fixes no point of the circle and whose only square roots are the quarter turns ±i (the mediators)." Proved 2026-12-22: `θ ↦ 1 − θ` exchanges `0` and `1`, is an involution, and fixes exactly `½`; `e(½) = −1`; multiplying by it is negation, an involution with no fixed point on the circle; `w² = e(½)` iff `w = e(¼) = i` or `w = e(−¼) = −i`, and turning twice by `w` is the half turn iff `w` is one of these. "Square roots" is read among the turns (multiplication by a complex number), as in the wording; arbitrary maps of the circle that square to the half turn need not be turns. It replaces "the weld is the half turn", which conflated the weld (module 19: the exchange's fixed point) with the exchange itself. |
| **The jitterbug** (module 58) | see table 58 below | Exact (definition approved) | — | Formalized 2026-12-22; see table 58. |
| Minimal geometry that collapses onto itself | `Jitter.coincide_end`, `Jitter.end_b`, `Jitter.end_a`, `Jitter.octa_moment` | Exact | N | Reading approved by the author 2026-12-22: the octahedral end of the jitterbug, the isometric collapse of module 19 (a weight at 0, the only fixed point of negation; the refinement register), in the reinforcing mode of module 06 (two sign choices land on one point). Formalized 2026-12-22: the points coincide in pairs exactly at the ends (table 58). |
| **The polyhedral reading** | `Poly.outward_order_is_cube`, `Poly.tetra_classes`, `Poly.tetra_dual`, `Poly.tetra_within_means`, `Jitter.cubo_moment`, `Jitter.real_radius_eq_edge_iff`, `Hurwitz.double_cover`, `Hurwitz.tet_rotation_iff`, `Hurwitz.units_two_to_one` | Exact | N | Approved by the author 2026-12-22 and formalized the same day: the cube is the outward order (56), holding both tetrahedra (its parity halves); its axis-wise negation exchanges T and −T, the tetrahedron's self-duality (56); their mean is the octahedron (the mediators, the isometric collapse; 56, 58); the jitterbug's weld is the cuboctahedron (the radial collapse, 58); the 24 Hurwitz units act as the rotations of the tetrahedron, two units for each rotation (60 over the rationals; 68 over the reals). |
| **The tetrahedron mediates between the cube and the octahedron** | `Polar.polar_exchange` (table 59) | Exact | N | The author's presentation, 2026-12-22, with the scope the lattice of the four solids O, T, −T, C (the author's choice). "Mediator = fixed point of an exchange" is already a reading of the substrate, not a new definition; its instances: `Distinction.not_true_iff`, `Distinction.not_false_iff`, `not_iff_not_self` (negation swaps False and True and fixes no proposition); `Circle.oneSub_zero`, `Circle.oneSub_one`, `Circle.oneSub_fixed_iff` (θ ↦ 1 − θ swaps 0 and 1 and fixes exactly ½, the weld); `SFrac.isoSwap_fixed_iff` (module 30: the swap of a pair fixes exactly its means); `Polar.pol_oct`, `Polar.pol_cube`, `Polar.pol_tet`, `Polar.pol_tetNeg` (the exchange swaps the octahedron and the cube and fixes each tetrahedron). |

Withdrawn by the author 2026-12-22: the outline's role "rhombic dodecahedron as refinement order".
It does not follow from first principles: on three covers the refinement order (module 19) is the
product order on the naturals, which identifies nothing and whose steps form the cubic lattice.
The rhombic dodecahedron itself stays (module 56: defined from integer points, dual to the
cuboctahedron).

## 58 — The vector equilibrium is the weld of the jitterbug (title approved by the author 2026-12-22)

The jitterbug is the Eisenstein flex (definition approved by the author 2026-12-22): the twelve
points (0, ±a, ±b) and their cyclic permutations, for weights a, b ≥ 0 with a² − ab + b² = 1. The
geometry is proved over every commutative ring up to a relation; the particular moments are
computed where equality is decided (module 20's integers, `ℚ(√5)` of module 31). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The configuration | `Jitter.Axis`, `Jitter.Lbl`, `Jitter.sg`, `Jitter.pt`, `Jitter.d2`, `Jitter.nf`, `Jitter.nf_def`, `Jitter.edge2`, `Jitter.rad2`, `Jitter.origin`, `Jitter.tri`, `Jitter.Flex`, `Jitter.flex_def`, `Jitter.PEqv`, `Jitter.pEqv_def` | Exact (definition) | N | Twelve labelled points (the axis carrying 0, the signs of a and b); eight triangles indexed by `Bool³`, the classes of the outward order on three covers (`Poly.classes`, module 56). |
| **Eight rigid triangles** along the whole flex | `Jitter.tri_rigid`, `Jitter.flex_rigid` | Exact | N | Every side of every triangle has length² 2(a² − ab + b²) in any commutative ring, hence 2 on the flex. |
| Each of the twelve labelled points lies in exactly two triangles | `Jitter.axB`, `Jitter.boolB`, `Jitter.lblB`, `Jitter.labels`, `Jitter.labels_length`, `Jitter.inTri`, `Jitter.two_triangles`, `Jitter.four_at_end` | Exact | N | A finite computation over the labels. At the ends the labels merge in pairs and each point lies in four. |
| The exchange of the weights is a mirror and keeps the flex | `Jitter.mirror`, `Jitter.swapL`, `Jitter.mirror_pt`, `Jitter.d2_mirror`, `Jitter.nf_comm`, `Jitter.flex_swap`, `Jitter.swap_fixed_iff` | Exact | N | Swapping a and b reflects the configuration in the plane y = z (exactly, by `rfl`), an isometry; the norm form is symmetric; the exchange fixes exactly a = b. |
| **The weld is the vector equilibrium** | `Jitter.radius`, `Jitter.edge_sub_radius`, `Jitter.weld_radius_eq_edge`, `Jitter.real_radius_eq_edge_iff` | Exact | N | Every point lies at length² a² + b²; edge² − radius² = (a − b)²; at a = b radius = edge (any ring); on the reals radius = edge iff a = b (`Quat.eqv_zero_of_mul_self`, module 45). |
| The ends: points coincide in pairs | `Jitter.sg_zero`, `Jitter.end_b`, `Jitter.end_a` | Exact | N | At b = 0 the two signs of b give the same point (and at a = 0 those of a): each pair differs by the sign of the vanishing weight. |
| **Only the ends collapse** (the minimal geometry that collapses onto itself) | `Jitter.zero_sg`, `Jitter.sg_zero'`, `Jitter.sg_true_false`, `Jitter.sg_false_true`, `Jitter.coincide_end`, `Jitter.flex_not_both` | Exact | N | On the reals, two distinct points coincide only if a weight is 0 (a coordinate 0 against ±u, or u against −u, forces u = 0: `Circle.eqv_zero_of_neg_eqv`, 0 the only real fixed by negation); on the flex the weights are never both 0. With `Jitter.end_a` and `Jitter.end_b`: the points coincide in pairs exactly at the ends. Reading approved by the author 2026-12-22: the isometric collapse, in the reinforcing mode. |
| **The weld moment (1, 1) is the cuboctahedron** | `Jitter.zB`, `Jitter.pzB`, `Jitter.multZ`, `Jitter.nbrZ`, `Jitter.cubo_moment`, `Jitter.toI`, `Jitter.toP`, `Jitter.moments_poly`, `Jitter.moments_flex`, `Jitter.real_cubo` | Exact | N | Over module 20's integers: twelve distinct points, each at length² 2, each with four neighbours at distance² 2, 24 edges. The points are exactly module 56's figure, and the moment lies on the real flex. The counts are over the integers here and carried to the reals in module 69. |
| **The end moment (1, 0) is the octahedron** | `Jitter.octa_moment`, `Jitter.toI`, `Jitter.toP`, `Jitter.moments_poly`, `Jitter.moments_flex`, `Jitter.real_octa` | Exact | N | The twelve points fall in pairs onto six, each at length² 1 (the axis units ±e₁, ±e₂, ±e₃, the mediators of 55–57). The points are exactly module 56's figure, and the moment lies on the real flex. The counts are over the integers here and carried to the reals in module 69. |
| **The golden moment is the icosahedron** | `Jitter.qB`, `Jitter.q5B`, `Jitter.pq5B`, `Jitter.four`, `Jitter.adjQ`, `Jitter.multQ`, `Jitter.degQ`, `Jitter.triQ`, `Jitter.icosa_moment`, `Jitter.icosa_moment_swap`, `Jitter.real_icosa` | Exact | N | Over `ℚ(√5)` at (1, φ): a² − ab + b² = 2, twelve distinct points, five neighbours at distance² 4 at each, 30 edges, 20 triangles (120 ordered triples); the mirror pair (φ, 1) likewise (twelve points, five neighbours, twenty triangles). The real flex point with ratio 1 : φ is (1, φ)/√2; the counts there are module 69's. |

## 59 — The tetrahedron is the fixed point of the exchange between the cube and the octahedron (title approved by the author 2026-12-22)

Added 2026-12-22 (the author's presentation; scope the lattice of the four solids). Solids are
predicates on ℝ³ given by inequalities ⟨n, x⟩ ≤ 1. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Space, the vertices, the four solids, the exchange | `Polar.V3`, `Polar.B3`, `Polar.sg`, `Polar.dot`, `Polar.vert`, `Polar.ax`, `Polar.axv`, `Polar.negv`, `Polar.VEqv`, `Polar.InOct`, `Polar.InCube`, `Polar.InTet`, `Polar.InTetNeg`, `Polar.Pol`, `Polar.inOct_def`, `Polar.inCube_def`, `Polar.inTet_def`, `Polar.inTetNeg_def`, `Polar.pol_def` | Exact (definition) | N | The octahedron: normals (±1, ±1, ±1); the cube: normals ±eᵢ; T: normals the vertices of −T; −T: normals the vertices of T. `Pol S`: the y with ⟨x, y⟩ ≥ −1 for all x ∈ S (the polar, negated). |
| The exchange reverses inclusion | `Polar.pol_antitone` | Exact | N | Like negation, which reverses implication (module 07). |
| **A convex combination satisfies every inequality its vertices satisfy** | `Polar.wsum`, `Polar.vsum`, `Polar.Hull`, `Polar.hull_def`, `Polar.comb_le`, `Polar.hull_le`, `Polar.pol_of_hull` | Exact | N | By induction on the list of vertices. |
| Tools | `Polar.nonNeg_numeral`, `Polar.le_one_of_eqv`, `Polar.ge_neg_one_of_le`, `Polar.le_one_of_ge_neg_one`, `Polar.sg_not`, `Polar.dot_congr_right`, `Polar.dot_flip`, `Polar.dot_ax_flip`, `Polar.dot_negv`, `Polar.dot_comm`, `Polar.dot_negv_vert`, `Polar.dot_negv_ax`, `Polar.eq3`, `Polar.eq3_false_of_odd`, `Polar.eq3_false_of_odd'`, `Polar.odd3_flip3`, `Polar.odd3_flip3_of_true`, `Polar.odd3_flip3_of_false`, `Polar.band_true`, `Polar.all_mem`, `Polar.not_true_eq`, `Polar.twoh_mul`, `Polar.cIdx`, `Polar.tIdx`, `Polar.tnIdx`, `Polar.oIdx`, `Polar.tIdx_odd`, `Polar.tnIdx_even` | Exact (lemmas) | N |  |
| The vertices satisfy the inequalities | `Polar.vert_dot_le`, `Polar.ax_vert_le`, `Polar.vert_ax_le` | Exact | N | Finite checks (152 certificates, generated). |
| **Each solid is the convex hull of its vertices** | `Polar.fac`, `Polar.cubeW`, `Polar.fac_nonneg`, `Polar.cube_side_x`, `Polar.cube_side_y`, `Polar.cube_side_z`, `Polar.cube_wsum`, `Polar.cube_v1`, `Polar.cube_v2`, `Polar.cube_v3`, `Polar.inCube_iff_hull`, `Polar.tetW`, `Polar.tet_side`, `Polar.tet_wsum`, `Polar.tet_v1`, `Polar.tet_v2`, `Polar.tet_v3`, `Polar.tetn_wsum`, `Polar.tetn_v1`, `Polar.tetn_v2`, `Polar.tetn_v3`, `Polar.inTet_iff_hull`, `Polar.inTetNeg_iff_hull`, `Polar.absR`, `Polar.le_absR`, `Polar.neg_le_absR`, `Polar.absR_le`, `Polar.slack`, `Polar.stepA`, `Polar.stepB`, `Polar.stepC`, `Polar.slack_nonneg`, `Polar.octW`, `Polar.pos_part`, `Polar.neg_part`, `Polar.octW_nonneg`, `Polar.oct_wsum`, `Polar.oct_v1`, `Polar.oct_v2`, `Polar.oct_v3`, `Polar.inOct_iff_hull` | Exact | N | Explicit weights: products of (1 ± xᵢ)/2 (cube), (1 + ⟨v, x⟩)/4 (tetrahedra), positive and negative parts (|xᵢ| ± xᵢ)/2 with |u| = √(u²) through module 48's modulus (octahedron; `Polar.slack_nonneg`: in the octahedron |x₁| + |x₂| + |x₃| ≤ 1). |
| **The lattice of the four solids** | `Polar.inOct_iff`, `Polar.inTet_inCube`, `Polar.inTetNeg_inCube`, `Polar.not_three_le_one`, `Polar.not_three_le_one'`, `Polar.tet_not_sub`, `Polar.tetNeg_not_sub` | Exact | N | O = T ∩ (−T); T and −T lie in C, which is the convex hull of their eight vertices (`Polar.inCube_iff_hull`); neither tetrahedron lies in the other. |
| **The exchange swaps the octahedron and the cube and fixes each tetrahedron** | `Polar.pol_oct`, `Polar.pol_cube`, `Polar.pol_tet`, `Polar.pol_tetNeg`, `Polar.polar_exchange` | Exact | N | Pointwise on ℝ³. `Polar.Pol` reverses inclusion and fixes two incomparable solids; uniqueness of fixed points of order-reversing maps (module 30, `fixed_unique_of_antitone`) needs a linear order and has no counterpart here. Within the scope chosen by the author (the four solids); the round ball, also fixed, is outside it. |

## 60 — The Hurwitz units turn the tetrahedron (title approved by the author 2026-12-22)

Added 2026-12-22 (reading approved by the author the same day). Quaternions with rational
components, where equality is decided; every statement is a finite computation by `rfl`. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Rational quaternions, the Hurwitz units, the tetrahedron | `Hurwitz.QQ`, `Hurwitz.mul`, `Hurwitz.neg`, `Hurwitz.conj`, `Hurwitz.nsq`, `Hurwitz.rot`, `Hurwitz.rot_def`, `Hurwitz.qeq`, `Hurwitz.memQ`, `Hurwitz.sgq`, `Hurwitz.lip`, `Hurwitz.halves`, `Hurwitz.units`, `Hurwitz.tet` | Exact (definition) | N | `Hurwitz.lip`: ±1, ±i, ±j, ±k (±1 and the integral mediators of 57); `Hurwitz.halves`: (±1 ± i ± j ± k)/2; `Hurwitz.tet`: module 56's T as pure quaternions. |
| **The units are a group of 24** | `Hurwitz.units_group`, `Hurwitz.oneQ`, `Hurwitz.units_inverse` | Exact | N | Distinct, of norm 1, closed under multiplication, with 1 and with inverses (the conjugates). Associativity is that of Hamilton's product and is not restated over ℚ. |
| **They turn the tetrahedron onto itself**, q and −q alike | `Hurwitz.rot_tet`, `Hurwitz.rot_neg`, `Hurwitz.rot_tet_onto`, `Hurwitz.sgnQ`, `Hurwitz.tet_tetra` | Exact | N | v ↦ q v q̄. The four vertices are module 56's. |
| **The double cover onto the tetrahedron's rotations** | `Hurwitz.idxIn`, `Hurwitz.perm`, `Hurwitz.natListEq`, `Hurwitz.inv`, `Hurwitz.evenP`, `Hurwitz.fixCount`, `Hurwitz.inserts`, `Hurwitz.perms`, `Hurwitz.perms_four`, `Hurwitz.double_cover`, `Hurwitz.tet_rotation_iff`, `Hurwitz.units_two_to_one`, `Vec3.rot_mul` | Exact | N | Each induced permutation of the four vertices comes from exactly two units; the induced permutations are exactly the twelve even permutations. That these are exactly the rotations of the tetrahedron, over the reals, is module 68; products go to composites (`Vec3.rot_mul`, 55). |
| ±1 act as the identity, ±i, ±j, ±k as the half turns, the sixteen others as thirds of a turn | `Hurwitz.lip_halves`, `Hurwitz.atP`, `Hurwitz.compP`, `Hurwitz.imagU`, `Hurwitz.turn_orders` | Exact | N | By the orders of the permutations and `q² = −1`, `q³ = ±1`. ±1 fix every vertex; ±i, ±j, ±k move every vertex; each half-integral unit fixes exactly one vertex. |

## Sums of squares (decided by the author 2026-12-22; to formalize)

Number theory with the geometry in hand. Routes and scope chosen by the author 2026-12-22: both
routes for two squares, both for four squares, and the full characterization of sums of two squares.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **Every prime p ≡ 1 mod 4 is a sum of two squares, by Zagier's exchange** | `Squares.two_squares_of_prime` (table 61) | Exact | N | Formalized 2026-12-22 (module 61): an involution of the solutions of x² + 4yz = p with exactly one fixed point, (1, 1, k), makes their number odd, so the exchange of y and z has a fixed point, p = x² + (2y)². Stated for p = 4k + 1 prime. |
| **…and through the Gaussian integers** | `Gauss.two_squares_gauss`, `Squares.minus_one_square`, `Squares.wilson` (tables 62, 63) | Exact | N | Formalized 2026-12-22: Wilson's theorem by pairing units with inverses; −1 is the square of (2k)! modulo p = 4k + 1; Euclidean division in ℤ[i] by rounding; a Bézout common divisor of p and x + i has norm p. |
| **No n ≡ 3 mod 4 is a sum of two squares** | `Squares.not_sum_two_sq`, `Squares.sq_mod_four` | Exact | N | Module 61: a square is 4m or 4m + 1. Stated as a² + b² ≠ 4k + 3. |
| **n is a sum of two squares iff every prime ≡ 3 mod 4 divides it to an even power** | `TwoSq.two_squares_iff`, `TwoSq.two_squares_iff_count` (table 66) | Exact | N | Formalized 2026-12-22 (module 66), for n > 0; 0 = 0² + 0². |
| **Every natural is a sum of four squares, by the four-square identity and descent** | `Four.four_squares` (table 64) | Exact | N | Formalized 2026-12-22 (module 64): Euler's identity over module 20's integers, x² + y² + 1 = m p by pigeonhole on residue lists, halving even multiples by parity pairs, reducing odd multiples by rounding; then factorization into primes. |
| **…and through the Hurwitz integers** | `Hur.four_squares_hur`, `Hur.div_right`, `Hur.gcd_right` (table 65) | Exact | N | Formalized 2026-12-22 (module 65): Euclidean division on the right in the Hurwitz order over module 20's integers, a common right divisor with Bézout's coefficients. |

## 61 — An exchange with one fixed point makes a prime a sum of two squares (title approved by the author 2026-12-22)

Added 2026-12-22 (route chosen by the author: Zagier's exchange). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **Polynomial identities in the naturals, through the integers** | `Squares.natEval`, `Squares.NegFree`, `Squares.band_true`, `Squares.eval_zofNat`, `Squares.nat_eq_of_check`, `Squares.nenv` | Exact (tool) | N | A negation-free identity is checked by the normalizer in module 20's integers (`zcring`, 57) and carried back along `zofNat` (faithful, additive, multiplicative). Used for polynomial identities where `omega` or axiom-carrying `Nat` lemmas would otherwise serve; it does not treat inequalities or hypotheses. |
| Arithmetic and lists, without axioms | `Squares.beq_self`, `Squares.add_sub_left'`, `Squares.ble_false_of_lt`, `Squares.le_of_ble_false`, `Squares.add_right_cancel'`, `Squares.le_mul_self_of_pos`, `Squares.mem_cons_iff`, `Squares.not_mem_nil`, `Squares.Nodup`, `Squares.nodup_cons`, `Squares.rem`, `Squares.ne_of_beq_false`, `Squares.length_rem`, `Squares.mem_of_mem_rem`, `Squares.ne_of_mem_rem`, `Squares.mem_rem_of`, `Squares.nodup_rem`, `Squares.bindL`, `Squares.mem_append'`, `Squares.nodup_append`, `Squares.mem_bindL`, `Squares.nodup_bindL`, `Squares.filterL`, `Squares.mem_filterL`, `Squares.nodup_filterL`, `Squares.rng`, `Squares.mem_rng`, `Squares.nodup_rng`, `Squares.single_eq`, `Squares.one_le_four`, `Squares.pos_of_le`, `Squares.prime_not_sq` | Exact (lemmas) | N | Core's `Nat.beq_refl`, `Nat.add_sub_cancel`, `List.mem_append` and others carry `propext`. |
| **Involutions keep parity** | `Squares.fixN`, `Squares.oddB`, `Squares.not_not_b`, `Squares.fixN_rem`, `Squares.involution_parity`, `Squares.exists_fixed`, `Squares.fixN_one` | Exact | N | On a finite list without duplicates closed under an involution, the length and the number of fixed points have the same parity; a positive number of fixed points gives one; exactly one when exactly one point is fixed. |
| The solutions of x² + 4yz = p | `Squares.T`, `Squares.teq`, `Squares.teq_iff`, `Squares.box`, `Squares.mem_box`, `Squares.nodup_box`, `Squares.Good`, `Squares.good_def`, `Squares.sols`, `Squares.mem_sols`, `Squares.nodup_sols` | Exact (definition) | N | Positive solutions, as a list without duplicates. |
| **Zagier's exchange is an involution of the solutions with exactly one fixed point** | `Squares.zag3`, `Squares.zag`, `Squares.zag_def`, `Squares.zag3_b1`, `Squares.zag3_b2`, `Squares.zag3_b3`, `Squares.zag_good`, `Squares.zag_one`, `Squares.zag_fixed`, `Squares.one_good`, `Squares.zag_fixed_iff` | Exact | N | For p prime; the fixed point is (1, 1, k) for p = 4k + 1. The boundary cases x + z = y and x = 2y would make p a square or even, so they do not occur. |
| **Every prime p = 4k + 1 is a sum of two squares** | `Squares.sw`, `Squares.sw_good`, `Squares.two_squares_of_prime` | Exact | N | The swap of y and z is a second exchange; it has a fixed point because the number of solutions is odd. |
| **No number 4k + 3 is a sum of two squares** | `Squares.even_or_odd`, `Squares.sq_mod_four`, `Squares.four_ne`, `Squares.not_sum_two_sq` | Exact | N |  |

## 62 — Pairing each unit with its inverse makes minus one a square (title approved by the author 2026-12-22)

Added 2026-12-22 (the Gaussian route, chosen by the author). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Congruences in the naturals | `Squares.Cong`, `Squares.cong_def`, `Squares.cong_refl`, `Squares.cong_symm`, `Squares.cong_of_eq`, `Squares.cong_trans`, `Squares.cong_add`, `Squares.cong_mul`, `Squares.cong_add_left_cancel`, `Squares.eq_of_cong_lt`, `Squares.dvd_of_cong_zero`, `Squares.cong_zero_of_dvd` | Exact | N | a ≡ b (mod p) as a + p m = b + p n; the longer rearrangements by module 61's normalizer. |
| Residues; multiplying by a unit is injective modulo a prime | `Squares.prime_pos`, `Squares.res`, `Squares.res_lt`, `Squares.cong_res`, `Squares.not_dvd_of_pos_lt`, `Squares.mul_inj` | Exact | N | Residues from module 22's computed division; injectivity by Euclid's lemma (module 23). |
| Injective on a finite list is onto | `Squares.natbeq_iff`, `Squares.mapL`, `Squares.length_mapL`, `Squares.mem_mapL`, `Squares.mapL_mem`, `Squares.nodup_mapL`, `Squares.contains_of_length`, `Squares.inj_onto` | Exact | N | A list without duplicates inside another at least as long contains it. `Squares.contains_of_length`: a list without duplicates inside another one without duplicates, and at least as long, contains it. |
| **Inverses modulo a prime: exist, unique, an involution; only 1 and p − 1 are their own** | `Squares.findN`, `Squares.findN_spec`, `Squares.invm`, `Squares.lt_of_mem_rng_pred`, `Squares.mem_rng_pred`, `Squares.invm_spec`, `Squares.invm_unique`, `Squares.invm_invm`, `Squares.self_inverse`, `Squares.self_inverse_conv`, `Squares.self_inverse_iff` | Exact | N | The inverse is found among 1, …, p − 1. |
| **Wilson's theorem** | `Squares.prodL_rem`, `Squares.prodL_rng`, `Squares.prod_pairs`, `Squares.wilson`, `Squares.wilson_all` | Exact | N | (p − 1)! ≡ p − 1 for every prime p (`Squares.wilson` for p ≥ 3), by pairing each unit with its inverse. |
| **−1 is a square modulo a prime 4k + 1** | `Squares.Hp`, `Squares.fact_split`, `Squares.Hp_pairs`, `Squares.minus_one_square` | Exact | N | p divides ((2k)!)² + 1, by pairing a with p − a. |

## 63 — The doubled register's integers split a prime into two squares (title approved by the author 2026-12-22)

Added 2026-12-22. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The Gaussian integers, a commutative ring | `Gauss.G`, `Gauss.Eqv`, `Gauss.eqv_def`, `Gauss.zero`, `Gauss.one`, `Gauss.add`, `Gauss.neg`, `Gauss.mul`, `Gauss.conj`, `Gauss.ofZ`, `Gauss.eqv_refl`, `Gauss.eqv_symm`, `Gauss.eqv_trans`, `Gauss.add_congr`, `Gauss.neg_congr`, `Gauss.mul_congr`, `Gauss.conj_congr`, `Gauss.eqv_of_check`, `Gauss.gcring`, `Gauss.Dvd`, `Gauss.dvd_def` | Exact (definition) | N | Pairs of module 20's integers; a normalizer instance. |
| **The norm is multiplicative; only 0 has norm 0** | `Gauss.mag`, `Gauss.isPM_mag`, `Gauss.nrmZ`, `Gauss.nrm`, `Gauss.nrm_def`, `Gauss.nrmZ_eqv`, `Gauss.nrmZ_congr`, `Gauss.nrm_congr`, `Gauss.nrmZ_mul`, `Gauss.nrm_mul`, `Gauss.nrm_conj`, `Gauss.mul_conj`, `Gauss.sq_eq_zero`, `Gauss.eqv_zero_of_nrm` | Exact | N | N(a + bi) = a² + b² as a natural, through computed magnitudes. |
| **Euclidean division** | `Gauss.zofNat_lin`, `Gauss.zofNat_lin'`, `Gauss.round`, `Gauss.le_of_mul_le_mul_right'`, `Gauss.div_exists`, `Gauss.div_half` | Exact | N | Rounding each coordinate of z w̄ to the nearest multiple of N(w); for w ≠ 0 the remainder has norm at most N(w)/2. |
| **A common divisor with Bézout's coefficients** | `Gauss.gcd_base`, `Gauss.gcd_exists` | Exact | N | By the Euclidean algorithm, as strong induction on the norm. |
| **Every prime p = 4k + 1 is a sum of two squares, through the Gaussian integers** | `Gauss.divisors_sq`, `Gauss.not_pm_one`, `Gauss.two_squares_of_dvd`, `Gauss.two_squares_gauss` | Exact | N | The common divisor of p and x + i (x = (2k)!) has norm dividing p²; norm 1 or p² would make p divide ±1. |

## 64 — Four squares reach every number (title approved by the author 2026-12-23)

Added 2026-12-22 (route chosen by the author: the four-square identity and descent). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Sums of four squares | `Four.sq4`, `Four.Rep4`, `Four.rep4_def`, `Four.rep4_zero`, `Four.rep4_one`, `Four.rep4_two`, `Four.nat_of_rep4`, `Four.rep4_of_nat`, `Four.sq4_congr`, `Four.sq4_pm` | Exact (definition) | N | Over module 20's integers, with the passage to naturals by magnitudes. |
| **Euler's four-square identity; from the primes to every natural** | `Four.rep4_mul`, `Four.rep4_prodL`, `Four.rep4_of_primes`, `Four.euler_identity` | Exact | N | The identity is the multiplicativity of the quaternion norm written out in components; products of sums of four squares follow. With module 23's factorization into primes. |
| **x² + y² + 1 = m p with 1 ≤ m < p, for an odd prime p** | `Four.r0`, `Four.mem_r0`, `Four.nodup_r0`, `Four.length_r0`, `Four.length_le_of_sub`, `Four.any_true`, `Four.any_of_mem`, `Four.length_append'`, `Four.sq_res_inj`, `Four.sub_inj`, `Four.sum_sq_add_one` | Exact | N | The h + 1 squares modulo p = 2h + 1 are distinct, and so are the h + 1 values −1 − y²; a pigeonhole on lists without duplicates. |
| **The descent** | `Four.two_ne_odd`, `Four.pair_half`, `Four.halve`, `Four.le_of_two_mul_le_odd`, `Four.mul_self_zero`, `Four.sq_zero_of_sum`, `Four.odd_step`, `Four.descent` | Exact | N | Even multiples halve by pairing entries of equal parity (16 parity cases, generated); odd multiples reduce modulo m and divide by m² through Euler's identity, leaving 1 ≤ r < m. |
| **Every prime, and every natural, is a sum of four squares** | `Four.rep4_prime`, `Four.four_squares` | Exact | N | Lagrange's theorem. |

## 65 — Division needs the halfway points (title approved by the author 2026-12-23)

Added 2026-12-22 (route chosen by the author: the Hurwitz integers). No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The Hurwitz integers | `Hur.H`, `Hur.HEqv`, `Hur.hEqv_def`, `Hur.heqv_refl`, `Hur.heqv_symm`, `Hur.heqv_trans`, `Hur.evalQ`, `Hur.eqv4_of_check`, `Hur.MULQ`, `Hur.ADDQ`, `Hur.NEGQ`, `Hur.CONJQ`, `Hur.OFZQ`, `Hur.LIPQ`, `Hur.SMULQ`, `Hur.NORME`, `Hur.D1E`, `Hur.D2E`, `Hur.D3E`, `Hur.mul`, `Hur.mul_def`, `Hur.add`, `Hur.neg`, `Hur.conj`, `Hur.ofZ`, `Hur.lip`, `Hur.smulH`, `Hur.zero`, `Hur.D0`, `Hur.D1`, `Hur.D2`, `Hur.D3` | Exact (definition) | N | a ω + b i + c j + d k with ω = (1 + i + j + k)/2, over module 20's integers; operations are evaluations of fixed expressions, so noncommutative laws are componentwise normalizer checks. |
| The product is the quaternion product | `Hur.two_D0_mul`, `Hur.two_D1_mul`, `Hur.two_D2_mul`, `Hur.two_D3_mul`, `Hur.D_inj`, `Hur.two_b`, `Hur.two_c`, `Hur.two_d`, `Hur.zcancel`, `Hur.cancel2` | Exact | N | Hamilton's formulas in the doubled standard coordinates, which determine the element. The link to module 60's 24 units (over ℚ) is not formalized. |
| The ring laws used below | `Hur.eval_congr`, `Hur.env8_congr`, `Hur.env4_congr`, `Hur.env1_congr`, `Hur.evalQ_congr`, `Hur.mul_congr`, `Hur.add_congr`, `Hur.neg_congr`, `Hur.conj_congr`, `Hur.ofZ_congr`, `Hur.mul_assoc`, `Hur.mul_add`, `Hur.add_mul`, `Hur.mul_neg`, `Hur.neg_mul`, `Hur.one_mul`, `Hur.mul_one`, `Hur.zero_mul`, `Hur.add_zero`, `Hur.add_neg_self`, `Hur.mul_smul`, `Hur.ofZ_mul`, `Hur.mul_ofZ`, `Hur.ofZ_zmul`, `Hur.smulH_a`, `Hur.smulH_b`, `Hur.smulH_c`, `Hur.smulH_d`, `Hur.smulH_cancel`, `Hur.div_split`, `Hur.gcd_base_comb`, `Hur.rem_eq`, `Hur.swap_atoms` | Exact (lemmas) | N | The laws used below; the ring is not packaged as a `Ring.NCRing` instance. |
| **The norm is multiplicative; only 0 has norm 0** | `Hur.normZ`, `Hur.normZ_congr`, `Hur.normZ_mul`, `Hur.normZ_conj`, `Hur.normZ_ofZ`, `Hur.normZ_alpha`, `Hur.four_normZ`, `Hur.conj_mul_self`, `Hur.mul_conj_self`, `Hur.nrm`, `Hur.nrm_def`, `Hur.four_normZ_pm`, `Hur.normZ_eqv`, `Hur.four_nrm`, `Hur.four_nrm_of`, `Hur.nrm_congr`, `Hur.nrm_mul`, `Hur.nrm_conj`, `Hur.nrm_zero`, `Hur.nrm_zero_eqv` | Exact | N | The norm is a natural; four times it is the sum of the squares of the doubled coordinates. |
| **Euclidean division on the right** | `Hur.D1_congr`, `Hur.D2_congr`, `Hur.D3_congr`, `Hur.D0_lip`, `Hur.D1_lip`, `Hur.D2_lip`, `Hur.D3_lip`, `Hur.D0_add`, `Hur.D1_add`, `Hur.D2_add`, `Hur.D3_add`, `Hur.D0_sub`, `Hur.D1_sub`, `Hur.D2_sub`, `Hur.D3_sub`, `Hur.D0_smul`, `Hur.D1_smul`, `Hur.D2_smul`, `Hur.D3_smul`, `Hur.sgnW`, `Hur.pm_sign`, `Hur.sgnW_scale`, `Hur.dh`, `Hur.hurE`, `Hur.D0_hurE`, `Hur.D1_hurE`, `Hur.D2_hurE`, `Hur.D3_hurE`, `Hur.reduce_coord`, `Hur.exact_coord`, `Hur.le_of_two_le`, `Hur.lt_of_four_lt`, `Hur.sq_lt_of_lt`, `Hur.all_eq`, `Hur.rem_conj`, `Hur.round_lip`, `Hur.round_hur`, `Hur.exact_div`, `Hur.div_right` | Exact | N | z = q w + r with N(r) < N(w). Rounding to the integral quaternions fails only when every coordinate sits exactly halfway, and there a half-integral unit makes the division exact. |
| **The integral quaternions alone do not divide with remainder** | `Hur.normZ_lip`, `Hur.nrm_lip`, `Hur.one_le_of_odd`, `Hur.no_integral_division`, `Hur.integral_components`, `Hur.lipschitz_not_euclidean` | Exact | N | 1 + i + j + k by 2, halfway on every axis: every integral quotient leaves a remainder of norm at least 4 = N(2). |
| **A common right divisor with Bézout's coefficients** | `Hur.RDvd`, `Hur.rdvd_def`, `Hur.gcd_right` | Exact | N | By the Euclidean algorithm, as induction on the norm. |
| **Every prime, and every natural, is a sum of four squares, through the Hurwitz integers** | `Hur.no_two`, `Hur.rep4_prime_hur`, `Hur.four_squares_hur` | Exact | N | For odd p, a common right divisor of p and 1 + x i + y j that is a combination of them has norm p, for x² + y² + 1 = m p (module 64); halving 4p twice (module 64) gives p. From primes to all naturals by Euler's identity, as in 64. |

## 66 — Primes that will not split must come in pairs (title approved by the author 2026-12-23)

Added 2026-12-22 (the author's scope: the full characterization). An *unsplit* prime is a prime 4k + 3; *paired* means its
exact power is even. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Sums of two squares are the norms of Gaussian integers, so closed under products | `TwoSq.Rep2`, `TwoSq.rep2_def`, `TwoSq.rep2_zero`, `TwoSq.rep2_one`, `TwoSq.rep2_two`, `TwoSq.rep2_iff_nrm`, `TwoSq.rep2_mul` | Exact | N | Through module 63's multiplicative norm. |
| **A prime 4k + 3 dividing a² + b² divides a and b** | `TwoSq.dvd_scale`, `TwoSq.dvd_left`, `TwoSq.dvd_both` | Exact | N | Otherwise it divides some x² + 1, hence is a sum of two squares (`Gauss.two_squares_of_dvd`, 63), contradicting 61. No Fermat's little theorem. |
| The exact power of a prime in a positive number exists and is unique | `TwoSq.ExactPow`, `TwoSq.exactPow_def`, `TwoSq.exactPow_zero`, `TwoSq.exactPow_succ`, `TwoSq.lt_mul_prime`, `TwoSq.exactPow_exists_aux`, `TwoSq.exactPow_exists`, `TwoSq.dvd_pow_succ`, `TwoSq.exactPow_pred`, `TwoSq.exactPow_unique`, `TwoSq.exactPow_mul`, `TwoSq.exactPow_cancel` | Exact | N | n = qᵐ c with q ∤ c. |
| …and is the number of times it occurs in a factorization into primes | `TwoSq.exactPow_count` | Exact | N | Module 23's `countL`. |
| Every prime is 2, 4k + 1 or 4k + 3; the first two kinds are sums of two squares | `TwoSq.prime_cases`, `TwoSq.rep2_prime` | Exact | N | — |
| **n > 0 is a sum of two squares iff every prime 4k + 3 divides it to an even power** | `TwoSq.even_of_rep2_aux`, `TwoSq.rep2_of_even_aux`, `TwoSq.two_squares_iff`, `TwoSq.prodL_pos`, `TwoSq.two_squares_iff_count`, `TwoSq.no_exactPow_zero` | Exact | N | Stated with the exact power, and with occurrences in a factorization. For n = 0, which is 0² + 0², no exact power exists (`TwoSq.rep2_zero`). |

## 67 — Doubling gives negation its middle (title approved by the author 2026-12-23)

Added 2026-12-22. Decided by the author the same day: the act and the point are two presentations of a mediator, **treated as
equals**; the class of maps allowed is always named; the three facts below are the "one negation" module. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| The two presentations of a middle, as equals: the act (a square root, in a named class of maps) and the point (left alone by the exchange) | `Middle.PointMediator`, `Middle.pointMediator_def`, `Middle.ActIn`, `Middle.actIn_def`, `Middle.OrderMap`, `Middle.orderMap_def` | Exact (definition) | L | `OpMediator` of 30 is kept; `Middle.ActIn` adds the class. The point here is a fixed point of the exchange; 30's `Mid` is the fixed point of the exchange swapping a pair. |
| How they meet: an act commutes with its exchange and carries points to points | `Middle.act_comm`, `Middle.act_point` | Exact | L | — |
| **Obstruction**: an exchange that reverses the order, keeping two comparable points apart, has no act that preserves or reverses the order | `Middle.orderMap_twice`, `Middle.no_order_act`, `Middle.no_order_act_of_reverses` | Exact | L | Stated more strongly for every map that does not preserve the order. The order is antisymmetric up to the relation (for a preorder it fails). |
| …for ¬, negation of codes, −1 on the integers and the reals | `Middle.no_order_act_not`, `Middle.no_order_act_code`, `Middle.no_order_act_int`, `Middle.real_not_one_le_zero`, `Middle.real_zero_le_one`, `Middle.real_neg_reflects`, `Middle.no_order_act_real` | Exact | N | A reading: one reason "the radial mediator forces leaving the line". |
| …and for exchanges that do have a point: θ ↦ 1 − θ (½) and the polar exchange (the tetrahedra) | `Middle.oneSub_middle`, `Middle.polar_middle` | Exact | N | Points from 53 and 59. For the polar exchange T and −T are points; that they are the only ones is not claimed. |
| ¬ has neither middle | `Middle.not_has_no_middle` | Exact | L | No point, and no act by any map respecting `↔`. From 06 and 30. |
| Why the class must be named: −1 on the integers has a square root as a bare map | `Middle.ev`, `Middle.up`, `Middle.bareRoot`, `Middle.bareRoot_pos`, `Middle.bareRoot_neg`, `Middle.bareRoot_congr`, `Middle.zneg_zneg_eqv`, `Middle.bareRoot_zneg`, `Middle.bareRoot_up`, `Middle.bareRoot_mediates`, `Middle.bareRoot_not_order` | Exact | N | 1 ↦ 2 ↦ −1 ↦ −2 ↦ 1, and so on by pairs of magnitudes. |
| **Doubling**: the double hosts an act of every exchange (the exchange taken on both coordinates) | `Middle.Dbl`, `Middle.dbl_def`, `Middle.both`, `Middle.both_def`, `Middle.quarter`, `Middle.quarter_def`, `Middle.quarter'`, `Middle.quarter'_def`, `Middle.quarter_quarter`, `Middle.quarter_mediates`, `Middle.quarter'_mediates`, `Middle.quarter_inverse`, `Middle.quarter_not` | Exact | L | (x, y) ↦ (e y, x), for every e respecting the relation; two orientations, mutually inverse when e is an involution. |
| …which leaves the order, when the exchange does not preserve it | `Middle.no_order_act_double` | Exact | L | For the product order on pairs. |
| For −1 the act is multiplication by i, and at every self-doubling by the new unit ℓ | `Middle.quarter_neg_eqv_mul_i`, `Middle.quarter_neg_eqv_mul_ell` | Exact | N | On the right for ℓ (x · ℓ), in the double of any ring with conjugation (43). |
| **The point after doubling**: the crossed exchange (x, y) ↦ (e y, e x) fixes exactly the pairs e exchanges, and every (x, e x) when e is an involution | `Middle.crossed`, `Middle.crossed_def`, `Middle.crossed_fixed_iff`, `Middle.crossed_fixed_pair_iff` | Exact | L | — |
| …for ¬, exactly the ¬¬-stable propositions | `Middle.crossed_not_iff` | Exact | L | ¬ is not provably an involution, so its double has every point only under excluded middle (04). |
| **One negation** | `Middle.one_negation`, `Middle.one_negation_not`, `Middle.real_neg_reverses`, `Middle.one_negation_real`, `Middle.one_negation_halfTurn`, `Middle.no_order_act_conj` | Partial | N | One generic theorem, instantiated for ¬, for −1 on the reals and for the half turn of the plane (which reverses the product order); the obstruction alone also for codes, the integers, θ ↦ 1 − θ, the polar exchange and conjugation, which does not preserve the product order but does not reverse it either. |
| **The act and the point after doubling belong to two exchanges**: the act to the exchange on both coordinates, the point to the crossed exchange | `Middle.both_not_no_point`, `Middle.pair_eq`, `Middle.crossed_no_act`, `Middle.halfTurn_both_middles` | Exact | N | Added after the audit of 2026-12-23. For ¬ the first has no point; on pairs of Booleans the second has no act by any map. For −1 on the line one exchange has both: the half turn of the plane, with 0 and the quarter turn. |

## 68 — The Hurwitz units are the rotations of the tetrahedron (title approved by the author 2026-12-23)

Added 2026-12-23 at the author's request; closes the Partial rows of 60 and of the polyhedral reading. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| A rotation of space: respects equality, sums and real multiples, keeps the dot product and the cross product | `Vec3.IsRotation`, `Vec3.rot_isRotation`, `Vec3.comp_isRotation`, `Vec3.id_isRotation` | Exact (definition) | N | Every unit quaternion gives one. That every rotation of space comes from a unit quaternion is `Axis.rotation_is_spin` (72). |
| Two rotations agreeing at two different vertices of the tetrahedron agree everywhere | `Vec3.span`, `Vec3.eqv_of_agree`, `Hurwitz.agree_any` | Exact | N | For (1, 1, 1) and (1, −1, −1), which with their cross product span space (`Vec3.eqv_of_agree`); any other two by turning with a unit. |
| **The rotations of the tetrahedron are exactly the Hurwitz units** | `Hurwitz.IsVertex`, `Hurwitz.isVertex_def`, `Hurwitz.tet_rotation_iff` | Exact | N | A rotation carries vertices of T to vertices of T iff it is v ↦ q v q̄ for one of module 60's 24 units, over the reals. |
| **Two units for each rotation**, q and −q | `Hurwitz.units_two_to_one`, `Hurwitz.units_neg`, `Vec3.rot_eq_iff`, `Vec3.rot_trivial_iff` | Exact | N | For all unit quaternions: the same rotation iff equal or opposite; only ±1 turn nothing. |
| Supporting facts: equality of vectors, squares equal to 1, the rational units in the real quaternions | `Hurwitz.T0_eqv`, `Hurwitz.T1_eqv`, `Hurwitz.all_of_mem`, `Hurwitz.dot_T`, `Hurwitz.exists_unit`, `Hurwitz.normOne_toQ`, `Hurwitz.or_right`, `Hurwitz.qB_iff`, `Hurwitz.qeq_iff`, `Hurwitz.rot_toV`, `Hurwitz.rot_vertex`, `Hurwitz.rotation_apart`, `Hurwitz.t0`, `Hurwitz.t1`, `Hurwitz.tet_real`, `Hurwitz.toQ`, `Hurwitz.toQ_conj`, `Hurwitz.toQ_mul`, `Hurwitz.toQ_neg`, `Hurwitz.toV`, `Hurwitz.toV_of_qeq`, `Hurwitz.units_reach`, `Vec3.IsRotation.add`, `Vec3.IsRotation.congr`, `Vec3.IsRotation.cross`, `Vec3.IsRotation.dot`, `Vec3.IsRotation.smul`, `Vec3.Qr`, `Vec3.T0`, `Vec3.T1`, `Vec3.add_congr`, `Vec3.cA`, `Vec3.cB`, `Vec3.cC`, `Vec3.cross_congr`, `Vec3.dot_congr`, `Vec3.eqv_refl`, `Vec3.eqv_symm`, `Vec3.eqv_trans`, `Vec3.four_Qr`, `Vec3.mul_conj_self`, `Vec3.mul_neg_oneQ`, `Vec3.normOne_conj`, `Vec3.normOne_mul`, `Vec3.real_sq_one`, `Vec3.rot_e1_x`, `Vec3.rot_e2_y`, `Vec3.rotation_combo`, `Vec3.smul_congr`, `Vec3.zero_of_one_sub` | Exact (lemmas) | N | — |

## 69 — The jitterbug's moments are real (title approved by the author 2026-12-23)

Added 2026-12-23 at the author's request; closes the Partial rows of 58. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Counts carry over along a faithful map of rings | `Jitter.Emb`, `Jitter.Emb.one`, `Jitter.Emb.pt`, `Jitter.Emb.d2`, `Jitter.Emb.pt_iff`, `Jitter.Emb.d2_iff`, `Jitter.intEmb`, `Jitter.goldEmb`, `Jitter.goldR`, `Jitter.goldR_iff`, `Jitter.gold_zero` | Exact | N | The integers in the reals, and ℚ(√5) in the reals (faithful because 5 is no rational square). `Jitter.goldEmb` closes the map ℚ(√5) → ℝ listed as missing in 58. |
| Exactly n labels have a property | `Jitter.Count`, `Jitter.count_def`, `Jitter.count_congr`, `Jitter.count_unique`, `Jitter.count_labels`, `Jitter.count_pairs`, `Jitter.count_triples`, `Jitter.count_each`, `Jitter.take_out`, `Jitter.length_le_of_mem` | Exact (definition) | N | A list of n different labels holding exactly those with the property; the number is unique, for every type. |
| **The weld (1, 1) is the cuboctahedron, on the reals** | `Jitter.real_cubo`, `Jitter.weld_points`, `Jitter.moments_poly` | Exact | N | The real points are the integer points of module 58, which are module 56's cuboctahedron; the counts alone would not single it out (the triangular orthobicupola has the same). On the flex; twelve distinct points at length² 2, each with exactly four others at distance² 2; 48 ordered pairs. |
| **The end (1, 0) is the octahedron, on the reals** | `Jitter.real_octa`, `Jitter.end_points` | Exact | N | The real points are module 56's octahedron (`Jitter.moments_poly`). On the flex; exactly two labels at each point, length² 1; eight labels, that is four points, at distance² 2 from each. |
| **The golden moment is the icosahedron, on the reals** | `Jitter.real_icosa`, `Jitter.golden_flex`, `Jitter.gA`, `Jitter.gB`, `Jitter.golden_counts`, `Jitter.golden_radius`, `Jitter.near_symm`, `Jitter.near_irrefl`, `Jitter.d2_symm` | Exact | N | The points are (0, ±1, ±φ)/√2 and their cyclic permutations, the usual coordinates; that is the identification, since module 56 defines no icosahedron. (1, φ)/√2 lies on the flex; twelve distinct points, all at length² (2 + φ)/2, exactly five others at distance² 2 from each, 60 ordered pairs, 120 ordered triples of mutual neighbours (30 edges, 20 triangles, as being neighbours is symmetric and irreflexive). |
| Supporting facts: labels, scaling by 1/√2, decided equalities | `Jitter.Emb.add`, `Jitter.Emb.f`, `Jitter.Emb.iff`, `Jitter.Emb.mul`, `Jitter.Emb.neg`, `Jitter.Emb.p3`, `Jitter.Emb.sg`, `Jitter.Emb.zero`, `Jitter.Near2`, `Jitter.Same`, `Jitter.and3_iff`, `Jitter.axB_iff`, `Jitter.boolB_iff`, `Jitter.d2_congr`, `Jitter.d2_scale`, `Jitter.goldR_four`, `Jitter.goldR_one`, `Jitter.goldR_phi`, `Jitter.golden_near`, `Jitter.golden_pt`, `Jitter.golden_same`, `Jitter.intR_two`, `Jitter.lblB_iff`, `Jitter.mem_labels`, `Jitter.mem_of_any`, `Jitter.mem_pairsL`, `Jitter.near2_def`, `Jitter.nearZ`, `Jitter.near_int`, `Jitter.nodupB`, `Jitter.nodup_labels`, `Jitter.nodup_of_B`, `Jitter.nodup_pairsL`, `Jitter.pEqv_symm`, `Jitter.pEqv_trans`, `Jitter.pairsL`, `Jitter.pq5B_iff`, `Jitter.pt_congr`, `Jitter.pt_scale`, `Jitter.pzB_iff`, `Jitter.q5B_iff`, `Jitter.rhalf`, `Jitter.rhalf_cancel`, `Jitter.rhalf_sq`, `Jitter.rhalf_two`, `Jitter.sameG`, `Jitter.sameZ`, `Jitter.same_def`, `Jitter.same_int`, `Jitter.same_scaled`, `Jitter.scale3`, `Jitter.scale_iff`, `Jitter.triplesL`, `Jitter.zB_iff` | Exact (lemmas) | N | — |

## 70 — A cover lifts an exchange to its mediators (title and reading approved by the author 2026-12-23)

Added 2026-12-23: the first module of "covers as mediators". **Reading (approved 2026-12-23):** the fibre of the doubling over a turn is the
set of that turn's mediators, and the turn upstairs that covers it is a mediator. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **Each fibre of z ↦ zⁿ on the circle has exactly n points**, for n > 0 | `Cover.fibre`, `Cover.exists_over`, `Cover.root`, `Cover.root_iff`, `Cover.root_unique`, `Cover.root_pow` | Exact | N | Over b lies some w, and the points over b are w e(k/n), one for each k < n. Statements of existence: no isomorphism with module 18's `Seg n` is constructed as data. |
| **The mediators of a turn are the fibre of the doubling over it** | `Cover.mediators_are_fibre`, `Cover.sq`, `Cover.sq_def`, `Cover.sq_eqv_pow` | Exact | N | Turning by m is an act mediator of turning by b (30) iff m² = b. Class of maps: turns (multiplications). |
| **Each turn is mediated by exactly two turns of the circle, exchanged by the half turn** | `Cover.two_mediators`, `Cover.sq_eqv_iff`, `Cover.conj_mediates_one` | Exact | N | w and −w, which differ. Class of maps: turns; among all maps there are others (conjugation mediates the turn by 1). |
| **The cover lifts the turn to its mediators** | `Cover.LiesOver`, `Cover.liesOver_def`, `Cover.lift_iff` | Exact | N | Turning by m upstairs covers turning by b downstairs iff m mediates b. |
| For the half turn: the quarter turn covers it, and it covers the turn that does nothing | `Cover.halfTurn_lift` | Exact | N | The half turn upstairs is the exchange of the two points of each fibre. |
| The unit quaternions over a rotation of space are q and −q; i done twice turns nothing, though i² = −1 | `Cover.rot_fibre`, `Cover.spin_half` | Exact | N | From module 68. The lifts of the exchanges of space are module 71's. |
| Supporting facts: n x, fractions k/n, division with remainder in the integers, cancelling on the circle | `Cover.cancel_left`, `Cover.frac`, `Cover.int_div`, `Cover.mulN`, `Cover.mulN_add`, `Cover.mulN_congr`, `Cover.mulN_frac`, `Cover.mulN_inj`, `Cover.mulN_intR`, `Cover.mulN_ofRat`, `Cover.mul_conj_one`, `Cover.pow_cexpR`, `Cover.root_onCircle`, `Cover.split_by` | Exact (lemmas) | N | — |

## 71 — The lifts of an exchange go halfway around (title approved by the author 2026-12-23)

Added 2026-12-23, continuing "covers as mediators". No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| A cover as a map of groups; an exchange; the deck motions | `Lift.GrpHom`, `Lift.Exchange`, `Lift.exchange_def`, `Lift.Deck`, `Lift.deck_def`, `Lift.Splits`, `Lift.splits_def` | Exact (definition) | L | Groups up to a relation (09), not assumed commutative. An exchange: done twice nothing, and not nothing. Deck motions lie over nothing. Being onto is a separate fact for each cover (53, 70, 72). |
| **One statement for all covers: the lifts of an exchange are mediators of deck motions** | `Lift.lift_mediates`, `Lift.covers_iff`, `Lift.fibre_iff`, `Lift.lift_of_not_splits`, `Lift.fibre_iff_left` | Exact | L | If m lies over the exchange b, then m twice is a deck motion and m is not. That m is an act mediator (30) of m twice holds in any group; the cover adds that this is a deck motion. It can be nothing; when no lift of b is an exchange it never is (`Lift.lift_of_not_splits`). The motions over b are one of them composed with the deck motions, on either side. |
| The line over the circle, the circle over itself, the unit quaternions over the rotations | `Lift.lineGrp`, `Lift.circleGrp`, `Lift.unitGrp`, `Lift.Rot`, `Lift.rotGrp`, `Lift.lineCover`, `Lift.powCover`, `Lift.doubleCover`, `Lift.spinCover` | Exact (definition) | N | — |
| **Over the half turn lie the angles ½ + K, and twice each is an odd whole turn; ½, the weld, mediates the turn by 1** | `Lift.line_lift`, `Lift.weld_lifts`, `Lift.circle_exchange_iff`, `Lift.line_iff` | Exact | N | Exactly these angles. ½ mediates among translations. The half turn is the circle's only exchange. |
| **Over the half turn, for the doubling, lie exactly ±i, squaring to −1** | `Lift.double_lift`, `Lift.double_iff` | Exact | N | — |
| **The rotation by q is an exchange iff q is a unit imaginary quaternion, a mediator (q² = −1)** | `Lift.spin_exchange_iff`, `Lift.spin_lift`, `Lift.sq_one` | Exact | N | — |
| **In all three covers no exchange has a lift that is an exchange** | `Lift.covers_mediate` | Exact | N | Not a law of all covers: for the tripling the half turn lies over itself (next row). |
| The tripling of the circle is different | `Lift.triple_splits`, `Lift.triple_only` | Exact | N | — |
| Supporting facts | `Lift.GrpHom.add`, `Lift.GrpHom.congr`, `Lift.GrpHom.f`, `Lift.Rot.f`, `Lift.Rot.fg`, `Lift.Rot.g`, `Lift.Rot.gf`, `Lift.Rot.hf`, `Lift.Rot.hg`, `Lift.add_left_cancel`, `Lift.conj_conj`, `Lift.f_zero`, `Lift.neg_one_ne_one` | Exact (lemmas) | N | — |

## 72 — A quaternion rotates space by twice its angle (title approved by the author 2026-12-23)

Added 2026-12-23; the version for any axis at the author's request. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **A quaternion rotates space by twice its angle, about any axis** | `Axis.rot_axis`, `Axis.axisQ`, `Axis.axisQ_def`, `Axis.axisQ_normOne` | Exact | N | For a unit vector u, cos θ + (sin θ) u keeps u and takes each v across u to cos 2θ · v + sin 2θ · (u × v), with e(θ) = cos θ + i sin θ. |
| Every unit quaternion with imaginary part apart from 0 has an axis and an angle | `Axis.exists_axis` | Exact | N | `Real.Pos` of the squared imaginary part. ±1 turn nothing (68), so any axis will do for them; no axis is claimed for a quaternion not known to be apart from ±1. |
| How any quaternion a + w acts: (a² − | w | ²) v + 2 (w · v) w + 2a (w × v) | — | Exact | — | — |
| **About the axis i this is the doubling of the circle** | `Axis.across`, `Axis.rot_circle`, `Axis.axis_square` | Exact | N | The plane across i turns by z²; two points of the circle turn space alike iff their squares agree. |
| The Hopf map sends q to where its rotation takes the axis i; the unit quaternions keeping the axis are the circle | `Axis.hopf_is_axis`, `Axis.hopf_one`, `Axis.keeps_axis_iff` | Exact | N | With 45's circle fibres. |
| **What turns the axis around is a mediator** | `Axis.hopf_b`, `Axis.reverses_axis_iff`, `Axis.reverses_axis_mediator` | Exact | N | q i q̄ = −i iff q = c j + d k; then q is a unit imaginary quaternion (so q² = −1, 45) and its rotation is an exchange of space. |
| **Every rotation of space comes from a unit quaternion** | `Axis.eqv_of_axes`, `Axis.rotation_about_axis`, `Axis.rotation_is_spin`, `Axis.spin_onto` | Exact | N | With 68 and 70: the unit quaternions cover the rotations, exactly two over each. An existence; no inverse map is constructed. |
| **The exchanges of space are exactly the turns about the mediators** | `Axis.space_exchange_iff` | Exact | N | — |
| **The halving tower is a tower of doublings** | `Axis.tower_mediates`, `Axis.halve`, `Axis.halve_add`, `Axis.stage_compat`, `Axis.sqN`, `Axis.sq_iter`, `Axis.tower_fibre` | Exact | N | Each turn of 47's tower mediates the one before; the line maps to the circle at every stage compatibly; the n-fold doubling has fibres of 2ⁿ points. That the line is the limit of the stages is not claimed (classically the limit is larger; not proved here). |
| Supporting facts | `Axis.axis_coord`, `Axis.axis_self`, `Axis.normOne_ofCpx`, `Axis.normOne_one`, `Axis.rot_scaled` | Exact (lemmas) | N | — |

## 73 — The twist mediates the two registers (title approved by the author 2026-12-23)

Added 2026-12-23; the general criterion for lifts and the plane over the complex numbers in one module, decided by the author.
Independent audit 2026-12-23: no false theorem, no axiom; ten findings on prose, all verified and fixed, by proof or by narrower wording. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **When the deck motions commute with every motion, an exchange lifts to an exchange iff the deck motion its lift goes halfway around is twice a deck motion** | `Lift.splits_iff`, `Lift.splits_exchange` | Exact | L | For m over b: some lift of b is, done twice, nothing iff m + m = d + d for a deck motion d. The hypothesis is needed: the quaternion group of 8 elements over ℤ/2 fails (checked in the audit, not in the library). Holds for any b, exchange or not; one lift decides. |
| It applies to space, whose motions do not commute | `Lift.spin_deck_iff`, `Lift.neg_one_mulQ`, `Lift.one_or_neg_one_comm`, `Lift.spin_central`, `Lift.spin_splits_iff` | Exact | N | The deck motions of the unit quaternions over the rotations are ±1. |
| **The n-th power of the circle lifts the exchange to an exchange iff n is odd** | `Lift.pow_splits_iff`, `Lift.pow_two_mul`, `Lift.half_or`, `Lift.pow_zero_empty` | Exact | N | Generalizes 71's doubling (no) and tripling (yes). For n = 0 nothing lies over the exchange. |
| **The plane covers the complex numbers apart from zero**: (x, y) ↦ bˣ e(y), b > 1 | `Exp.E`, `Exp.E_def`, `Exp.E_add`, `Exp.E_pos`, `Exp.E_onto`, `Exp.E_kernel`, `Exp.planeGrp`, `Exp.cstarGrp`, `Exp.planeCover` | Exact | N | Sums to products, onto, deck motions exactly the whole turns (0, K). From 41 and 49; onto by 42 and 53, kernel by 50. Onto is an existence; no inverse map and no continuity is stated. "Apart from zero": the squared size is positive (`Real.Pos`). |
| **Its one exchange is −1; over it lie the (0, ½ + K), over i the (0, ¼ + K); no lift of −1 is an exchange** | `Exp.exchange_iff`, `Exp.E_circle_iff`, `Exp.E_half`, `Exp.quarterR`, `Exp.quarterR_add`, `Exp.E_quarter`, `Exp.not_splits`, `Exp.half_and_i` | Exact | N | Here 0 is the first coordinate and ½ an angle. This is not claimed to be 19's "½, 0 weld", where ½ is the radial share and 0 the isometric difference of one weight. |
| **The refinement order (isometric register) sees exactly the first coordinate** (proposed reading) | `Exp.Below`, `Exp.below_def`, `Exp.refines_below_iff`, `Exp.refines_iff` | Exact | N | `Refines` (04) on the nonnegative rationals below a size, as 19 has it on the naturals below a cover. |
| **The outward order (radial register) sees only being apart from zero, that is, being a value of the map** (proposed reading) | `Exp.exists_below_iff`, `Exp.outward_below_iff`, `Exp.outward_all`, `Exp.outward_iff_value`, `Exp.twist_keeps_size` | Exact | N | `Outward` (04) on the same potentials. Both orders are applied to the size, which has no angle; for the angle see the next rows. |
| **The twist mediates the two registers: half a twist exchanges them, and the quarter twists ±i are their mediators** (approved by the author 2026-12-23) | `Exp.twist_mediates_orders`, `Exp.twist_mediates_iff`, `Exp.mediator_leaves_line`, `Exp.half_exchanges`, `Exp.half_twists`, `Exp.half_twists_all`, `Exp.whole_twists`, `Exp.mul_mediates_iff`, `Exp.J`, `Exp.J_mediates`, `Exp.J_not_twist` | Exact | N | The line is the real axis of the complex numbers, and the outward order is taken at each rational, not on the whole potential as in the two rows above. The half twist exchanges the orders, both ways. No map of the line that keeps or crosses the orders is halfway to it; the quarter twist is, and it leaves the line. Among twists, and among multiplications by complex numbers, exactly ±i are halfway; among all maps of the plane there are others (`Exp.J_mediates`). |
| Whole turns keep the refinement order; half turns, and only they, carry it into the outward order | `Exp.twist_keeps_iff`, `Exp.twist_crosses_iff`, `Exp.TwistsLine`, `Exp.twistsLine_def`, `Exp.Keeps`, `Exp.keeps_def`, `Exp.keeps_iff`, `Exp.Crosses`, `Exp.crosses_def`, `Exp.crosses_iff`, `Exp.Cut`, `Exp.cut_def`, `Exp.refines_cut_iff`, `Exp.cut_inhabited`, `Exp.outward_cuts` | Exact | N | Among twists that turn the real line into itself. The outward order is taken at each truth value `q < x`, as in 04 and 07, where it is refinement reversed; so crossing is the same as reversing `≤`. On whole potentials (19, and the size rows above) all reals are outward-equivalent. |
| Supporting facts | `Exp.ofReal_congr'`, `Exp.nsqC_scale`, `Exp.nsqC_E`, `Exp.shuffle`, `Exp.expR_one`, `Exp.one_scale`, `Exp.pos_absC`, `Exp.invP`, `Exp.mul_invP`, `Exp.invP_congr`, `Exp.invC`, `Exp.mul_conj_eqv`, `Exp.mul_invC`, `Exp.pos_nsqC_mul`, `Exp.pos_nsqC_invC`, `Exp.absC_E`, `Exp.zero_le_absC`, `Exp.mul_ofReal`, `Exp.twist_cases`, `Exp.twist_acts`, `Exp.one_ne_half`, `Exp.acts_one`, `Exp.acts_neg`, `Exp.neg_le_neg'`, `Exp.J1`, `Exp.J2`, `Exp.JJ`, `Exp.J_congr` | Exact (lemmas) | N | The inverse of a positive real is computed through the logarithm of 42. |

## 74 — The whole tower never stops (title chosen by the author 2026-12-23)

Added 2026-12-23: the single object for the whole infinite tower, asked for by the author for Paper V. No axioms.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **All levels are one ring with conjugation** | `StarRing.Tower`, `StarRing.see`, `StarRing.see_self`, `StarRing.see_succ`, `StarRing.see_see`, `StarRing.see_eqv_iff`, `StarRing.see_add`, `StarRing.see_mul`, `StarRing.see_neg`, `StarRing.see_conj`, `StarRing.see_one`, `StarRing.see_zero`, `StarRing.seen`, `StarRing.TEqv`, `StarRing.tEqv_def`, `StarRing.tEqv_at`, `StarRing.tadd`, `StarRing.tmul`, `StarRing.tneg`, `StarRing.tconj`, `StarRing.seen_add`, `StarRing.seen_mul`, `StarRing.seen_neg`, `StarRing.seen_conj`, `StarRing.le_l`, `StarRing.le_r`, `StarRing.tower` | Exact | A+N | An element of some level; equality at a common level. |
| It contains every level, and is universal among rings with conjugation receiving them all | `StarRing.incl`, `StarRing.incl_hom`, `StarRing.incl_zero`, `StarRing.IsHom`, `StarRing.tower_universal` | Exact | A+N | Faithful, with all operations, each level inside the next. Homomorphisms agreeing along the copies come from exactly one map, a homomorphism, faithful when they are. |
| **It is one lattice of doublings, over all choices, finite or not** | `StarRing.TPart`, `StarRing.part_see`, `StarRing.tPart_isSub`, `StarRing.isSub_incl`, `StarRing.tower_lattice`, `StarRing.level_part`, `StarRing.tPart_finite`, `StarRing.tower_finite` | Exact | A+N | Meet, join, top, bottom, complements; inclusion of parts is inclusion of choices when 1 ≠ 0. A finite choice gives a copy of the level that counts it. Choices are decided (`Nat → Bool`). |
| **The unending tower recurs in itself**: every choice that never stops making doublings gives a copy of the whole tower | `StarRing.thinStep`, `StarRing.thin`, `StarRing.IsCopy`, `StarRing.thin_isCopy`, `StarRing.chosen_succ_le`, `StarRing.chosen_mono`, `StarRing.thin_succ`, `StarRing.thin_seen`, `StarRing.thin_ell`, `StarRing.tunit`, `StarRing.thinMap`, `StarRing.thinMap_at`, `StarRing.thinMap_props`, `StarRing.thinMap_unit`, `StarRing.thinMap_base`, `StarRing.chosen_at`, `StarRing.bound_exists`, `StarRing.endless_chosen`, `StarRing.tower_in_itself`, `StarRing.part_total_iff`, `StarRing.part_misses` | Exact | A+N | Never stops: for every n some k ≥ n is chosen. The starting ring stays; the m-th unit goes to the unit of the m-th doubling made. The part is proper unless every doubling is made (1 ≠ 0). Audited 2026-12-23. |
| Over the reals: not commutative, not associative, with zero divisors | `Real.tower_facts` | Exact | A+N | — |

## 75 — Enclosing a center takes corners at both ends of every direction (title approved by the author 2026-12-23)

Added 2026-12-23 at the author's request: the line and the plane beside space, and the inside reading reconciled with the outside one. No axioms.
Independent audit 2026-12-23: no false theorem, no axiom; findings verified and fixed, by proof or by narrower wording.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Corners, and what they reach: sums of nonnegative multiples of the corners (multipliers adding up to 1: convex combinations) | `Corners.Vec`, `Corners.dot`, `Corners.ax`, `Corners.sm`, `Corners.ext`, `Corners.unit`, `Corners.back`, `Corners.Cone`, `Corners.cone_nil`, `Corners.cone_cons`, `Corners.cone_of_hull`, `Corners.cone_of_hull'` | Exact (definition) | N | Any number of directions `d`; corners are a finite list. For space, module 59's convex combinations are among these (`Corners.cone_of_hull'`). |
| **Inside**: a whole box around the centre lies in the convex hull of the corners. **Outside**: some direction apart from zero has every corner on the plane across it or behind | `Corners.Box`, `Corners.Inside`, `Corners.Outside`, `Corners.box_def`, `Corners.inside_def`, `Corners.outside_def` | Exact (definition) | N | The author asked 2026-12-23 that the inside reading be reconciled with an outside one; both readings approved by the author 2026-12-23, a centre on the surface counting as outside. |
| **Inside and outside exclude each other and are never both refuted; each refuted is the other doubly refuted** | `Corners.not_both`, `Corners.not_neither`, `Corners.not_outside_iff`, `Corners.not_inside_iff`, `Corners.zero_neither` | Exact | N | At least one direction (with none, and no corners, both are refuted). The pattern of 03 and 06 (`Potentiality.not_neither_iff_false_nor_iff_true`), except that there refuting `True` gives `False` outright. |
| A point is a sum of nonnegative multiples of the corners, or some direction has it strictly ahead and no corner ahead (Farkas' lemma) | `Corners.reached_or_cut`, `Corners.inside_or_outside` | Exact | N | On the way to anything on the way to which signs of reals may be decided (`Corners.Decides`); so doubly refuted without hypothesis. |
| One of the two can always be asserted iff the sign of every real can be decided | `Corners.inside_or_outside_iff`, `Corners.Decides`, `Corners.decides_def`, `Corners.decides_false` | Exact | A+N | The counterpart of `Potentiality.prop_iso_empty_or_unit_iff_em` (06). Neither side is proved or refuted here. |
| A centre inside has, in every direction apart from zero, a corner strictly ahead; and conversely, doubly refuted | `Corners.exists_ahead`, `Corners.ahead_converse` | Exact | N | On the line the converse holds outright (`Corners.line_sides_iff`). |
| The double refutations stay: each statement outright would decide something about every real | `Corners.few_outright`, `Corners.leave_outright`, `Corners.not_inside_outright`, `Corners.not_outside_outright`, `Corners.farkas_outright` | Exact | N | The first three give a ≤ 0 or 0 ≤ a; the fourth, that a real not ≤ 0 is positive; Farkas' lemma, the sign itself. |
| **Any `d` corners in `d + 1` directions leave a direction across all of them, and a centre inside has a corner strictly at each end of it** | `Corners.last_direction`, `Corners.both_ends`, `Corners.corners_of_inside` | Exact | N | This is why the count is one more than the directions, and how it is proved: any `d` corners need two more. The direction exists doubly refuted, since signs are not decided. |
| **The least number of corners that hold the centre inside is one more than the number of directions** | `Corners.fewest`, `Corners.fewest_all`, `Corners.corners_of_inside`, `Corners.corners_of_not_outside`, `Corners.outside_of_few`, `Corners.distinct`, `Corners.distinct_all`, `Corners.leave`, `Corners.upto`, `Corners.corner`, `Corners.simplex_inside` | Exact | A+N | For every number of directions, none included. Repeating a corner does not help (`Corners.distinct`). That few corners are outside, and `Corners.leave`, are doubly refuted. |
| **Two on a line, three in a plane, four in space** | `Corners.line_plane_space` | Exact | A+N | The line's two are 1 and −1 (each the negative of the other); the plane's three are e₀, e₁, −(e₀ + e₁). |
| **On the line, two corners hold the centre iff they lie strictly on opposite sides of it**; any number do iff some lie strictly on each side | `Corners.line_iff`, `Corners.line_sides_iff`, `Corners.line_sides` | Exact | N | — |
| **Four is the least number of corners that can hold the centre inside, and the tetrahedron does it with four** | `Corners.line_plane_space`, `Corners.tet_inside`, `Corners.tet_reaches` | Exact | A+N | Wording approved by the author 2026-12-23. The tetrahedron is module 59's T. |
| The least number is forced, the regular shape is not; more corners do no harm | `Corners.corners_of_inside`, `Corners.lopsided`, `Corners.edges`, `Corners.side2`, `Corners.cons_inside` | Exact | N | The corners e₀, e₁, e₂, −(e₀ + e₁ + e₂) hold the centre; two of their squared edges are 2 and 6. |
| Supporting facts | `Corners.chk`, `Corners.nonNeg_neg_of_le`, `Corners.le_of_nonNeg_neg`, `Corners.eq_zero`, `Corners.not_pos_of_le`, `Corners.le_of_not_pos`, `Corners.le_zero_congr`, `Corners.le_zero_of_eqv`, `Corners.add_le_zero`, `Corners.mul_le_zero`, `Corners.le_zero_of_add`, `Corners.one_ne_zero`, `Corners.pos_of_apart`, `Corners.pos_neg_of_lt`, `Corners.apart_of_pos`, `Corners.apart_of_pos_neg`, `Corners.inv_pos`, `Corners.pos_split`, `Corners.pos_of_mul`, `Corners.dot_zero`, `Corners.dot_succ`, `Corners.ext_self`, `Corners.ext_ne`, `Corners.dot_congr`, `Corners.dot_ax_left`, `Corners.dot_ax_right`, `Corners.dot_sm_left`, `Corners.dot_sm_right`, `Corners.dot_vanish`, `Corners.dot_unit`, `Corners.dot_back`, `Corners.dot_self_nonNeg`, `Corners.dot_self_zero`, `Corners.unit_cases`, `Corners.cone_congr`, `Corners.cone_zero`, `Corners.cone_ax`, `Corners.cone_sm`, `Corners.cone_corner`, `Corners.cone_nonNeg`, `Corners.cone_vanish`, `Corners.dot_step`, `Corners.cone_behind`, `Corners.cone_ahead`, `Corners.cone_slide`, `Corners.dot_slide`, `Corners.meet_at_one`, `Corners.le_of_sub`, `Corners.within_one`, `Corners.within_neg`, `Corners.box_axis`, `Corners.half_split`, `Corners.axis_mix`, `Corners.cone_box`, `Corners.inside_of_axes`, `Corners.forall_or`, `Corners.ends`, `Corners.dot_line`, `Corners.one_mul`, `Corners.neg_one_mul`, `Corners.mul_one`, `Corners.neg_neg`, `Corners.not_pos_both`, `Corners.not_pos_neg_one`, `Corners.outside_line`, `Corners.zero_or_apart`, `Corners.take_out`, `Corners.dot_ext`, `Corners.upto_length`, `Corners.corner_last`, `Corners.corner_ne`, `Corners.cone_upto`, `Corners.cone_simplex`, `Corners.unit_nonNeg`, `Corners.zero_needs`, `Corners.inside_line`, `Corners.ofV3`, `Corners.ofV3_congr`, `Corners.one_corner` | Exact (lemmas) | N | — |

## 76 — Turning one point by the tetrahedron's rotations makes the jitterbug (title approved by the author 2026-12-23)

Proved for Paper VII; made a module 2026-12-23 at the author's request. No axioms. Independent audit 2026-12-23: no false theorem, no axiom; findings verified and fixed, by proof or by narrower wording.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **The jitterbug's twelve points are one point, (0, a, b), turned by the rotations of the tetrahedron** | `Orbit.orbit_rotations`, `Orbit.Keeps`, `Orbit.keeps_def`, `Orbit.jitterbug_orbit`, `Orbit.start`, `Orbit.turn`, `Orbit.turn_start` | Exact | N | For all real weights, so at every moment of the jitterbug (58: a, b ≥ 0, a² − ab + b² = 1); the point changes with the moment, the rotations do not. `Orbit.jitterbug_orbit` says it with the 24 Hurwitz units. |
| **The tetrahedron has twelve rotations, one for each of the twelve labels** | `Orbit.twelve`, `Orbit.turn_keeps`, `Orbit.turn_inj`, `Orbit.unit_turn`, `Orbit.turn_unit`, `Orbit.units_turns`, `Orbit.same` | Exact | N | Rotations are compared by what they do to every point. |
| Every rotation of the tetrahedron carries the jitterbug's points to its points and reaches them all | `Orbit.holds_uniform`, `Orbit.holds_onto`, `Orbit.rotation_holds` | Exact | N | By one relabelling for all real weights. Points only; edges and triangles are not treated. |
| **While neither weight is 0, different rotations give different points**, so the twelve points are distinct | `Orbit.free_rotations`, `Orbit.orbit_free`, `Orbit.pts_inj`, `Orbit.pts_apart`, `Orbit.not_free` | Exact | N | Different: not equal; with both weights apart from 0, apart (`Orbit.pts_apart`). If a weight is 0 two labels share a point. |
| When exactly one weight is 0 the points coincide exactly in pairs | `Orbit.pairs_a`, `Orbit.pairs_b` | Exact | N | On the jitterbug the weights are never both 0 (`Jitter.flex_not_both`, 58). |
| Supporting facts | `Orbit.vec`, `Orbit.turnQ`, `Orbit.iq`, `Orbit.jq`, `Orbit.kq`, `Orbit.turn_congr`, `Orbit.comb`, `Orbit.turn_combo`, `Orbit.sg_ofRat`, `Orbit.toV_turnQ`, `Orbit.axis_turn`, `Orbit.iq_zero`, `Orbit.jq_zero`, `Orbit.kq_zero`, `Orbit.e1_iq`, `Orbit.e2_jq`, `Orbit.e3_kq`, `Orbit.eq_turn_of_axes`, `Orbit.rot_eq_turn`, `Orbit.isRot_of_eqv`, `Orbit.keeps_turn`, `Orbit.not_one_zero`, `Orbit.keeps_comp`, `Orbit.keeps_inv`, `Orbit.sg_inj`, `Orbit.lt_neg`, `Orbit.nz`, `Orbit.ap_sg`, `Orbit.ap_flip`, `Orbit.VApart`, `Orbit.ap_ss` | Exact (lemmas) | N | — |

## 77 — The tetrahedron is four corners as opposed to each other as they can be (title approved by the author 2026-12-23)

Added 2026-12-23 for Paper VII, from the plan for closing its gaps. No axioms. Independent audit 2026-12-24: no false theorem, no axiom; findings fixed, mostly by proving the stronger statement.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Three or more corners of positive length are not all opposite to each other | `Opposed.not_all_opposite`, `Opposed.none_opposite` | Exact | N | In any number of directions; at the bound, none is the negative of another. |
| **`m + 1` corners of one length cannot all be more opposed than scalar product `−r/m`, and no common bound is lower** | `Opposed.no_more`, `Opposed.optimal`, `Opposed.AsOpposed`, `Opposed.asOpposed_def` | Exact | N | `r` the squared length, `m ≥ 1`, any number of directions. *Opposed* measured by the scalar product: reading approved by the author 2026-12-23. |
| **At that bound they add up to zero and every two are equally opposed**; two corners are then each the negative of the other | `Opposed.cancel`, `Opposed.two_are_negatives`, `Opposed.line_iff'` | Exact | N | — |
| The bound is reached by two on the line, three in the plane, four in space; not by three on a line or four in a plane | `Opposed.line_opposed`, `Opposed.plane_opposed`, `Opposed.tc_four`, `Opposed.line_three_not`, `Opposed.plane_four_not` | Exact | N | 1 and −1; a regular triangle of squared length 4; the tetrahedron. Four in a plane: stated for the plane z = 0 and squared length 3. The triangle's uniqueness is not claimed. |
| **In space, four corners as opposed as they can be are exactly the tetrahedron, turned and scaled** | `Opposed.any_length_pos`, `Opposed.any_length`, `Opposed.AsOpposed.turned`, `Opposed.four_iff`, `Opposed.four_iff_asOpposed`, `Opposed.Four`, `Opposed.Four.exact`, `Opposed.Four.turned`, `Opposed.tc`, `Opposed.tc_vertex`, `Opposed.set_form` | Exact | N | Any positive length, positive scale. In the tetrahedron's order or with the last two corners exchanged. |
| The two orders exclude each other, and which one holds is decided | `Opposed.exclusive_pos`, `Opposed.both_orders`, `Opposed.exclusive`, `Opposed.which` | Exact | N | Exclusion at every length, for positive scales (with negative ones both orders hold); the decision at the length of (1, 1, 1). |
| Four corners as opposed as they can be hold the centre inside | `Opposed.Four.inside`, `Opposed.inside_turn` | Exact | N | Inside in the sense of 75; at the length of (1, 1, 1). |
| Supporting facts | `Opposed.flipT`, `Opposed.flipT_rot`, `Opposed.flipT_eq`, `Opposed.flipT_tc`, `Opposed.neg_smul`, `Opposed.tri_scaled`, `Opposed.total`, `Opposed.sumV`, `Opposed.total_nonpos`, `Opposed.total_le`, `Opposed.dot_comm`, `Opposed.dot_sum`, `Opposed.total_scale`, `Opposed.natR_pos`, `Opposed.planeV`, `Opposed.ofS`, `Opposed.dot_ofS`, `Opposed.three`, `Opposed.natR_three`, `Opposed.Four.asOpposed`, `Opposed.frame`, `Opposed.dot_combo`, `Opposed.cross_combo`, `Opposed.Right`, `Opposed.frame_isRotation`, `Opposed.hh1`, `Opposed.mid`, `Opposed.mid_dot`, `Opposed.dot_comm3`, `Opposed.cross_cross`, `Opposed.cross_swap3`, `Opposed.cross_twice`, `Opposed.neg_neg3`, `Opposed.neg_congr3`, `Opposed.right_of`, `Opposed.pm_one`, `Opposed.dd`, `Opposed.c1`, `Opposed.c2`, `Opposed.c3`, `Opposed.aE`, `Opposed.bE`, `Opposed.ab_ok`, `Opposed.smul_dot`, `Opposed.smul_eq_one`, `Opposed.smul_eq_neg`, `Opposed.cross_neg`, `Opposed.add_swap`, `Opposed.along_cross`, `Opposed.pick`, `Opposed.frame_tc`, `Opposed.sw`, `Opposed.lt_four`, `Opposed.sw_lt`, `Opposed.sw_sw`, `Opposed.Four.rotate`, `Opposed.toS`, `Opposed.lt_three`, `Opposed.ofS_congr`, `Opposed.cone_turn`, `Opposed.undo`, `Opposed.coord_le`, `Opposed.unit_box`, `Opposed.tn`, `Opposed.tet_tc`, `Opposed.mem_four`, `Opposed.lineV`, `Opposed.natR_one`, `Opposed.natR_two`, `Opposed.lt_two`, `Opposed.r3`, `Opposed.r3_sq`, `Opposed.tri`, `Opposed.four`, `Opposed.tri_turn`, `Opposed.tri_tc`, `Opposed.tri_sw`, `Opposed.four_pos`, `Opposed.ne_pm`, `Opposed.nble`, `Opposed.total_le.all_zero` | Exact (lemmas) | N | — |

## 78 — Every turn of space reverses one direction and then another (title approved by the author 2026-12-23)

Added 2026-12-23 for Paper VII, from the plan for closing its gaps. No axioms. Independent audit 2026-12-24: no false theorem, no axiom; findings fixed, mostly by proving the stronger statement.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| Reversing one direction: it is sent to its negative, everything across it is kept, and scalar products are kept while orientation is reversed | `Mirror.mirror`, `Mirror.mirror_def`, `Mirror.mirror_reverses`, `Mirror.mirror_keeps`, `Mirror.mirror_mirror`, `Mirror.mirror_dot`, `Mirror.mirror_cross`, `Mirror.mirror_cross_unit` | Exact | N | Definition approved by the author 2026-12-23. |
| **Reversing one direction and then another is a turn**, by twice the angle between them | `Mirror.two_reversals`, `Mirror.reversals_isRotation`, `Mirror.pairQ`, `Mirror.pairQ_def`, `Mirror.pairQ_normOne`, `Mirror.angle` | Exact | N | By the unit quaternion m · n + n × m. The angle is stated when n × m is apart from 0; the turn by 2θ is `Axis.rot_axis` (72). |
| **Every turn of space that moves something reverses one direction and then another**; every turn does, doubly refuted | `Mirror.rotation_is_two_reversals`, `Mirror.rotation_two_reversals`, `Mirror.TwoReversals`, `Mirror.twoReversals_def`, `Mirror.Differ`, `Mirror.differ_def` | Exact | N | *Moves something*: some coordinate of some vector changes by an amount apart from 0. This is the reading of the title. |
| The restriction cannot be dropped without a decision about reals | `Mirror.llpo3`, `Mirror.two_ex` | Exact | N | Outright for all rotations, the claim names a zero among any three reals whose products in pairs are 0. |
| Reversing the three axes one after another reverses all of space, as conjugation does | `Mirror.three_reversals`, `Mirror.conj_space` | Exact | N | — |
| Supporting facts | `Mirror.refl2`, `Mirror.refl2_eqv`, `Mirror.mirror_congr`, `Mirror.pairQ_nsq`, `Mirror.dE`, `Mirror.cE`, `Mirror.r2E`, `Mirror.fE`, `Mirror.nn`, `Mirror.twoE`, `Mirror.turnE`, `Mirror.two_x`, `Mirror.two_y`, `Mirror.two_z`, `Mirror.evV`, `Mirror.ev_r2`, `Mirror.ev_d`, `Mirror.ev_c`, `Mirror.act`, `Mirror.ev_f`, `Mirror.ev_check`, `Mirror.ev_0`, `Mirror.ev_3`, `Mirror.ev_6`, `Mirror.refl2_refl2`, `Mirror.unit_of_pos`, `Mirror.exists_across`, `Mirror.mE`, `Mirror.mmE`, `Mirror.crE`, `Mirror.mm_ok`, `Mirror.mv_ok`, `Mirror.cr_x`, `Mirror.cr_y`, `Mirror.cr_z`, `Mirror.pair_of_axis`, `Mirror.of_axis`, `Mirror.apart_mul`, `Mirror.apart_add`, `Mirror.pos_sq`, `Mirror.movE`, `Mirror.coE`, `Mirror.spE`, `Mirror.mov_x`, `Mirror.mov_y`, `Mirror.mov_z`, `Mirror.apart_three`, `Mirror.less_self`, `Mirror.pos_sum`, `Mirror.pos_imSq`, `Mirror.imSq_pos`, `Mirror.of_imSq`, `Mirror.miE`, `Mirror.thE`, `Mirror.th_x`, `Mirror.th_y`, `Mirror.th_z`, `Mirror.ev_mi`, `Mirror.ev_e1`, `Mirror.ev_e2`, `Mirror.ev_e3`, `Mirror.ev_v`, `Mirror.ck`, `Mirror.cancel`, `Mirror.scale`, `Mirror.npos`, `Mirror.mkq`, `Mirror.z1`, `Mirror.z2`, `Mirror.unk`, `Mirror.fin`, `Mirror.cm`, `Mirror.last`, `Mirror.ex`, `Mirror.CE`, `Mirror.DE`, `Mirror.DD`, `Mirror.c1`, `Mirror.c2`, `Mirror.c3` | Exact (lemmas) | N | — |

## 79 — The jitterbug is what the tetrahedron's turns make and reversal keeps (title approved by the author 2026-12-24)

Added 2026-12-23 for Paper VII, from the plan for closing its gaps. No axioms. Independent audit 2026-12-24: no false theorem, no axiom; findings fixed, mostly by proving the stronger statement.

| Claim | Lean | Fit | Tag | Notes |
|---|---|---|---|---|
| **Reversal keeps the figure the tetrahedron's turns make from a point exactly when a coordinate of the point is 0** | `Orbit.reversible_iff`, `Orbit.Reversible`, `Orbit.reversible_def`, `Orbit.Made`, `Orbit.made_def` | Exact | N | Reading of *kept by reversal* approved by the author 2026-12-23. |
| **The figures made from one point by the tetrahedron's turns and kept by reversal are exactly the jitterbugs**, for real weights | `Orbit.reversible_iff_jitterbug`, `Orbit.jitterbug_reversible`, `Orbit.Fig` | Exact | N | Here a jitterbug is the twelve labelled points of 58 for any real weights, 0 included. |
| Up to a positive scale such a figure is a moment of 58, doubly refuted, when the point is apart from 0 | `Orbit.to_flex`, `Orbit.to_flex_outright`, `Orbit.no_sign`, `Orbit.zero_point`, `Orbit.zero_no_moment` | Exact | N | 58: weights nonnegative, a² − ab + b² = 1. Outright it would decide signs, as would nonnegative weights alone; the point 0 gives no moment. |
| Adding the negatives of its points to a figure need not give a jitterbug | `Orbit.Both`, `Orbit.both_not_jitterbug` | Exact | N | Reversal selects among the figures the turns make; it is not a further generator. |
| A figure may be started from any of its points | `Orbit.made_iff_of_made` | Exact | N | — |
| Supporting facts | `Orbit.sgn_of_mul`, `Orbit.weld_unique`, `Orbit.neg_not_rotation`, `Orbit.neg_congr`, `Orbit.neg_smul_one`, `Orbit.keeps_neg`, `Orbit.zero_of_neg`, `Orbit.chain`, `Orbit.zero_of_reversed`, `Orbit.made_self`, `Orbit.reversed_of_zero`, `Orbit.ck'`, `Orbit.zero_sg_iff`, `Orbit.flip_a`, `Orbit.flip_b`, `Orbit.made_trans`, `Orbit.nfpos`, `Orbit.dpos`, `Orbit.flexk`, `Orbit.madek`, `Orbit.to_flex_of_signs` | Exact (lemmas) | N | — |
