import Potentiality.«04_PriorAndPosteriorAreExchanged»

/-!
# 05 — Entailment defined from `Incompat` is refinement into `¬¬`

`IncompatEntails P Q` holds when every predicate incompatible with `Q` is incompatible with `P`.

* Incompatibility of two predicates is `∀ x, ¬ (Q x ∧ R x)` (`incompat_pair_iff`); it is
  symmetric, and `R` is incompatible with `Q` iff `R` refines `fun x => ¬ Q x`
  (`incompat_pair_iff_refines_not`), so `fun x => ¬ Q x` is the weakest predicate incompatible
  with `Q`.
* `IncompatEntails P Q ↔ Refines P (fun x => ¬¬ Q x)` (`incompatEntails_iff`).
* Hence `Refines P Q → IncompatEntails P Q`, and the converse holds when `Q` is `¬¬`-stable.
  `IncompatEntails` cannot tell `P` from `¬¬ P` or `Q` from `¬¬ Q`.
* `IncompatEntails` and `Refines` agree on every pair of predicates on `PUnit` iff
  `∀ p, ¬¬ p → p` (`incompatEntails_eq_refines_iff_dne`).

No axioms are used in this module.
-/

namespace Potentiality

universe u

/-- Two predicates are incompatible iff no inhabitant satisfies both. -/
theorem incompat_pair_iff {α : Sort u} (Q R : α → Prop) :
    Incompat (fun S => S = Q ∨ S = R) ↔ ∀ x, ¬ (Q x ∧ R x) :=
  ⟨fun h x ⟨hq, hr⟩ => h x fun S hS => hS.elim (fun e => by subst e; exact hq)
                                                  (fun e => by subst e; exact hr),
   fun h x hall => h x ⟨hall Q (Or.inl rfl), hall R (Or.inr rfl)⟩⟩

/-- Incompatibility of two predicates is symmetric. -/
theorem incompat_pair_comm {α : Sort u} (Q R : α → Prop) :
    Incompat (fun S => S = Q ∨ S = R) ↔ Incompat (fun S => S = R ∨ S = Q) :=
  have swap : (∀ x, ¬ (Q x ∧ R x)) ↔ (∀ x, ¬ (R x ∧ Q x)) :=
    ⟨fun h x ⟨hr, hq⟩ => h x ⟨hq, hr⟩, fun h x ⟨hq, hr⟩ => h x ⟨hr, hq⟩⟩
  ((incompat_pair_iff Q R).trans swap).trans (incompat_pair_iff R Q).symm

/-- `R` is incompatible with `Q` iff `R` refines `fun x => ¬ Q x`. -/
theorem incompat_pair_iff_refines_not {α : Sort u} (Q R : α → Prop) :
    Incompat (fun S => S = Q ∨ S = R) ↔ Refines R (fun x => ¬ Q x) :=
  (incompat_pair_iff Q R).trans
    ⟨fun h x hr hq => h x ⟨hq, hr⟩, fun h x ⟨hq, hr⟩ => h x hr hq⟩

/-- Every predicate incompatible with `Q` is incompatible with `P`. -/
def IncompatEntails {α : Sort u} (P Q : α → Prop) : Prop :=
  ∀ R : α → Prop, Incompat (fun S => S = Q ∨ S = R) → Incompat (fun S => S = P ∨ S = R)

/-- `IncompatEntails P Q` unfolds to its defining statement. -/
theorem incompatEntails_def {α : Sort u} (P Q : α → Prop) :
    IncompatEntails P Q =
      ∀ R : α → Prop, Incompat (fun S => S = Q ∨ S = R) → Incompat (fun S => S = P ∨ S = R) :=
  rfl

/-- `IncompatEntails P Q ↔ Refines P (fun x => ¬¬ Q x)`. -/
theorem incompatEntails_iff {α : Sort u} (P Q : α → Prop) :
    IncompatEntails P Q ↔ Refines P (fun x => ¬¬ Q x) :=
  ⟨fun h x hp hnq =>
     (incompat_pair_iff P _).1
       (h (fun y => ¬ Q y) ((incompat_pair_iff Q _).2 fun _ ⟨hq, hn⟩ => hn hq)) x ⟨hp, hnq⟩,
   fun h R hQR => (incompat_pair_iff P R).2 fun x ⟨hp, hr⟩ =>
     h x hp fun hq => (incompat_pair_iff Q R).1 hQR x ⟨hq, hr⟩⟩

/-- `IncompatEntails` is reflexive. -/
theorem incompatEntails_refl {α : Sort u} (P : α → Prop) : IncompatEntails P P :=
  fun _ h => h

/-- `IncompatEntails` is transitive. -/
theorem incompatEntails_trans {α : Sort u} {P Q R : α → Prop}
    (h₁ : IncompatEntails P Q) (h₂ : IncompatEntails Q R) : IncompatEntails P R :=
  fun S hS => h₁ S (h₂ S hS)

/-- `Refines P Q → IncompatEntails P Q`. -/
theorem incompatEntails_of_refines {α : Sort u} {P Q : α → Prop} (h : Refines P Q) :
    IncompatEntails P Q :=
  (incompatEntails_iff P Q).2 fun x hp hnq => hnq (h x hp)

/-- If `Q` is `¬¬`-stable, `IncompatEntails P Q → Refines P Q`. -/
theorem refines_of_incompatEntails {α : Sort u} {P Q : α → Prop}
    (hQ : ∀ x, ¬¬ Q x → Q x) (h : IncompatEntails P Q) : Refines P Q :=
  fun x hp => hQ x ((incompatEntails_iff P Q).1 h x hp)

/-- `IncompatEntails P Q ↔ IncompatEntails P (fun x => ¬¬ Q x)`. -/
theorem incompatEntails_not_not_right {α : Sort u} (P Q : α → Prop) :
    IncompatEntails P Q ↔ IncompatEntails P (fun x => ¬¬ Q x) :=
  (incompatEntails_iff P Q).trans <| Iff.symm <| (incompatEntails_iff P _).trans
    ⟨fun h x hp hnq => h x hp fun hnnq => hnnq hnq, fun h x hp hnnnq => hnnnq (h x hp)⟩

/-- `IncompatEntails P Q ↔ IncompatEntails (fun x => ¬¬ P x) Q`. -/
theorem incompatEntails_not_not_left {α : Sort u} (P Q : α → Prop) :
    IncompatEntails P Q ↔ IncompatEntails (fun x => ¬¬ P x) Q :=
  (incompatEntails_iff P Q).trans <| Iff.symm <| (incompatEntails_iff _ Q).trans
    ⟨fun h x hp => h x fun hnp => hnp hp,
     fun h x hnnp hnq => hnnp fun hp => h x hp hnq⟩

/-- `IncompatEntails` agrees with `Refines` on predicates over `PUnit` iff `∀ p, ¬¬ p → p`. -/
theorem incompatEntails_eq_refines_iff_dne :
    (∀ P Q : PUnit.{u} → Prop, IncompatEntails P Q → Refines P Q) ↔ ∀ p : Prop, ¬¬ p → p :=
  ⟨fun h p hnn =>
     h (fun _ => ¬¬ p) (fun _ => p)
       ((incompatEntails_iff _ _).2 fun _ hnn' => hnn') PUnit.unit hnn,
   fun dne _ _ h => refines_of_incompatEntails (fun _ => dne _) h⟩

/-- On any inhabited `α`, `IncompatEntails` implies `Refines` for all predicates iff
`∀ p, ¬¬p → p`. -/
theorem incompatEntails_eq_refines_iff_dne_of_point {α : Sort u} (a : α) :
    (∀ P Q : α → Prop, IncompatEntails P Q → Refines P Q) ↔ ∀ p : Prop, ¬¬ p → p :=
  ⟨fun h p hnn => h (fun _ => ¬¬ p) (fun _ => p)
      ((incompatEntails_iff _ _).2 fun _ h' => h') a hnn,
   fun dne _ _ h => refines_of_incompatEntails (fun _ => dne _) h⟩

/-- For a fixed `Q`, `IncompatEntails P Q` implies `Refines P Q` for every `P` iff `Q` is
`¬¬`-stable pointwise. -/
theorem incompatEntails_imp_refines_iff_stable {α : Sort u} (Q : α → Prop) :
    (∀ P : α → Prop, IncompatEntails P Q → Refines P Q) ↔ ∀ x, ¬¬ Q x → Q x :=
  ⟨fun h => h (fun x => ¬¬ Q x) ((incompatEntails_not_not_left Q Q).1 (incompatEntails_refl Q)),
   fun hQ _ h => refines_of_incompatEntails hQ h⟩

end Potentiality
