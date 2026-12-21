import Potentiality.«00_PropertiesAreReductionsOfPotential»

/-!
# 01 — `fun _ => True` is the greatest predicate under `Refines`

* Every predicate refines `fun _ => True`, and a predicate that every predicate refines holds
  everywhere (`forall_of_forall_refines`); its equality form, `eq_true_of_forall_refines`, uses
  `propext` and `funext` and is in `Potentiality.Extensional`.
* For `q : Prop`, `∀ p, (q → p → False) → ¬ p` is equivalent to `¬¬ q`.
* `AnyThing.{u}` is `Σ α : Type u, α` (`anyThing_def`, by `rfl`), in `Type (u+1)`; every predicate on a `Type u` extends
  to it. No universe contains every `Type u`, so results are stated for each universe `u`.

No axioms are used in this module.
-/

namespace Potentiality

universe u

/-- Every predicate refines `fun _ => True`. -/
theorem refines_true {α : Sort u} (P : α → Prop) : Refines P (fun _ => True) :=
  fun _ _ => trivial

/-- For every `P`, some map `Potential P → Potential (fun _ => True)` commutes with `Subtype.val`. -/
theorem exists_map_potential_true {α : Sort u} (P : α → Prop) :
    ∃ f : Potential P → Potential (fun _ : α => True), ∀ s, (f s).val = s.val :=
  (refines_iff_exists_map P _).1 (refines_true P)

/-- A predicate refined by every predicate holds everywhere. No axioms. -/
theorem forall_of_forall_refines {α : Sort u} (Q : α → Prop) (h : ∀ P, Refines P Q) : ∀ x, Q x :=
  fun x => h (fun _ => True) x trivial

/-- `Subtype.val : Potential (fun _ : α => True) → α` is surjective. -/
theorem potential_true_val_surjective {α : Sort u} (y : α) :
    ∃ s : Potential (fun _ : α => True), s.val = y :=
  ⟨⟨y, trivial⟩, rfl⟩

/-- `(∀ p, (q → p → False) → ¬ p) ↔ ¬¬ q`. -/
theorem forall_imp_false_imp_not_iff_not_not (q : Prop) :
    (∀ p : Prop, (q → p → False) → ¬ p) ↔ ¬¬ q :=
  ⟨fun h => h (¬ q) fun hq hnq => hnq hq,
   fun hnn _ hx hp => hnn fun hq => hx hq hp⟩

/-! ## `Σ α : Type u, α` -/

/-- Pairs of a type in `Type u` and an inhabitant of it. -/
def AnyThing : Type (u+1) := Σ α : Type u, α

/-- `AnyThing.{u}` unfolds to `Σ α : Type u, α`. -/
theorem anyThing_def : AnyThing.{u} = (Σ α : Type u, α) := rfl

/-- Pairs an inhabitant with its type. -/
def AnyThing.of {α : Type u} (x : α) : AnyThing.{u} := ⟨α, x⟩

/-- `AnyThing.of` is injective on each type. -/
theorem AnyThing.of_injective {α : Type u} {x y : α} (h : AnyThing.of x = AnyThing.of y) :
    x = y :=
  eq_of_heq (Sigma.mk.inj h).2

/-- Extends a predicate on `α : Type u` to `AnyThing.{u}`. -/
def AnyThing.extend {α : Type u} (P : α → Prop) : AnyThing.{u} → Prop :=
  fun s => ∃ x : α, s = AnyThing.of x ∧ P x

/-- `AnyThing.extend P` agrees with `P` along `AnyThing.of`. -/
theorem AnyThing.extend_of {α : Type u} (P : α → Prop) (x : α) :
    AnyThing.extend P (AnyThing.of x) ↔ P x :=
  ⟨fun ⟨_, e, hp⟩ => AnyThing.of_injective e ▸ hp, fun hp => ⟨x, rfl, hp⟩⟩

/-- `AnyThing.of x` is the pair `⟨α, x⟩`. -/
theorem anyThing_of_def {α : Type u} (x : α) : AnyThing.of x = (⟨α, x⟩ : AnyThing.{u}) := rfl

/-- `AnyThing.extend P s` holds iff `s` is `AnyThing.of x` for some `x` with `P x`. -/
theorem anyThing_extend_def {α : Type u} (P : α → Prop) (s : AnyThing.{u}) :
    AnyThing.extend P s = ∃ x : α, s = AnyThing.of x ∧ P x := rfl

end Potentiality
