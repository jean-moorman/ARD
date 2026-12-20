/-!
# 00 — Subtypes of a predicate embed into the domain

* `Potential P` is the subtype `{x // P x}` (`potential_def`, by `rfl`).
* `Refines P Q` is pointwise implication (`refines_def`, by `rfl`). It holds iff some map `Potential P → Potential Q`
  commutes with `Subtype.val` (`refines_iff_exists_map`).
* `Subtype.val` is injective by definitional proof irrelevance (`Subtype.ext`). The first
  projection of a `Sigma` type need not be (`sigma_unit_bool_fst_not_injective`).
* `Incompat Γ` is defined from `¬ p := p → False` (`incompat_def`, by `rfl`); it is
  monotone in `Γ`.

Axioms used in this library: at most `propext` and `Quot.sound`. No `Classical`.
-/

namespace Potentiality

universe u v

/-- A pair of mutually inverse functions. -/
structure Iso (α : Sort u) (β : Sort v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- The subtype of `α` cut out by `P`. -/
abbrev Potential {α : Sort u} (P : α → Prop) : Sort (max 1 u) := {x // P x}

/-- `Potential P` unfolds to `{x // P x}`. -/
theorem potential_def {α : Sort u} (P : α → Prop) : Potential P = {x // P x} := rfl

/-- `{x : α // True}` is isomorphic to `α`. -/
def potential_true_iso (α : Sort u) : Iso (Potential (fun _ : α => True)) α :=
  ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩

/-- Pointwise implication of predicates. -/
def Refines {α : Sort u} (P Q : α → Prop) : Prop := ∀ x, P x → Q x

/-- `Refines P Q` unfolds to `∀ x, P x → Q x`. -/
theorem refines_def {α : Sort u} (P Q : α → Prop) : Refines P Q = ∀ x, P x → Q x := rfl

/-- `Subtype.val : Potential P → α` is injective. No axioms. -/
theorem potential_val_injective {α : Sort u} (P : α → Prop) {a b : Potential P}
    (h : a.val = b.val) : a = b :=
  Subtype.ext h

/-- `Refines P Q` iff some map `Potential P → Potential Q` commutes with `Subtype.val`. -/
theorem refines_iff_exists_map {α : Sort u} (P Q : α → Prop) :
    Refines P Q ↔ ∃ f : Potential P → Potential Q, ∀ s, (f s).val = s.val :=
  ⟨fun h => ⟨fun s => ⟨s.val, h s.val s.property⟩, fun _ => rfl⟩,
   fun ⟨f, hf⟩ x hx => Eq.subst (motive := Q) (hf ⟨x, hx⟩) (f ⟨x, hx⟩).property⟩

/-- `fun x => Q x ∧ P x` refines `Q`. -/
theorem refines_and_left {α : Sort u} (Q P : α → Prop) :
    Refines (fun x => Q x ∧ P x) Q :=
  fun _ h => h.1

/-- The first projection of `Σ _ : Unit, Bool` is not injective. -/
theorem sigma_unit_bool_fst_not_injective :
    ¬ ∀ a b : (Σ _ : Unit, Bool), a.1 = b.1 → a = b :=
  fun h => Bool.noConfusion
    (congrArg (fun s : (Σ _ : Unit, Bool) => s.2) (h ⟨(), true⟩ ⟨(), false⟩ rfl))

/-- If `¬ P a`, then `Subtype.val : Potential P → α` is not surjective. -/
theorem potential_val_not_surjective_of_not {α : Sort u} (P : α → Prop) (a : α)
    (ha : ¬ P a) : ¬ ∀ y : α, ∃ s : Potential P, s.val = y :=
  fun h => let ⟨s, hs⟩ := h a; ha (hs ▸ s.property)

/-- If `Subtype.val : Potential P → α` is surjective, then `P = fun _ => True`. -/
theorem pred_eq_true_of_val_surjective {α : Sort u} (P : α → Prop)
    (h : ∀ y : α, ∃ s : Potential P, s.val = y) : P = fun _ => True :=
  funext fun y => propext ⟨fun _ => trivial, fun _ => let ⟨s, hs⟩ := h y; hs ▸ s.property⟩

/-! ## Incompatibility, defined from `¬ p := p → False` -/

/-- No inhabitant satisfies every predicate in `Γ`. -/
def Incompat {α : Sort u} (Γ : (α → Prop) → Prop) : Prop := ∀ x, ¬ ∀ P, Γ P → P x

/-- `Incompat Γ` unfolds to `∀ x, ¬ ∀ P, Γ P → P x`. -/
theorem incompat_def {α : Sort u} (Γ : (α → Prop) → Prop) :
    Incompat Γ = ∀ x, ¬ ∀ P, Γ P → P x := rfl

/-- `Incompat` is monotone under inclusion of predicate collections. -/
theorem Incompat.mono {α : Sort u} {Γ Δ : (α → Prop) → Prop}
    (h : ∀ P, Γ P → Δ P) : Incompat Γ → Incompat Δ :=
  fun hΓ x hx => hΓ x fun P hP => hx P (h P hP)

/-- The empty collection of predicates is not `Incompat` iff `¬¬ Nonempty α`. -/
theorem not_incompat_empty_iff {α : Sort u} :
    ¬ Incompat (α := α) (fun _ => False) ↔ ¬¬ Nonempty α :=
  ⟨fun hn he => hn fun x _ => he ⟨x⟩,
   fun hnn hinc => hnn fun ⟨x⟩ => hinc x fun _ hf => hf.elim⟩

/-- If, for every predicate on every type, a non-surjective `Subtype.val` yields a point where the
predicate fails, then every proposition is refuted or doubly refuted (weak excluded middle). -/
theorem exists_not_of_not_surjective_imp_wem
    (h : ∀ (α : Type) (P : α → Prop), ¬ (∀ y : α, ∃ s : Potential P, s.val = y) → ∃ a, ¬ P a) :
    ∀ p : Prop, ¬ p ∨ ¬¬ p :=
  fun p =>
    let P : Bool → Prop := fun b => Bool.rec (¬ p) p b
    have hns : ¬ ∀ y : Bool, ∃ s : Potential P, s.val = y := fun hs =>
      let ⟨⟨_, hp⟩, e1⟩ := hs true
      let ⟨⟨_, hnp⟩, e2⟩ := hs false
      (Eq.subst (motive := P) e2 hnp : ¬ p) (Eq.subst (motive := P) e1 hp : p)
    match h Bool P hns with
    | ⟨true, hn⟩ => Or.inl hn
    | ⟨false, hn⟩ => Or.inr hn

/-- A `Type`-valued family whose first projection is injective: `Σ _ : Unit, Unit`. -/
theorem sigma_unit_unit_fst_injective :
    ∀ a b : (Σ _ : Unit, Unit), a.1 = b.1 → a = b :=
  fun ⟨(), ()⟩ ⟨(), ()⟩ _ => rfl

end Potentiality
