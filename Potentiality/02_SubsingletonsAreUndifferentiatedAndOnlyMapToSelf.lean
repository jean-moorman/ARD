import Potentiality.«01_UndifferentiatedIsMaximalPotential»

/-!
# 02 — Subsingletons

For `α : Sort u` the following are equivalent, without `Classical`:
* every `f : α → α` agrees with `id` at every point (`forall_apply_eq_self_iff_subsingleton`);
* every predicate on `α` is preserved between any two inhabitants;
* `Subsingleton α`.

Core provides `Subsingleton` instances, all axiom-free, for `Empty` (`instSubsingletonEmpty`),
`PUnit` (`instSubsingletonPUnit`), and every `p : Prop` (`instSubsingleton`, by definitional
proof irrelevance).

Every map out of `Quot (fun _ _ : α => True)` (Mathlib's `Trunc α`) built by `Quot.lift` is
constant (`quot_total_lift_eq`), and the quotient maps to `Nonempty α`; the reverse map would need
`Classical.choice`. That the quotient is a subsingleton (`quot_total_subsingleton`) needs
`Quot.sound`; it is in `Potentiality.Extensional`, with the equality form
`forall_eq_id_iff_subsingleton`. No axioms are used in this module.
-/

namespace Potentiality

universe u v

/-- `Subsingleton α ↔ ∀ x y : α, x = y`. -/
theorem subsingleton_iff_forall_eq {α : Sort u} : Subsingleton α ↔ ∀ x y : α, x = y :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

/-- Every endomap agrees with `id` at every point iff `α` is a subsingleton. No axioms. -/
theorem forall_apply_eq_self_iff_subsingleton {α : Sort u} :
    (∀ (f : α → α) (x : α), f x = x) ↔ Subsingleton α :=
  ⟨fun h => ⟨fun x y => h (fun _ => x) y⟩, fun ⟨h⟩ f x => h (f x) x⟩

/-- Every predicate is preserved between any two inhabitants iff `α` is a subsingleton. -/
theorem forall_pred_imp_iff_subsingleton {α : Sort u} :
    (∀ P : α → Prop, ∀ x y, P x → P y) ↔ Subsingleton α :=
  ⟨fun h => ⟨fun x y => (h (· = x) x y rfl).symm⟩, fun ⟨h⟩ _ x y hx => h x y ▸ hx⟩

/-! ## Quotient by the total relation -/

/-- Every map out of `Quot (fun _ _ : α => True)` built by `Quot.lift` is constant. No axioms. -/
theorem quot_total_lift_eq {α : Sort u} {β : Sort v} (f : α → β) (hf : ∀ a b, True → f a = f b)
    (s t : Quot (fun _ _ : α => True)) : Quot.lift f hf s = Quot.lift f hf t :=
  Quot.ind (β := fun s => Quot.lift f hf s = Quot.lift f hf t)
    (fun a => Quot.ind (β := fun t => Quot.lift f hf (Quot.mk _ a) = Quot.lift f hf t)
      (fun b => hf a b trivial) t) s

/-- `Quot (fun _ _ : α => True) → Nonempty α`. -/
theorem nonempty_of_quot_total {α : Sort u} : Quot (fun _ _ : α => True) → Nonempty α :=
  Quot.lift (fun a => ⟨a⟩) (fun _ _ _ => rfl)

/-- `Quot (fun _ _ : α => True)` is empty iff `α` is empty. -/
theorem quot_total_imp_false_iff {α : Sort u} :
    (Quot (fun _ _ : α => True) → False) ↔ (α → False) :=
  ⟨fun h a => h (Quot.mk _ a), fun h t => (nonempty_of_quot_total t).elim h⟩

/-- For a proposition `α`, `Nonempty α` gives an element of `Quot (fun _ _ : α => True)`. -/
theorem quot_total_of_nonempty_prop {α : Prop} (h : Nonempty α) : Quot (fun _ _ : α => True) :=
  Quot.mk _ (h.elim id)

end Potentiality
