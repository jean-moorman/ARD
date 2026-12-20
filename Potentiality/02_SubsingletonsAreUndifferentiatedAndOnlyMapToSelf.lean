import Potentiality.«01_UndifferentiatedIsMaximalPotential»

/-!
# 02 — Subsingletons

For `α : Sort u` the following are equivalent, without `Classical`:
* every `f : α → α` equals `id` (uses `funext`);
* every predicate on `α` is preserved between any two inhabitants;
* `Subsingleton α`.

Core provides `Subsingleton` instances, all axiom-free, for `Empty` (`instSubsingletonEmpty`),
`PUnit` (`instSubsingletonPUnit`), and every `p : Prop` (`instSubsingleton`, by definitional
proof irrelevance).

`Quot (fun _ _ : α => True)` (Mathlib's `Trunc α`) is a subsingleton and maps to `Nonempty α`;
the reverse map would need `Classical.choice`.
-/

namespace Potentiality

universe u

/-- `Subsingleton α ↔ ∀ x y : α, x = y`. -/
theorem subsingleton_iff_forall_eq {α : Sort u} : Subsingleton α ↔ ∀ x y : α, x = y :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

/-- Every endomap is `id` iff `α` is a subsingleton. -/
theorem forall_eq_id_iff_subsingleton {α : Sort u} :
    (∀ f : α → α, f = id) ↔ Subsingleton α :=
  ⟨fun h => ⟨fun x y => congrFun (h fun _ => x) y⟩,
   fun ⟨h⟩ f => funext fun x => h (f x) x⟩

/-- Every predicate is preserved between any two inhabitants iff `α` is a subsingleton. -/
theorem forall_pred_imp_iff_subsingleton {α : Sort u} :
    (∀ P : α → Prop, ∀ x y, P x → P y) ↔ Subsingleton α :=
  ⟨fun h => ⟨fun x y => (h (· = x) x y rfl).symm⟩, fun ⟨h⟩ _ x y hx => h x y ▸ hx⟩

/-! ## Quotient by the total relation -/

/-- `Quot (fun _ _ : α => True)` is a subsingleton. -/
theorem quot_total_subsingleton (α : Sort u) : Subsingleton (Quot fun _ _ : α => True) :=
  ⟨fun s t => Quot.ind (β := fun s => s = t)
    (fun a => Quot.ind (β := fun t => Quot.mk _ a = t) (fun _ => Quot.sound trivial) t) s⟩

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
