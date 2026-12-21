import Potentiality.«02_SubsingletonsAreUndifferentiatedAndOnlyMapToSelf»

/-!
# 03 — `Empty`, `Unit`, `False`, `True`

* `False` is isomorphic to `Empty` and `True` to `Unit`. Every `p : Prop` satisfies
  `False → p` and `p → True`.
* `Nonempty α ↔ False` when `α` is empty and `Nonempty α ↔ True` when `α` is inhabited
  (`nonempty_iff_false_of_empty`, `nonempty_iff_true_of_point`).
* Every predicate on `Empty` holds everywhere, and any two agree at every point
  (`empty_pred_iff`). Every predicate on `Unit` is constant; `Unit → Prop` is isomorphic to `Prop`, and `Potential (fun _ : Unit => p)` is
  isomorphic to `PLift p`.
* `∀ p : Prop, (p ↔ False) ∨ (p ↔ True)` is equivalent to `∀ p, p ∨ ¬ p`
  (`iff_false_or_iff_true_iff_em`). Without that assumption, no `p` satisfies
  `¬ (p ↔ False) ∧ ¬ (p ↔ True)`, and `¬¬ ((p ↔ False) ∨ (p ↔ True))` holds for every `p`.

No axioms are used in this module. The forms with equality of propositions (`p = False`), which
need `propext`, are in `Potentiality.Extensional`.
-/

namespace Potentiality

universe u

/-- `False` is isomorphic to `Empty`. -/
def false_iso_empty : Iso False Empty :=
  ⟨False.elim, (fun e => nomatch e), fun h => h.elim, (fun e => nomatch e)⟩

/-- `True` is isomorphic to `Unit`. -/
def true_iso_unit : Iso True Unit :=
  ⟨fun _ => (), fun _ => trivial, fun _ => rfl, fun () => rfl⟩

/-- `False → p` and `p → True`. -/
theorem false_imp_and_imp_true (p : Prop) : (False → p) ∧ (p → True) :=
  ⟨False.elim, fun _ => trivial⟩

/-- If `α` is empty, `Nonempty α ↔ False`. No axioms. -/
theorem nonempty_iff_false_of_empty {α : Sort u} (h : α → False) : Nonempty α ↔ False :=
  ⟨fun ⟨a⟩ => h a, False.elim⟩

/-- If `α` is inhabited, `Nonempty α ↔ True`. No axioms. -/
theorem nonempty_iff_true_of_point {α : Sort u} (a : α) : Nonempty α ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨a⟩⟩

/-! ## Predicates on `Empty` and `Unit` -/

/-- Every predicate on `Empty` holds everywhere. -/
theorem empty_forall_pred (P : Empty → Prop) : ∀ x, P x := fun x => nomatch x

/-- Any two predicates on `Empty` agree at every point. No axioms. -/
theorem empty_pred_iff (P Q : Empty → Prop) (x : Empty) : P x ↔ Q x := nomatch x

/-- Every predicate on `Unit` is constant. -/
theorem unit_pred_eq_const (P : Unit → Prop) : P = fun _ => P () := rfl

/-- `Unit → Prop` is isomorphic to `Prop`. -/
def unit_pred_iso_prop : Iso (Unit → Prop) Prop :=
  ⟨fun P => P (), fun p _ => p, fun P => (unit_pred_eq_const P).symm, fun _ => rfl⟩

/-- `Potential (fun _ : Unit => p)` is isomorphic to `PLift p`. -/
def unit_potential_iso_plift (p : Prop) : Iso (Potential (fun _ : Unit => p)) (PLift p) :=
  ⟨fun s => ⟨s.2⟩, fun h => ⟨(), h.down⟩, fun ⟨(), _⟩ => rfl, fun _ => rfl⟩

/-! ## `(p ↔ False) ∨ (p ↔ True)` -/

/-- `(∀ p, (p ↔ False) ∨ (p ↔ True)) ↔ (∀ p, p ∨ ¬ p)`. No axioms. -/
theorem iff_false_or_iff_true_iff_em :
    (∀ p : Prop, (p ↔ False) ∨ (p ↔ True)) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h p).elim (fun e => Or.inr e.1) (fun e => Or.inl (e.2 trivial)),
   fun em p => (em p).elim (fun hp => Or.inr ⟨fun _ => trivial, fun _ => hp⟩)
                           (fun hn => Or.inl ⟨hn, False.elim⟩)⟩

/-- `¬ (¬ (p ↔ False) ∧ ¬ (p ↔ True))`. No axioms. -/
theorem not_neither_iff_false_nor_iff_true (p : Prop) : ¬ (¬ (p ↔ False) ∧ ¬ (p ↔ True)) :=
  fun ⟨hf, ht⟩ =>
    have hnp : ¬ p := fun hp => ht ⟨fun _ => trivial, fun _ => hp⟩
    hf ⟨hnp, False.elim⟩

/-- `¬¬ ((p ↔ False) ∨ (p ↔ True))`. No axioms. -/
theorem not_not_iff_false_or_iff_true (p : Prop) : ¬¬ ((p ↔ False) ∨ (p ↔ True)) :=
  fun h => not_neither_iff_false_nor_iff_true p ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩

/-- If every proposition `p` with `¬¬p ↔ p` satisfies `p ↔ False` or `p ↔ True`, then every
proposition is refuted or doubly refuted (weak excluded middle). No axioms. -/
theorem stable_iff_false_or_true_imp_wem
    (h : ∀ p : Prop, (¬¬ p ↔ p) → (p ↔ False) ∨ (p ↔ True)) : ∀ q : Prop, ¬ q ∨ ¬¬ q :=
  fun q => (h (¬ q) not_not_not).elim (fun e => Or.inr e.1) (fun e => Or.inl (e.2 trivial))

end Potentiality
