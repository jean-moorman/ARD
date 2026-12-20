import Potentiality.«02_SubsingletonsAreUndifferentiatedAndOnlyMapToSelf»

/-!
# 03 — `Empty`, `Unit`, `False`, `True`

* `False` is isomorphic to `Empty` and `True` to `Unit`. Every `p : Prop` satisfies
  `False → p` and `p → True`.
* `Nonempty α = False` when `α` is empty and `Nonempty α = True` when `α` is inhabited.
* Every predicate on `Empty` holds everywhere, and any two are equal. Every predicate on `Unit`
  is constant; `Unit → Prop` is isomorphic to `Prop`, and `Potential (fun _ : Unit => p)` is
  isomorphic to `PLift p`.
* `∀ p : Prop, p = False ∨ p = True` is equivalent to `∀ p, p ∨ ¬ p`. Without that assumption,
  no `p` satisfies `p ≠ False ∧ p ≠ True`, and `¬¬ (p = False ∨ p = True)` holds for every `p`.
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

/-- If `α` is empty, `Nonempty α = False`. -/
theorem nonempty_eq_false {α : Sort u} (h : α → False) : Nonempty α = False :=
  propext ⟨fun ⟨a⟩ => h a, False.elim⟩

/-- If `α` is inhabited, `Nonempty α = True`. -/
theorem nonempty_eq_true {α : Sort u} (a : α) : Nonempty α = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨a⟩⟩

/-! ## Predicates on `Empty` and `Unit` -/

/-- Every predicate on `Empty` holds everywhere. -/
theorem empty_forall_pred (P : Empty → Prop) : ∀ x, P x := fun x => nomatch x

/-- Any two predicates on `Empty` are equal. -/
theorem empty_pred_eq (P Q : Empty → Prop) : P = Q := funext fun x => nomatch x

/-- Every predicate on `Unit` is constant. -/
theorem unit_pred_eq_const (P : Unit → Prop) : P = fun _ => P () :=
  funext fun () => rfl

/-- `Unit → Prop` is isomorphic to `Prop`. -/
def unit_pred_iso_prop : Iso (Unit → Prop) Prop :=
  ⟨fun P => P (), fun p _ => p, fun P => (unit_pred_eq_const P).symm, fun _ => rfl⟩

/-- `Potential (fun _ : Unit => p)` is isomorphic to `PLift p`. -/
def unit_potential_iso_plift (p : Prop) : Iso (Potential (fun _ : Unit => p)) (PLift p) :=
  ⟨fun s => ⟨s.2⟩, fun h => ⟨(), h.down⟩, fun ⟨(), _⟩ => rfl, fun _ => rfl⟩

/-! ## `p = False ∨ p = True` -/

/-- `(∀ p, p = False ∨ p = True) ↔ (∀ p, p ∨ ¬ p)`. -/
theorem eq_false_or_eq_true_iff_em :
    (∀ p : Prop, p = False ∨ p = True) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h p).elim (fun e => Or.inr (cast e)) (fun e => Or.inl (cast e.symm trivial)),
   fun em p => (em p).elim (fun hp => Or.inr (propext ⟨fun _ => trivial, fun _ => hp⟩))
                           (fun hn => Or.inl (propext ⟨hn, False.elim⟩))⟩

/-- `¬ (p ≠ False ∧ p ≠ True)`. -/
theorem not_ne_false_and_ne_true (p : Prop) : ¬ (p ≠ False ∧ p ≠ True) :=
  fun ⟨hf, ht⟩ =>
    have hnp : ¬ p := fun hp => ht (propext ⟨fun _ => trivial, fun _ => hp⟩)
    hf (propext ⟨hnp, False.elim⟩)

/-- `¬¬ (p = False ∨ p = True)`. -/
theorem not_not_eq_false_or_eq_true (p : Prop) : ¬¬ (p = False ∨ p = True) :=
  fun h => not_ne_false_and_ne_true p ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩

/-- If every proposition `p` with `(¬¬p) = p` equals `False` or `True`, then every proposition is
refuted or doubly refuted (weak excluded middle). -/
theorem stable_eq_false_or_true_imp_wem
    (h : ∀ p : Prop, (¬¬ p) = p → p = False ∨ p = True) : ∀ q : Prop, ¬ q ∨ ¬¬ q :=
  fun q => (h (¬ q) (propext not_not_not)).elim
    (fun e => Or.inr fun hn => cast e hn)
    (fun e => Or.inl (cast e.symm trivial))

end Potentiality
