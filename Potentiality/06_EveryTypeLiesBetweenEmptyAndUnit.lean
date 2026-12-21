import Potentiality.«05_IncompatibilityEntailmentIsDoubleNegatedRefinement»

/-!
# 06 — Every type lies on `Empty → X → Unit`

* For every `X` there are maps `Empty → X` and `X → Unit`, each unique pointwise, and their
  composite agrees pointwise with `Empty.elim : Empty → Unit` (`factorization`).
* The first map is an isomorphism iff `X` is empty (`nonempty_iso_empty_iff`); the second is an
  isomorphism iff `X` is an inhabited subsingleton (`nonempty_iso_unit_iff`).
* On `Prop`: `PLift p ≅ Empty` iff `¬ p`, and `PLift p ≅ Unit` iff `p`. No `PLift p` is
  provably isomorphic to neither (`not_neither_plift`).

No axioms are used in this module.
-/

namespace Potentiality

universe u

/-- Every `X` lies on `Empty → X → Unit`: both maps exist, are unique pointwise, and compose
to `Empty.elim` pointwise. -/
theorem factorization (X : Sort u) :
    ∃ (f : Empty → X) (g : X → Unit),
      (∀ e, g (f e) = (Empty.elim e : Unit)) ∧
      (∀ f' : Empty → X, ∀ e, f' e = f e) ∧
      (∀ g' : X → Unit, ∀ x, g' x = g x) :=
  ⟨Empty.elim, fun _ => (), (fun e => nomatch e), (fun _ e => nomatch e), fun _ _ => rfl⟩

/-- `X ≅ Empty` iff `X` is empty. -/
theorem nonempty_iso_empty_iff (X : Sort u) : Nonempty (Iso X Empty) ↔ (X → False) :=
  ⟨fun ⟨i⟩ x => (nomatch i.toFun x),
   fun h => ⟨⟨fun x => (h x).elim, (fun e => nomatch e), fun x => (h x).elim,
     (fun e => nomatch e)⟩⟩⟩

/-- `X ≅ Unit` iff `X` is an inhabited subsingleton. -/
theorem nonempty_iso_unit_iff (X : Sort u) :
    Nonempty (Iso X Unit) ↔ Nonempty X ∧ Subsingleton X :=
  ⟨fun ⟨i⟩ => ⟨⟨i.invFun ()⟩, ⟨fun a b => (i.left_inv a).symm.trans
      ((congrArg i.invFun (rfl : i.toFun a = i.toFun b)).trans (i.left_inv b))⟩⟩,
   fun ⟨⟨t⟩, ⟨hs⟩⟩ => ⟨⟨fun _ => (), fun _ => t, fun t' => hs t t', fun () => rfl⟩⟩⟩

/-- `PLift p ≅ Empty` iff `¬ p`. -/
theorem plift_iso_empty_iff (p : Prop) : Nonempty (Iso (PLift p) Empty) ↔ ¬ p :=
  (nonempty_iso_empty_iff _).trans ⟨fun h hp => h ⟨hp⟩, fun h ⟨hp⟩ => h hp⟩

/-- `PLift p ≅ Unit` iff `p`. -/
theorem plift_iso_unit_iff (p : Prop) : Nonempty (Iso (PLift p) Unit) ↔ p :=
  (nonempty_iso_unit_iff _).trans
    ⟨fun ⟨⟨⟨hp⟩⟩, _⟩ => hp, fun hp => ⟨⟨⟨hp⟩⟩, ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩⟩⟩

/-- No `PLift p` is provably isomorphic to neither `Empty` nor `Unit`. -/
theorem not_neither_plift (p : Prop) :
    ¬ (¬ Nonempty (Iso (PLift p) Empty) ∧ ¬ Nonempty (Iso (PLift p) Unit)) :=
  fun ⟨h₁, h₂⟩ => h₁ ((plift_iso_empty_iff p).2 fun hp => h₂ ((plift_iso_unit_iff p).2 hp))

/-- Every proposition is isomorphic to `Empty` or to `Unit` iff excluded middle holds. -/
theorem prop_iso_empty_or_unit_iff_em :
    (∀ X : Prop, Nonempty (Iso X Empty) ∨ Nonempty (Iso X Unit)) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h p).elim (fun e => Or.inr ((nonempty_iso_empty_iff p).1 e))
                         (fun u => Or.inl (((nonempty_iso_unit_iff p).1 u).1.elim id)),
   fun em X => (em X).elim
     (fun hx => Or.inr ((nonempty_iso_unit_iff X).2 ⟨⟨hx⟩, ⟨fun _ _ => rfl⟩⟩))
     (fun hn => Or.inl ((nonempty_iso_empty_iff X).2 hn))⟩

end Potentiality
