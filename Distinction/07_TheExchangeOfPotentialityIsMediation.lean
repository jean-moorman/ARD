import Distinction.«06_TheEndsOfPotentialityAreTheMinimalBinary»

/-!
# 07 — Reversal-crossings

`Prop` carries two orders:
* the isometric register: `p` below `q` when `p → q` (the refinement order);
* the radial register: `p` above `q` when `Outward p q` (the outward order).
By `Potentiality.outward_prop_iff` the radial register is the reverse of the isometric one.

`ReversalCrossing f` says `f` carries the isometric order into the radial order:
`(p → q) → Outward (f q) (f p)`. This is the same as `f` reversing implication
(`reversalCrossing_iff`). Every `(· → r)` is one (`reversalCrossing_imp`); negation is the case
`r = False` (`reversalCrossing_not`).

* `(· → r)` is its own Galois partner: `(p → (q → r)) ↔ (q → (p → r))` (`imp_comm_iff`).
* Two reversal-crossings compose to a map that preserves each register (`comp_monotone`). For
  `(· → r)` applied twice, the result is inflationary (`imp_imp_of`) and stabilizes at the third
  application (`imp_imp_imp_iff`).
* A reversal-crossing sends `True`, the isometric top, to the radial top of its image, and
  `False` to the radial bottom of its image (`outward_true_image`, `outward_image_false`).
  Negation sends the inward mode's target `True` to the outward mode's source `False`, and back.

No axioms are used in this module.
-/

namespace Distinction

open Potentiality

/-- `f` carries the isometric order into the radial order. -/
def ReversalCrossing (f : Prop → Prop) : Prop :=
  ∀ p q : Prop, (p → q) → Outward (f q) (f p)

/-- `ReversalCrossing f` unfolds to its defining statement. -/
theorem reversalCrossing_def (f : Prop → Prop) :
    ReversalCrossing f = ∀ p q : Prop, (p → q) → Outward (f q) (f p) := rfl

/-- Crossing into the radial register is the same as reversing implication. -/
theorem reversalCrossing_iff (f : Prop → Prop) :
    ReversalCrossing f ↔ ∀ p q : Prop, (p → q) → (f q → f p) :=
  ⟨fun h p q hpq => (outward_prop_iff _ _).1 (h p q hpq),
   fun h p q hpq => (outward_prop_iff _ _).2 (h p q hpq)⟩

/-- `(· → r)` is a reversal-crossing. -/
theorem reversalCrossing_imp (r : Prop) : ReversalCrossing (· → r) :=
  (reversalCrossing_iff _).2 fun _ _ hpq hq hp => hq (hpq hp)

/-- Negation is a reversal-crossing. -/
theorem reversalCrossing_not : ReversalCrossing Not := reversalCrossing_imp False

/-- `(· → r)` is its own Galois partner. -/
theorem imp_comm_iff (p q r : Prop) : (p → (q → r)) ↔ (q → (p → r)) :=
  ⟨fun h hq hp => h hp hq, fun h hp hq => h hq hp⟩

/-- Two reversal-crossings compose to a map preserving each register. -/
theorem comp_monotone {f g : Prop → Prop} (hf : ReversalCrossing f) (hg : ReversalCrossing g)
    {p q : Prop} (h : p → q) : f (g p) → f (g q) :=
  (reversalCrossing_iff f).1 hf (g q) (g p) ((reversalCrossing_iff g).1 hg p q h)

/-- Applying `(· → r)` twice is inflationary. -/
theorem imp_imp_of {p : Prop} (r : Prop) (hp : p) : (p → r) → r := fun h => h hp

/-- Applying `(· → r)` three times is the same as applying it once. -/
theorem imp_imp_imp_iff (p r : Prop) : (((p → r) → r) → r) ↔ (p → r) :=
  ⟨fun h hp => h fun k => k hp, fun h k => k h⟩

/-- A reversal-crossing sends `True` to the radial top of its image. -/
theorem outward_true_image {f : Prop → Prop} (hf : ReversalCrossing f) (p : Prop) :
    Outward (f True) (f p) :=
  hf p True fun _ => trivial

/-- A reversal-crossing sends `False` to the radial bottom of its image. -/
theorem outward_image_false {f : Prop → Prop} (hf : ReversalCrossing f) (p : Prop) :
    Outward (f p) (f False) :=
  hf False p False.elim

/-- Negation sends `True` to `False`. -/
theorem not_true_iff : (¬ True) ↔ False := ⟨fun h => h trivial, False.elim⟩

/-- Negation sends `False` to `True`. -/
theorem not_false_iff : (¬ False) ↔ True := ⟨fun _ => trivial, fun _ h => h⟩

end Distinction
