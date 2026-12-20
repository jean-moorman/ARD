import Distinction.«08_PotentialityIsInTensionAtTheOneHalfCommaZeroWeld»

/-!
# 09 — Six forward couplings and a return flow

For a piece of becoming `X` and the rest of becoming `Y`, the six forward couplings are
`Empty → Empty`, `Empty → X`, `X → Unit`, `Empty → Unit`, `X → X` (internal self-relation) and
`X → Y` (external self-relation). The return flow is `Unit → Unit`.

* `Forced A B`: some map `A → B` exists and any two agree pointwise.
* `Empty → Empty`, `Empty → X`, `X → Unit` and `Empty → Unit` are forced for every `X`.
* `X → X` is always inhabited by `id` (`nonempty_internal`), and forced iff `X` is a
  subsingleton (`forced_internal_iff`).
* `X → Y` is not forced in general: `Unit → Empty` has no map (`not_forced_unit_empty`) and
  `Unit → Bool` has two different ones (`not_forced_unit_bool`).
* Forced couplings absorb the external one (`path_from_empty`, `path_to_unit`).
* The return flow `Unit → Unit` is forced (`forced_unit_unit`). Like `Empty → Empty`, it has
  exactly one element up to pointwise agreement, namely `id` (`unit_endo_ext_eq_id`,
  `Distinction.empty_endo_eq_id`). It is not isomorphic to `Unit → Empty`
  (`not_iso_unit_endo_unit_fun_empty`): one is inhabited, the other is not.
* Reducing `Unit → Unit` by `p` yields `p`: `unitEndoReduce` and `unitEndoUnreduce` are inverse,
  exactly in one direction and pointwise in the other (`reduce_unreduce`,
  `unreduce_reduce_ext`). Reducing it by `False` yields a type isomorphic to `Unit → Empty`
  (`unit_endo_false_potential_iso`).
  There is no map `Unit → Empty` (`Potentiality.unit_to_empty_imp_false`): the return reaches
  `Unit → Empty` by reduction, not by a map.
* In the binary of 06, the forced couplings, the internal one and the return flow are inhabited
  (`value_couplings`); the return flow fully reduced, `Unit → Empty`, is not
  (`value_unit_to_empty`).

No axioms are used in this module. The equality-of-functions forms
(`unit_endo_iso_empty_endo`, `unit_endo_potential_iso_plift`) are in
`Distinction.Extensional`.
-/

namespace Distinction

open Potentiality

universe u v

/-- Some map `A → B` exists, and any two agree pointwise. -/
def Forced (A : Sort u) (B : Sort v) : Prop := ∃ f : A → B, ∀ g : A → B, ∀ a, g a = f a

/-- `Forced A B` unfolds to its defining statement. -/
theorem forced_def (A : Sort u) (B : Sort v) :
    Forced A B = ∃ f : A → B, ∀ g : A → B, ∀ a, g a = f a := rfl

/-! ## Forward couplings -/

/-- `Empty → X` is forced. -/
theorem forced_empty (X : Sort u) : Forced Empty X :=
  ⟨(fun e => nomatch e), fun _ e => nomatch e⟩

/-- `X → Unit` is forced. -/
theorem forced_unit (X : Sort u) : Forced X Unit := ⟨fun _ => (), fun _ _ => rfl⟩

/-- `Empty → Empty` is forced. -/
theorem forced_empty_empty : Forced Empty Empty := forced_empty Empty

/-- `Empty → Unit` is forced. -/
theorem forced_empty_unit : Forced Empty Unit := forced_empty Unit

/-- Internal self-relation is always inhabited, by `id`. -/
theorem nonempty_internal (X : Sort u) : Nonempty (X → X) := ⟨id⟩

/-- Internal self-relation is forced iff `X` is a subsingleton. -/
theorem forced_internal_iff (X : Sort u) : Forced X X ↔ Subsingleton X :=
  ⟨fun ⟨_, hf⟩ => ⟨fun x y => (hf (fun _ => x) y).trans (hf (fun _ => y) y).symm⟩,
   fun ⟨h⟩ => ⟨id, fun g x => h (g x) x⟩⟩

/-- External self-relation can be empty. -/
theorem not_forced_unit_empty : ¬ Forced Unit Empty := fun ⟨f, _⟩ => nomatch f ()

/-- External self-relation can have two different maps. -/
theorem not_forced_unit_bool : ¬ Forced Unit Bool := fun ⟨_, hf⟩ =>
  Bool.noConfusion ((hf (fun _ => true) ()).trans (hf (fun _ => false) ()).symm)

/-- `Empty → X → Y` agrees with `Empty → Y`. -/
theorem path_from_empty {X : Sort u} {Y : Sort v} (h : X → Y) (e : Empty) :
    h ((fun e => nomatch e : Empty → X) e) = (fun e => nomatch e : Empty → Y) e :=
  nomatch e

/-- `X → Y → Unit` agrees with `X → Unit`. -/
theorem path_to_unit {X : Sort u} {Y : Sort v} (h : X → Y) (x : X) :
    (fun _ : Y => ()) (h x) = (fun _ : X => ()) x :=
  rfl

/-! ## The return flow -/

/-- The return flow `Unit → Unit` is forced. -/
theorem forced_unit_unit : Forced Unit Unit := forced_unit Unit

/-- Every map `Unit → Unit` agrees with `id` pointwise. No axioms. -/
theorem unit_endo_ext_eq_id (f : Unit → Unit) (t : Unit) : f t = id t := rfl

/-- `Unit → Unit` is not isomorphic to `Unit → Empty`. No axioms. -/
theorem not_iso_unit_endo_unit_fun_empty : Iso (Unit → Unit) (Unit → Empty) → False :=
  fun i => nomatch (i.toFun id ())

/-- Reduce `Unit → Unit` by `p`: keep the content `p`. -/
def unitEndoReduce (p : Prop) : Potential (fun _ : Unit → Unit => p) → PLift p :=
  fun s => ⟨s.property⟩

/-- Host the content `p` back in `Unit → Unit`. -/
def unitEndoUnreduce (p : Prop) : PLift p → Potential (fun _ : Unit → Unit => p) :=
  fun h => ⟨id, h.down⟩

/-- Hosting then reducing returns the content exactly. No axioms. -/
theorem reduce_unreduce (p : Prop) (h : PLift p) :
    unitEndoReduce p (unitEndoUnreduce p h) = h := rfl

/-- Reducing then hosting returns the map pointwise. No axioms. -/
theorem unreduce_reduce_ext (p : Prop) (s : Potential (fun _ : Unit → Unit => p)) (t : Unit) :
    (unitEndoUnreduce p (unitEndoReduce p s)).val t = s.val t := rfl

/-- Reducing `Unit → Unit` by `False` yields a type isomorphic to `Unit → Empty`. No axioms. -/
def unit_endo_false_potential_iso :
    Iso (Potential (fun _ : Unit → Unit => False)) (Unit → Empty) :=
  ⟨fun s => s.property.elim, fun f => (nomatch f ()), fun s => s.property.elim,
   fun f => (nomatch f ())⟩

/-! ## The couplings in the binary -/

open Code in
/-- In the binary, the forced couplings, the internal one and the return flow are inhabited. -/
theorem value_couplings (x : Code) :
    (arrow empty empty).value = true ∧ (arrow empty x).value = true ∧
    (arrow x unitCode).value = true ∧ (arrow empty unitCode).value = true ∧
    (arrow x x).value = true ∧ (arrow unitCode unitCode).value = true :=
  ⟨rfl, value_arrow_empty x, value_arrow_unitCode x, rfl, value_arrow_self x,
   value_arrow_unitCode unitCode⟩

open Code in
/-- In the binary, the fully reduced return flow `Unit → Empty` is empty. -/
theorem value_unit_to_empty : (arrow unitCode empty).value = false := rfl

end Distinction
