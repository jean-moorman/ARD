import Distinction.«09_SelfRelationHasSixForwardCouplingsAndAReturnFlow»

/-!
# What `funext` adds to 05–09

Modules 05–09 use no axioms. Each statement below asserts an *equality of functions*, which is
exactly what `funext` (from `Quot.sound`) provides; each has an axiom-free extensional form in
05–09, named in its docstring.

* `Code.eq_of_extEq`: extensional equality on a code is equality.
* `Code.eval_subsingleton`, `Code.isoUnitOfValueTrue`, `Code.isTerminal_eval_iff` (06).
* `empty_endo_isTerminal`, `empty_fun_empty_iso_unit_id` (05).
* `unit_endo_iso_empty_endo`, `unit_endo_potential_iso_plift` (09).
-/

namespace Distinction

open Potentiality

namespace Code

/-- Extensional equality on a code is equality (uses `funext`). -/
theorem eq_of_extEq : ∀ (c : Code) (x y : c.eval), ExtEq c x y → x = y
  | empty, x, _, _ => nomatch x
  | arrow _ b, f, g, h => funext fun x => eq_of_extEq b (f x) (g x) (h x)

/-- Every code denotes a subsingleton. Extensional form: `eval_extEq`. -/
theorem eval_subsingleton (c : Code) (x y : c.eval) : x = y :=
  eq_of_extEq c x y (eval_extEq c x y)

/-- `c.eval ≅ Unit` when `c.value = true`. Extensional form: `toEval`, `eval_extEq`. -/
def isoUnitOfValueTrue {c : Code} (h : c.value = true) : Iso c.eval Unit :=
  ⟨fun _ => (), fun _ => toEval h, fun x => eval_subsingleton c _ x, fun () => rfl⟩

/-- A code denotes a terminal type iff its value is `true`. Extensional form:
`maps_into_eval_of_value_true`. -/
theorem isTerminal_eval_iff.{w} (c : Code) : IsTerminal.{_, w} c.eval ↔ c.value = true :=
  (isTerminal_iff _).trans
    ⟨fun ⟨hn, _⟩ => (value_eq_true_iff_nonempty c).2 hn,
     fun h => ⟨⟨toEval h⟩, ⟨eval_subsingleton c⟩⟩⟩

end Code

/-- `Empty → Empty` is terminal. Extensional form: `empty_endo_eq_id`, `empty_endo_ext_unique`. -/
theorem empty_endo_isTerminal.{w} : IsTerminal.{_, w} (Empty → Empty) :=
  (isTerminal_iff _).2 ⟨⟨id⟩, ⟨fun _ _ => funext (fun e => nomatch e)⟩⟩

/-- The isomorphism `(Empty → Empty) ≅ Unit` sends `id` to `()`. -/
theorem empty_fun_empty_iso_unit_id : empty_fun_empty_iso_unit.toFun id = () := rfl

/-- `Unit → Unit` is isomorphic to `Empty → Empty`. Extensional form: `unit_endo_ext_eq_id`,
`empty_endo_eq_id`. -/
def unit_endo_iso_empty_endo : Iso (Unit → Unit) (Empty → Empty) :=
  ⟨fun _ => id, fun _ => id, fun _ => funext fun () => rfl, fun _ => funext (fun e => nomatch e)⟩

/-- Reducing `Unit → Unit` by `p` yields `PLift p`. Extensional form: `reduce_unreduce`,
`unreduce_reduce_ext`. -/
def unit_endo_potential_iso_plift (p : Prop) :
    Iso (Potential (fun _ : Unit → Unit => p)) (PLift p) :=
  ⟨unitEndoReduce p, unitEndoUnreduce p,
   fun s => Subtype.ext (funext fun t => unreduce_reduce_ext p s t), reduce_unreduce p⟩

end Distinction
