import Potentiality

/-!
# 05 — `Empty → Empty` is the first type built from `Empty` on which a predicate can exclude a point

* Every map `Empty → Empty` agrees with `id` pointwise, and any two agree pointwise: extensionally
  `Empty → Empty` has exactly one element (`empty_endo_eq_id`, `empty_endo_ext_unique`). Its
  equality-of-functions forms (terminal, `≅ Unit`) are in `Distinction.Extensional`.
* `Reducible α`: some predicate on `α` fails at some point of `α` (`reducible_def`). This holds
  iff `α` is inhabited (`reducible_iff_nonempty`); on an empty domain every predicate holds
  everywhere (`forall_pred_holds_iff`, `not_reducible_iff`).
* The outward order compares types by `Reducible`: `Outward X Y ↔ (Reducible X → Reducible Y)`
  (`outward_iff_reducible`). Equivalently it is `Refines` between the predicates
  `fun _ : Unit => Nonempty X` and `fun _ : Unit => Nonempty Y` (`outward_iff_refines_unit`).
  `Empty` is outward-greatest (`Potentiality.outward_empty`); `Empty → Empty` is
  outward-least: `Outward (Empty → Empty) Y ↔ Nonempty Y`.
* Two points are distinct iff some predicate holds at one and fails at the other
  (`ne_iff_exists_pred`).
* `Code` is the syntax of types built from `Empty` by `→`; `Code.Sub c d` says `c` occurs in
  `d`. Every code other than `empty` contains `arrow empty empty`
  (`Code.sub_arrow_empty_empty`), so every code whose type is `Reducible` contains it
  (`Code.sub_of_reducible`). Its type is `Reducible`, and no code occurring in it other than
  itself has a `Reducible` type (`Code.arrow_empty_empty_first_reducible`). `empty` itself is
  already a subsingleton. (Sizes of codes are measured in module 18, after `Nat`.)
* Reducing `Empty → Empty` by `False` excludes `id` and gives a type isomorphic to `Empty`
  (`emptyEndoFalseIso`); reducing it by `p` keeps exactly `p` (`emptyEndoReduce`,
  `emptyEndoUnreduce`, inverse exactly one way and pointwise the other).

No axioms. No declaration here uses `Nat`, directly or through compiled `match` terms (checked by
`scripts/NatFree.lean`); Lean's auto-generated `Code.ctorIdx` and `sizeOf` lemmas are `Nat`-valued
but unused.
-/

namespace Distinction

open Potentiality

universe u v

/-- Every map `Empty → Empty` agrees with `id` pointwise. No axioms. -/
theorem empty_endo_eq_id (f : Empty → Empty) (e : Empty) : f e = id e := nomatch e

/-- Any two maps `Empty → Empty` agree pointwise. No axioms. -/
theorem empty_endo_ext_unique (f g : Empty → Empty) (e : Empty) : f e = g e := nomatch e

/-- `Empty → Empty` is outward-above `Y` iff `Y` is inhabited. No axioms. -/
theorem outward_empty_endo_iff (Y : Sort v) : Outward (Empty → Empty) Y ↔ Nonempty Y :=
  (outward_iff _ Y).trans ⟨fun h => h id, fun h _ => h⟩

/-- Every type is outward-above `Empty → Empty`. No axioms. -/
theorem outward_to_empty_endo (X : Sort u) : Outward X (Empty → Empty) :=
  fun _ g _ => g id

/-! ## Predicates that exclude a point -/

/-- Some predicate on `α` fails at some point of `α`. -/
def Reducible (α : Sort u) : Prop := ∃ P : α → Prop, ∃ a, ¬ P a

/-- `Reducible α` unfolds to its defining statement. -/
theorem reducible_def (α : Sort u) : Reducible α = ∃ P : α → Prop, ∃ a, ¬ P a := rfl

/-- A predicate on `α` can exclude a point iff `α` has a point. No axioms. -/
theorem reducible_iff_nonempty (α : Sort u) : Reducible α ↔ Nonempty α :=
  ⟨fun ⟨_, a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨fun _ => False, a, id⟩⟩

/-- No predicate on `α` excludes a point iff `α` is empty. No axioms. -/
theorem not_reducible_iff (α : Sort u) : ¬ Reducible α ↔ (α → False) :=
  ⟨fun h a => h ⟨fun _ => False, a, id⟩, fun h ⟨_, a, _⟩ => h a⟩

/-- Every predicate holds everywhere on `α` iff `α` is empty. No axioms. -/
theorem forall_pred_holds_iff (α : Sort u) : (∀ (P : α → Prop) a, P a) ↔ (α → False) :=
  ⟨fun h a => h (fun _ => False) a, fun h _ a => (h a).elim⟩

/-- The outward order compares types by whether a predicate can exclude a point. No axioms. -/
theorem outward_iff_reducible (X : Sort u) (Y : Sort v) :
    Outward X Y ↔ (Reducible X → Reducible Y) :=
  (outward_iff X Y).trans
    ⟨fun h ⟨_, x, _⟩ => (reducible_iff_nonempty Y).2 (h x),
     fun h x => (reducible_iff_nonempty Y).1 (h ⟨fun _ => False, x, id⟩)⟩

/-- The outward order is `Refines` between the predicates on `Unit` given by inhabitation.
No axioms. -/
theorem outward_iff_refines_unit (X : Sort u) (Y : Sort v) :
    Outward X Y ↔ Refines (fun _ : Unit => Nonempty X) (fun _ : Unit => Nonempty Y) :=
  (outward_iff X Y).trans ⟨fun h _ ⟨x⟩ => h x, fun h x => h () ⟨x⟩⟩

/-- Two points are distinct iff some predicate holds at the first and fails at the second.
No axioms. -/
theorem ne_iff_exists_pred {α : Sort u} (x y : α) : x ≠ y ↔ ∃ P : α → Prop, P x ∧ ¬ P y :=
  ⟨fun h => ⟨(· = x), rfl, fun e => h e.symm⟩, fun ⟨_, hx, hy⟩ e => hy (e ▸ hx)⟩

/-! ## Types built from `Empty` by `→` -/

/-- Syntax of types built from `Empty` by `→`. -/
inductive Code : Type where
  | empty : Code
  | arrow : Code → Code → Code

namespace Code

/-- The type a code denotes. -/
def eval : Code → Type
  | empty => Empty
  | arrow a b => a.eval → b.eval

/-- `Sub c d`: the code `c` occurs in the code `d`. -/
inductive Sub : Code → Code → Prop
  | refl (c : Code) : Sub c c
  | left {c a : Code} (b : Code) : Sub c a → Sub c (arrow a b)
  | right {c b : Code} (a : Code) : Sub c b → Sub c (arrow a b)

/-- Every code other than `empty` contains `arrow empty empty`. No axioms. Written with the
eliminators and `Code.noConfusion`, so that no compiled `match` brings in `Nat`. -/
theorem sub_arrow_empty_empty : ∀ c : Code, c ≠ empty → Sub (arrow empty empty) c := fun c =>
  Code.rec (motive := fun c => c ≠ empty → Sub (arrow empty empty) c)
    (fun h => absurd rfl h)
    (fun a b iha ihb _ =>
      Code.casesOn
        (motive := fun a' => (a' ≠ empty → Sub (arrow empty empty) a') →
          Sub (arrow empty empty) (arrow a' b)) a
        (fun _ =>
          Code.casesOn
            (motive := fun b' => (b' ≠ empty → Sub (arrow empty empty) b') →
              Sub (arrow empty empty) (arrow empty b')) b
            (fun _ => Sub.refl _)
            (fun _ _ ihb' => Sub.right _ (ihb' (fun e => Code.noConfusion e)))
            ihb)
        (fun _ _ iha' => Sub.left _ (iha' (fun e => Code.noConfusion e)))
        iha)
    c

/-- Only `empty` occurs in `empty`. -/
theorem sub_empty_of_eq {c d : Code} (h : Sub c d) : d = empty → c = empty :=
  Sub.casesOn (motive := fun d _ => d = empty → c = empty) h
    id (fun _ _ e => Code.noConfusion e) (fun _ _ e => Code.noConfusion e)

/-- Only itself and `empty` occur in `arrow empty empty`. -/
theorem sub_arrow_empty_empty_cases_of_eq {c d : Code} (h : Sub c d) :
    d = arrow empty empty → c = arrow empty empty ∨ c = empty :=
  Sub.casesOn (motive := fun d _ => d = arrow empty empty → c = arrow empty empty ∨ c = empty) h
    Or.inl
    (fun _ h' e => Or.inr (sub_empty_of_eq h' (Code.arrow.inj e).1))
    (fun _ h' e => Or.inr (sub_empty_of_eq h' (Code.arrow.inj e).2))

/-- The codes occurring in `arrow empty empty` are itself and `empty`. No axioms. -/
theorem sub_arrow_empty_empty_cases {c : Code} (h : Sub c (arrow empty empty)) :
    c = arrow empty empty ∨ c = empty :=
  sub_arrow_empty_empty_cases_of_eq h rfl

/-- No predicate on the type of `empty` excludes a point. No axioms. -/
theorem not_reducible_eval_empty : ¬ Reducible (empty : Code).eval :=
  (not_reducible_iff _).2 fun x => nomatch x

/-- Every code whose type is `Reducible` contains `arrow empty empty`. No axioms. -/
theorem sub_of_reducible {c : Code} (h : Reducible c.eval) : Sub (arrow empty empty) c :=
  sub_arrow_empty_empty c fun e => not_reducible_eval_empty (e ▸ h)

/-- The type of `arrow empty empty` is `Reducible`, and the type of no other code occurring in
it is. No axioms. -/
theorem arrow_empty_empty_first_reducible :
    Reducible (arrow empty empty).eval ∧
      ∀ c, Sub c (arrow empty empty) → c ≠ arrow empty empty → ¬ Reducible c.eval :=
  ⟨⟨fun _ => False, id, id⟩, fun c hs hne =>
    (sub_arrow_empty_empty_cases hs).elim (fun e => absurd e hne)
      (fun e h => not_reducible_eval_empty (e ▸ h))⟩

/-- `empty` already denotes a subsingleton. -/
theorem eval_empty_subsingleton : ∀ x y : (empty : Code).eval, x = y := fun x => nomatch x

end Code

/-! ## Reducing `Empty → Empty` -/

/-- Reducing `Empty → Empty` by `False` gives a type isomorphic to `Empty`. No axioms. -/
def emptyEndoFalseIso : Iso (Potential (fun _ : Empty → Empty => False)) Empty :=
  ⟨fun s => s.2.elim, (fun e => nomatch e), fun s => s.2.elim, (fun e => nomatch e)⟩

/-- `False` excludes `id` from `Empty → Empty`. -/
theorem false_excludes_empty_endo_id : ¬ (fun _ : Empty → Empty => False) id := id

/-- Reduce `Empty → Empty` by `p`: keep the content `p`. -/
def emptyEndoReduce (p : Prop) : Potential (fun _ : Empty → Empty => p) → PLift p :=
  fun s => ⟨s.property⟩

/-- Host the content `p` back in `Empty → Empty`, at `id`. -/
def emptyEndoUnreduce (p : Prop) : PLift p → Potential (fun _ : Empty → Empty => p) :=
  fun h => ⟨id, h.down⟩

/-- Hosting then reducing returns the content exactly. No axioms. -/
theorem emptyEndo_reduce_unreduce (p : Prop) (h : PLift p) :
    emptyEndoReduce p (emptyEndoUnreduce p h) = h := rfl

/-- Reducing then hosting returns the map pointwise. No axioms. -/
theorem emptyEndo_unreduce_reduce_ext (p : Prop) (s : Potential (fun _ : Empty → Empty => p))
    (e : Empty) : (emptyEndoUnreduce p (emptyEndoReduce p s)).val e = s.val e := nomatch e

end Distinction
