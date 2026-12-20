import Potentiality

/-!
# 05 — `Empty → Empty` is the shortest construction from `Empty` that is inhabited

* Every map `Empty → Empty` agrees with `id` pointwise, and any two agree pointwise: extensionally
  `Empty → Empty` has exactly one element (`empty_endo_eq_id`, `empty_endo_ext_unique`). Its
  equality-of-functions forms (terminal, `≅ Unit`) are in `Distinction.Extensional`.
* `Empty` is outward-greatest (`Potentiality.forall_outward_iff`); `Empty → Empty` is
  outward-least: `Outward (Empty → Empty) Y ↔ Nonempty Y` (no axioms).
* `Code` is the syntax of types built from `Empty` by `→`, and `Code.size` counts its symbols.
  No code of size below 3 evaluates to an inhabited type, and `arrow empty empty` is the only
  code of size at most 3 that does. `empty` itself (size 1) is already a subsingleton.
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

/-! ## Types built from `Empty` by `→` -/

/-- Syntax of types built from `Empty` by `→`. -/
inductive Code : Type where
  | empty : Code
  | arrow : Code → Code → Code

namespace Code

/-- Number of symbols in a code. -/
def size : Code → Nat
  | empty => 1
  | arrow a b => a.size + b.size + 1

/-- The type a code denotes. -/
def eval : Code → Type
  | empty => Empty
  | arrow a b => a.eval → b.eval

theorem one_le_size : ∀ c : Code, 1 ≤ c.size
  | empty => Nat.le_refl 1
  | arrow _ _ => Nat.succ_le_succ (Nat.zero_le _)

theorem three_le_size_arrow (a b : Code) : 3 ≤ (arrow a b).size :=
  Nat.succ_le_succ (Nat.add_le_add (one_le_size a) (one_le_size b))

theorem eq_empty_of_size_lt_three : ∀ c : Code, c.size < 3 → c = empty
  | empty, _ => rfl
  | arrow a b, h => absurd h (Nat.not_lt_of_le (three_le_size_arrow a b))

theorem eq_empty_of_size_le_one : ∀ c : Code, c.size ≤ 1 → c = empty
  | empty, _ => rfl
  | arrow a b, h =>
    absurd (Nat.le_trans (three_le_size_arrow a b) h)
      (fun h31 => Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ h31))

/-- No code of size below 3 denotes an inhabited type. -/
theorem not_nonempty_eval_of_size_lt_three (c : Code) (h : c.size < 3) :
    ¬ Nonempty c.eval := by
  rw [eq_empty_of_size_lt_three c h]
  exact fun ⟨x⟩ => nomatch x

/-- The only code of size at most 3 that is not `empty` is `arrow empty empty`. -/
theorem eq_arrow_empty_empty_of_size_le_three : ∀ c : Code, c.size ≤ 3 → c ≠ empty →
    c = arrow empty empty
  | empty, _, h => absurd rfl h
  | arrow a b, h, _ =>
    have hab : a.size + b.size ≤ 2 := Nat.le_of_succ_le_succ h
    have ha : a.size ≤ 1 :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left (one_le_size b) _) hab)
    have hb : b.size ≤ 1 :=
      Nat.le_of_succ_le_succ
        (Nat.le_trans (Eq.subst (motive := fun n => n ≤ a.size + b.size) (Nat.add_comm 1 b.size)
          (Nat.add_le_add_right (one_le_size a) _)) hab)
    (congrArg (arrow · b) (eq_empty_of_size_le_one a ha)).trans
      (congrArg (arrow empty) (eq_empty_of_size_le_one b hb))

/-- Among codes of size at most 3, exactly `arrow empty empty` denotes an inhabited type. -/
theorem nonempty_eval_iff_of_size_le_three (c : Code) (h : c.size ≤ 3) :
    Nonempty c.eval ↔ c = arrow empty empty :=
  ⟨fun hn => eq_arrow_empty_empty_of_size_le_three c h fun e => by
      rw [e] at hn; exact (fun ⟨x⟩ => nomatch x) hn,
   fun e => by rw [e]; exact ⟨id⟩⟩

/-- `empty` (size 1) already denotes a subsingleton. -/
theorem eval_empty_subsingleton : ∀ x y : (empty : Code).eval, x = y := fun x => nomatch x

end Code

end Distinction
