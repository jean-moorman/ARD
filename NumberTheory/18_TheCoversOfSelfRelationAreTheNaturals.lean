import NumberTheory.«17_ReadingSelfRelationIsMultiplication»

/-!
# 18 — The covers of self-relation are the naturals

* A cover is a type isomorphic to some `count n` (`IsCover`). Every natural names a cover, and
  a cover names only one natural (`cover_index_unique`): covers up to isomorphism are the
  naturals, which are the initial fixed point of the carry (15).
* Each cover sits inside `Nat` as a reduction, `Seg n = Potential (· < n)`; the covers grow
  with `n` (`Distinction.embeds_seg_iff`, 15) and every natural lies in one (`mem_cover`).
* Measuring codes (05) by their number of symbols (`Code.size`): no code of size below 3 denotes
  an inhabited type, and `arrow empty empty` is the only code of size at most 3 that does
  (`Code.nonempty_eval_iff_of_size_le_three`); `empty` itself (size 1) is already a subsingleton
  (`Code.eval_empty_subsingleton`, 05).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v

/-- A cover: a type isomorphic to some count. -/
def IsCover (X : Sort u) : Prop := ∃ n, Nonempty (Iso X (count n))

/-- `IsCover X` unfolds to its defining statement. -/
theorem isCover_def (X : Sort u) : IsCover X = ∃ n, Nonempty (Iso X (count n)) := rfl

/-- Every natural names a cover. -/
theorem isCover_count (n : Nat) : IsCover (count n) := ⟨n, ⟨Iso.refl _⟩⟩

/-- Every segment is a cover. -/
theorem isCover_seg (n : Nat) : IsCover (Seg n) := ⟨n, ⟨(countIsoSeg n).symm⟩⟩

/-- A cover names only one natural. -/
theorem cover_index_unique {X : Sort u} {m n : Nat} (hm : Nonempty (Iso X (count m)))
    (hn : Nonempty (Iso X (count n))) : m = n :=
  hm.elim fun i => hn.elim fun j => (nonempty_iso_count_iff m n).1 ⟨i.symm.trans j⟩

/-- Every natural lies in a cover. -/
theorem mem_cover (k : Nat) : ∃ n, k < n := ⟨k + 1, Nat.lt_succ_self k⟩

end NumberTheory

/-! ## Measuring codes by size -/

namespace Distinction.Code

/-- Number of symbols in a code. -/
def size : Code → Nat
  | empty => 1
  | arrow a b => a.size + b.size + 1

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

end Distinction.Code
