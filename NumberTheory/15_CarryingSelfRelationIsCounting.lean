import NumberTheory.Isos

/-!
# 15 — Carrying self-relation is counting

* `carry X := X ⊕ Unit` adjoins one point to `X`. The granular coupling `carry X → Unit` has a
  section, the adjoined point (`carry_coupling_section`). The section and the passage
  `X → carry X` are both faithful (`carry_section_injective`, `carry_passage_injective`), and
  the adjoined point is new (`carry_passage_ne_section`).
* `count n` carries `n` times, starting from `Empty`. It is isomorphic to `Seg n`
  (`countIsoSeg`), and `count m ≅ count n` iff `m = n` (`nonempty_iso_count_iff`).
* Carrying once more is one more: `Seg (n + 1) ≅ carry (Seg n)` (`segSuccIso`).

`Nat` is used as the index of `count`; that the covers built by carrying are the naturals is
module 18. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u

/-- Adjoin one point. -/
abbrev carry (X : Type u) : Type u := X ⊕ Unit

/-- The granular coupling `carry X → Unit`. -/
def coupling (X : Type u) : carry X → Unit := fun _ => ()

/-- The adjoined point: a section of the coupling. -/
def carrySection (X : Type u) : Unit → carry X := Sum.inr

/-- The passage of content into the carry. -/
def passage (X : Type u) : X → carry X := Sum.inl

/-- The adjoined point is a section of the granular coupling. -/
theorem carry_coupling_section (X : Type u) (t : Unit) :
    coupling X (carrySection X t) = t := rfl

/-- The section is faithful. -/
theorem carry_section_injective (X : Type u) (s t : Unit)
    (_ : carrySection X s = carrySection X t) : s = t := rfl

/-- The passage is faithful. -/
theorem carry_passage_injective (X : Type u) (x y : X) (h : passage X x = passage X y) :
    x = y :=
  Sum.inl.inj h

/-- The adjoined point is new: no content passes to it. -/
theorem carry_passage_ne_section (X : Type u) (x : X) (t : Unit) :
    passage X x ≠ carrySection X t :=
  fun h => nomatch (h : (Sum.inl x : X ⊕ Unit) = Sum.inr t)

/-- `Seg 0` is empty. -/
theorem seg_zero_imp_false : Seg 0 → False := fun x => Nat.not_lt_zero _ x.property

/-- Carrying once more is one more. -/
def segSuccIso (n : Nat) : Iso (Seg (n + 1)) (carry (Seg n)) where
  toFun x := if h : x.val < n then .inl ⟨x.val, h⟩ else .inr ()
  invFun
    | .inl y => ⟨y.val, Nat.lt_succ_of_lt y.property⟩
    | .inr _ => ⟨n, Nat.lt_succ_self n⟩
  left_inv x := by
    cases Nat.lt_or_ge x.val n with
    | inl h => rw [dite_eq_left h]
    | inr h =>
      rw [dite_eq_right (Nat.not_lt_of_le h)]
      exact Subtype.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.property) h).symm
  right_inv
    | .inl y => by
      show (if h : y.val < n then (Sum.inl (⟨y.val, h⟩ : Seg n) : carry (Seg n))
        else Sum.inr ()) = Sum.inl y
      rw [dite_eq_left y.property]
    | .inr () => by
      show (if h : n < n then (Sum.inl (⟨n, h⟩ : Seg n) : carry (Seg n))
        else Sum.inr ()) = Sum.inr ()
      rw [dite_eq_right (Nat.lt_irrefl n)]

/-- Carry `n` times, starting from `Empty`. -/
def count : Nat → Type
  | 0 => Empty
  | n + 1 => carry (count n)

/-- Counting by carrying gives the segments. -/
def countIsoSeg : (n : Nat) → Iso (count n) (Seg n)
  | 0 => Iso.ofEmpty (fun e => nomatch e) seg_zero_imp_false
  | n + 1 => (Iso.sumCongr (countIsoSeg n) (Iso.refl Unit)).trans (segSuccIso n).symm

/-- Two counts are isomorphic iff they carried the same number of times. -/
theorem nonempty_iso_count_iff (m n : Nat) : Nonempty (Iso (count m) (count n)) ↔ m = n :=
  ⟨fun ⟨i⟩ => (nonempty_iso_seg_iff m n).1
      ⟨((countIsoSeg m).symm.trans i).trans (countIsoSeg n)⟩,
   fun e => e ▸ ⟨Iso.refl _⟩⟩

end NumberTheory
