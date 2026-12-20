import NumberTheory.«15_CarryingSelfRelationIsCounting»

/-!
# 16 — Composing self-relation is addition

* Placing two covers side by side is addition: `Seg (m + n) ≅ Seg m ⊕ Seg n` (`segAddIso`),
  built by carrying, with no arithmetic lemmas.
* Hence `Seg a ⊕ Seg b ≅ Seg c` iff `a + b = c` (`nonempty_iso_sum_seg_iff`).
* Laws of addition follow from isomorphisms of composition: commutativity from swapping the
  two sides (`add_comm_of_iso`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-- Composition is addition. -/
def segAddIso (m : Nat) : (n : Nat) → Iso (Seg (m + n)) (Seg m ⊕ Seg n)
  | 0 => (Iso.sumEmptyRight (Seg m) seg_zero_imp_false).symm
  | n + 1 =>
    (segSuccIso (m + n)).trans
      ((Iso.sumCongr (segAddIso m n) (Iso.refl Unit)).trans
        ((Iso.sumAssoc _ _ _).trans (Iso.sumCongr (Iso.refl _) (segSuccIso n).symm)))

/-- Composing two covers gives a cover of the sum, and only of the sum. -/
theorem nonempty_iso_sum_seg_iff (a b c : Nat) :
    Nonempty (Iso (Seg a ⊕ Seg b) (Seg c)) ↔ a + b = c :=
  ⟨fun ⟨i⟩ => (nonempty_iso_seg_iff _ _).1 ⟨(segAddIso a b).trans i⟩,
   fun e => e ▸ ⟨(segAddIso a b).symm⟩⟩

/-- Commutativity of addition, from swapping the two sides of a composition. -/
theorem add_comm_of_iso (m n : Nat) : m + n = n + m :=
  (nonempty_iso_seg_iff _ _).1
    ⟨((segAddIso m n).trans (Iso.sumComm _ _)).trans (segAddIso n m).symm⟩

end NumberTheory
