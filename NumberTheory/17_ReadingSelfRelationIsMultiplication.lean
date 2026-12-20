import NumberTheory.«16_ComposingSelfRelationIsAddition»

/-!
# 17 — Reading self-relation is multiplication

* Reading each point of one cover against each point of another is multiplication:
  `Seg (a * b) ≅ Seg a × Seg b` (`segMulIso`), built from composition and carrying, with no
  division or remainder.
* Hence `Seg a × Seg b ≅ Seg c × Seg d` iff `a * b = c * d` (`nonempty_iso_prod_seg_iff`).
* Commutativity of multiplication follows from swapping the two readings (`mul_comm_of_iso`).

**The radial pairing.** `Radial w v` (same ratio, 08) holds iff the cross-readings of the ends
are isomorphic: `Seg (w false) × Seg (v true) ≅ Seg (w true) × Seg (v false)`
(`radial_iff_iso_cross`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-- Reading is multiplication. -/
def segMulIso (a : Nat) : (b : Nat) → Iso (Seg (a * b)) (Seg a × Seg b)
  | 0 => Iso.ofEmpty seg_zero_imp_false (fun p => seg_zero_imp_false p.2)
  | b + 1 =>
    (segAddIso (a * b) a).trans
      ((Iso.sumCongr (segMulIso a b) (Iso.prodUnit (Seg a)).symm).trans
        ((Iso.prodSumDistrib (Seg a) (Seg b) Unit).symm.trans
          (Iso.prodCongr (Iso.refl _) (segSuccIso b).symm)))

/-- Two readings are isomorphic iff their products are equal. -/
theorem nonempty_iso_prod_seg_iff (a b c d : Nat) :
    Nonempty (Iso (Seg a × Seg b) (Seg c × Seg d)) ↔ a * b = c * d :=
  ⟨fun ⟨i⟩ => (nonempty_iso_seg_iff _ _).1 ⟨((segMulIso a b).trans i).trans (segMulIso c d).symm⟩,
   fun e => ((nonempty_iso_seg_iff _ _).2 e).elim fun j =>
     ⟨((segMulIso a b).symm.trans j).trans (segMulIso c d)⟩⟩

/-- Commutativity of multiplication, from swapping the two readings. -/
theorem mul_comm_of_iso (a b : Nat) : a * b = b * a :=
  (nonempty_iso_prod_seg_iff a b b a).1 ⟨Iso.prodComm _ _⟩

/-- The radial pairing: same ratio iff the cross-readings of the ends are isomorphic. -/
theorem radial_iff_iso_cross (w v : Weight) :
    Radial w v ↔ Nonempty (Iso (Seg (w false) × Seg (v true)) (Seg (w true) × Seg (v false))) :=
  (nonempty_iso_prod_seg_iff _ _ _ _).symm

end NumberTheory
