import NumberTheory.«17_ReadingSelfRelationIsMultiplication»

/-!
# 18 — The covers of self-relation are the naturals

* `Nat` is a fixed point of the carry: `Nat ≅ carry Nat` (`natIsoCarry`). Every natural is
  either the adjoined point (`0`) or the carry of another natural.
* It is the initial one. For every `A` with `a : carry A → A`, `foldCarry a : Nat → A` commutes
  with the carry (`foldCarry_hom`), and every map that commutes with the carry agrees with it
  pointwise (`foldCarry_unique`).
* A cover is a type isomorphic to some `count n` (`IsCover`). Every natural names a cover, and
  a cover names only one natural (`cover_index_unique`): covers up to isomorphism are the
  naturals.
* Each cover sits inside `Nat` as a reduction, `Seg n = Potential (· < n)`; the covers grow
  with `n` (`Distinction.refines_lt_iff`) and every natural lies in one (`mem_cover`).
* The weights on the ends of the fixed arrow (08) are therefore pairs of covers. The radial
  relation is isomorphism of cross-readings of covers (`radial_iff_iso_cross_count`), and the
  fixed point is isomorphism of the two ends' covers (`radial_fixed_iff_iso_count_ends`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v

/-- `Nat` is a fixed point of the carry. -/
def natIsoCarry : Iso Nat (carry Nat) :=
  ⟨fun | 0 => .inr () | n + 1 => .inl n,
   fun | .inl n => n + 1 | .inr () => 0,
   fun | 0 => rfl | _ + 1 => rfl,
   fun | .inl _ => rfl | .inr () => rfl⟩

/-- The carry acts on maps. -/
def carryMap {X : Type u} {Y : Type v} (h : X → Y) : carry X → carry Y
  | .inl x => .inl (h x)
  | .inr t => .inr t

/-- The map out of `Nat` determined by a carry-structure `a : carry A → A`. -/
def foldCarry {A : Type u} (a : carry A → A) : Nat → A
  | 0 => a (.inr ())
  | n + 1 => a (.inl (foldCarry a n))

/-- `foldCarry a` commutes with the carry. -/
theorem foldCarry_hom {A : Type u} (a : carry A → A) :
    ∀ c : carry Nat, foldCarry a (natIsoCarry.invFun c) = a (carryMap (foldCarry a) c)
  | .inl _ => rfl
  | .inr () => rfl

/-- Every map that commutes with the carry agrees with `foldCarry a` pointwise. -/
theorem foldCarry_unique {A : Type u} (a : carry A → A) (h : Nat → A)
    (hh : ∀ c : carry Nat, h (natIsoCarry.invFun c) = a (carryMap h c)) :
    ∀ n, h n = foldCarry a n
  | 0 => hh (.inr ())
  | n + 1 => (hh (.inl n)).trans (congrArg (fun x => a (.inl x)) (foldCarry_unique a h hh n))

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

/-- Covers respect products of isomorphisms. -/
def countProdIsoSeg (a b : Nat) : Iso (count a × count b) (Seg a × Seg b) :=
  Iso.prodCongr (countIsoSeg a) (countIsoSeg b)

/-- The radial relation is isomorphism of cross-readings of covers. -/
theorem radial_iff_iso_cross_count (w v : Weight) :
    Radial w v ↔
      Nonempty (Iso (count (w false) × count (v true)) (count (w true) × count (v false))) :=
  (radial_iff_iso_cross w v).trans
    ⟨fun ⟨i⟩ => ⟨((countProdIsoSeg _ _).trans i).trans (countProdIsoSeg _ _).symm⟩,
     fun ⟨j⟩ => ⟨((countProdIsoSeg _ _).symm.trans j).trans (countProdIsoSeg _ _)⟩⟩

/-- The fixed point is isomorphism of the two ends' covers. -/
theorem radial_fixed_iff_iso_count_ends (w : Weight) :
    Radial w (xch w) ↔ Nonempty (Iso (count (w false)) (count (w true))) :=
  (radial_fixed_iff w).trans (nonempty_iso_count_iff _ _).symm

end NumberTheory
