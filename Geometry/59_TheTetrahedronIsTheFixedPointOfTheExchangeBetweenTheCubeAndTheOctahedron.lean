import Geometry.«58_TheVectorEquilibriumIsTheWeldOfTheJitterbug»

/-!
# 59 — The tetrahedron is the fixed point of the exchange between the cube and the octahedron

(Title approved by the author 2026-12-22. The presentation is the author's, 2026-12-22: the
tetrahedron as the mediator of the exchange between the cube and the octahedron, within the
lattice of the four solids `O, T, −T, C`.) No axioms.

Solids of space are predicates on `ℝ³` given by linear inequalities `⟨n, x⟩ ≤ 1`:

* the octahedron `InOct` (normals the eight `(±1, ±1, ±1)`), the cube `InCube` (normals the six
  `±eᵢ`), the tetrahedron `InTet` (normals the four vertices of `−T`) and `InTetNeg` (normals `T`).

**The lattice.** `O = T ∩ (−T)` (`inOct_iff`); `T` and `−T` lie in `C` (`inTet_inCube`,
`inTetNeg_inCube`) and neither in the other (`tet_not_sub`, `tetNeg_not_sub`); `C` is the convex
hull of the eight vertices of `T` and `−T` (`inCube_iff_hull`).

**Each solid is the convex hull of its vertices** (`inCube_iff_hull`, `inTet_iff_hull`,
`inTetNeg_iff_hull`, `inOct_iff_hull`), with explicit weights: products of `(1 ± xᵢ)/2` for the cube,
`(1 + ⟨v, x⟩)/4` for the tetrahedra, positive and negative parts `(|xᵢ| ± xᵢ)/2` for the
octahedron, where `|u| = √(u²)` (`absR`). A convex combination satisfies every inequality its
vertices satisfy (`comb_le`, `hull_le`, by induction on the list of vertices).

**The exchange.** `Pol S` is the set of `y` with `⟨x, y⟩ ≥ −1` for all `x ∈ S` (the polar, negated).
It reverses inclusion (`pol_antitone`). It exchanges the octahedron and the cube and fixes each
tetrahedron (`pol_oct`, `pol_cube`, `pol_tet`, `pol_tetNeg`; together `polar_exchange`). Since `Pol`
reverses inclusion and fixes two incomparable solids, the uniqueness of fixed points of
order-reversing maps on a line (`fixed_unique_of_antitone`, module 30) has no counterpart here.
-/

namespace Geometry

open NumberTheory
open Circle (halfR)
open Jitter (Axis)

namespace Polar

/-- Points of space. -/
abbrev V3 : Type := Real × Real × Real

/-- Sign vectors. -/
abbrev B3 : Type := Bool × Bool × Bool

/-- `u` or `−u`. -/
def sg : Bool → Real → Real
  | true, u => u
  | false, u => Real.neg u

/-- The scalar product. -/
def dot (u v : V3) : Real :=
  Real.add (Real.add (Real.mul u.1 v.1) (Real.mul u.2.1 v.2.1)) (Real.mul u.2.2 v.2.2)

/-- The cube vertex `(±1, ±1, ±1)` with signs `s`. -/
def vert (s : B3) : V3 := (sg s.1 Real.one, sg s.2.1 Real.one, sg s.2.2 Real.one)

/-- The octahedron vertex `±eᵢ`. -/
def ax : Axis → Bool → V3
  | .x, t => (sg t Real.one, Real.zero, Real.zero)
  | .y, t => (Real.zero, sg t Real.one, Real.zero)
  | .z, t => (Real.zero, Real.zero, sg t Real.one)

def axv (p : Axis × Bool) : V3 := ax p.1 p.2

/-- Negation of a point. -/
def negv (y : V3) : V3 := (Real.neg y.1, Real.neg y.2.1, Real.neg y.2.2)

/-- Componentwise equality. -/
def VEqv (x y : V3) : Prop := Real.Eqv x.1 y.1 ∧ Real.Eqv x.2.1 y.2.1 ∧ Real.Eqv x.2.2 y.2.2

/-! ## The four solids -/

/-- The octahedron: `⟨(±1, ±1, ±1), x⟩ ≤ 1`, that is `|x₁| + |x₂| + |x₃| ≤ 1`. -/
def InOct (x : V3) : Prop := ∀ s : B3, Real.Le (dot (vert s) x) Real.one

/-- The cube: `⟨±eᵢ, x⟩ ≤ 1`. -/
def InCube (x : V3) : Prop := ∀ (c : Axis) (t : Bool), Real.Le (dot (ax c t) x) Real.one

/-- The tetrahedron `T`: `⟨n, x⟩ ≤ 1` for the four vertices `n` of `−T`. -/
def InTet (x : V3) : Prop := ∀ s : B3, Poly.odd3 s = false → Real.Le (dot (vert s) x) Real.one

/-- The tetrahedron `−T`: `⟨n, x⟩ ≤ 1` for the four vertices `n` of `T`. -/
def InTetNeg (x : V3) : Prop := ∀ s : B3, Poly.odd3 s = true → Real.Le (dot (vert s) x) Real.one

/-- The exchange: `y` with `⟨x, y⟩ ≥ −1` for every `x ∈ S`. -/
def Pol (S : V3 → Prop) (y : V3) : Prop := ∀ x, S x → Real.Le (Real.neg Real.one) (dot x y)

theorem inOct_def (x : V3) : InOct x = ∀ s : B3, Real.Le (dot (vert s) x) Real.one := rfl
theorem inCube_def (x : V3) : InCube x = ∀ (c : Axis) (t : Bool), Real.Le (dot (ax c t) x) Real.one := rfl
theorem inTet_def (x : V3) :
    InTet x = ∀ s : B3, Poly.odd3 s = false → Real.Le (dot (vert s) x) Real.one := rfl
theorem inTetNeg_def (x : V3) :
    InTetNeg x = ∀ s : B3, Poly.odd3 s = true → Real.Le (dot (vert s) x) Real.one := rfl
theorem pol_def (S : V3 → Prop) (y : V3) :
    Pol S y = ∀ x, S x → Real.Le (Real.neg Real.one) (dot x y) := rfl

/-- **The exchange reverses inclusion.** -/
theorem pol_antitone {S S' : V3 → Prop} (h : ∀ x, S x → S' x) (y : V3) (hy : Pol S' y) : Pol S y :=
  fun x hx => hy x (h x hx)

/-! ## Tools -/

theorem nonNeg_numeral (ρ : Nat → Real) : ∀ k, Real.NonNeg (Ring.eval Real.cring ρ (Ring.numeral k))
  | 0 => Real.nonNeg_zero
  | 1 => Real.nonNeg_one
  | k + 2 => Real.nonNeg_add (nonNeg_numeral ρ (k + 1)) Real.nonNeg_one

theorem le_one_of_eqv {u : Real} (k : Nat)
    (e : Real.Eqv (Real.add Real.one (Real.neg u)) (Ring.eval Real.cring (Ring.env Real.cring []) (Ring.numeral k))) :
    Real.Le u Real.one :=
  Real.nonNeg_congr (Real.eqv_symm e) (nonNeg_numeral _ k)

theorem ge_neg_one_of_le {u v : Real} (h : Real.Le u Real.one) (e : Real.Eqv v (Real.neg u)) :
    Real.Le (Real.neg Real.one) v :=
  Real.nonNeg_congr
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u]) (1 + -Ring.v 0) (-Ring.v 0 + -(-1)) rfl)
      (Real.add_congr (Real.eqv_symm e) (Real.eqv_refl _)))
    h

theorem le_one_of_ge_neg_one {u v : Real} (h : Real.Le (Real.neg Real.one) v) (e : Real.Eqv v (Real.neg u)) :
    Real.Le u Real.one :=
  Real.nonNeg_congr
    (Real.eqv_trans (Real.add_congr e (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u]) (-Ring.v 0 + -(-1)) (1 + -Ring.v 0) rfl))
    h

theorem sg_not : ∀ b : Bool, Real.Eqv (sg (!b) Real.one) (Real.neg (sg b Real.one))
  | true => Real.eqv_refl _
  | false => Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 1 (-(-1)) rfl

theorem dot_congr_right (a : V3) {x y : V3} (h : VEqv x y) : Real.Eqv (dot a x) (dot a y) :=
  Real.add_congr (Real.add_congr (Real.mul_congr (Real.eqv_refl _) h.1) (Real.mul_congr (Real.eqv_refl _) h.2.1))
    (Real.mul_congr (Real.eqv_refl _) h.2.2)

/-- Flipping every sign negates the scalar product. -/
theorem dot_flip (s : B3) (y : V3) : Real.Eqv (dot (vert (Poly.flip3 s)) y) (Real.neg (dot (vert s) y)) :=
  Real.eqv_trans
    (Real.add_congr (Real.add_congr (Real.mul_congr (sg_not s.1) (Real.eqv_refl _))
      (Real.mul_congr (sg_not s.2.1) (Real.eqv_refl _))) (Real.mul_congr (sg_not s.2.2) (Real.eqv_refl _)))
    (Ring.eqv_of_check Real.cring
      (Ring.env Real.cring [sg s.1 Real.one, sg s.2.1 Real.one, sg s.2.2 Real.one, y.1, y.2.1, y.2.2])
      (-Ring.v 0 * Ring.v 3 + -Ring.v 1 * Ring.v 4 + -Ring.v 2 * Ring.v 5)
      (-(Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5)) rfl)

theorem dot_ax_flip : ∀ (c : Axis) (t : Bool) (y : V3), Real.Eqv (dot (ax c (!t)) y) (Real.neg (dot (ax c t) y))
  | .x, t, y => Real.eqv_trans
      (Real.add_congr (Real.add_congr (Real.mul_congr (sg_not t) (Real.eqv_refl _)) (Real.eqv_refl _)) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg t Real.one, y.1, y.2.1, y.2.2])
        (-Ring.v 0 * Ring.v 1 + 0 * Ring.v 2 + 0 * Ring.v 3) (-(Ring.v 0 * Ring.v 1 + 0 * Ring.v 2 + 0 * Ring.v 3)) rfl)
  | .y, t, y => Real.eqv_trans
      (Real.add_congr (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (sg_not t) (Real.eqv_refl _))) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg t Real.one, y.1, y.2.1, y.2.2])
        (0 * Ring.v 1 + -Ring.v 0 * Ring.v 2 + 0 * Ring.v 3) (-(0 * Ring.v 1 + Ring.v 0 * Ring.v 2 + 0 * Ring.v 3)) rfl)
  | .z, t, y => Real.eqv_trans
      (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (sg_not t) (Real.eqv_refl _)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg t Real.one, y.1, y.2.1, y.2.2])
        (0 * Ring.v 1 + 0 * Ring.v 2 + -Ring.v 0 * Ring.v 3) (-(0 * Ring.v 1 + 0 * Ring.v 2 + Ring.v 0 * Ring.v 3)) rfl)

theorem dot_negv (x y : V3) : Real.Eqv (dot (negv y) x) (Real.neg (dot x y)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.1, x.2.1, x.2.2, y.1, y.2.1, y.2.2])
    (-Ring.v 3 * Ring.v 0 + -Ring.v 4 * Ring.v 1 + -Ring.v 5 * Ring.v 2)
    (-(Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5)) rfl

theorem dot_comm (x y : V3) : Real.Eqv (dot x y) (dot y x) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.1, x.2.1, x.2.2, y.1, y.2.1, y.2.2])
    (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5)
    (Ring.v 3 * Ring.v 0 + Ring.v 4 * Ring.v 1 + Ring.v 5 * Ring.v 2) rfl

/-- `⟨−y, v⟩ = ⟨flip v, y⟩`. -/
theorem dot_negv_vert (s : B3) (y : V3) : Real.Eqv (dot (negv y) (vert s)) (dot (vert (Poly.flip3 s)) y) :=
  Real.eqv_trans (dot_negv (vert s) y) (Real.eqv_symm (dot_flip s y))

theorem dot_negv_ax (c : Axis) (t : Bool) (y : V3) : Real.Eqv (dot (negv y) (ax c t)) (dot (ax c (!t)) y) :=
  Real.eqv_trans (dot_negv (ax c t) y) (Real.eqv_symm (dot_ax_flip c t y))

/-! ## Signs -/

/-- Equal sign vectors, computed. -/
def eq3 (s v : B3) : Bool := Poly.beq' s.1 v.1 && Poly.beq' s.2.1 v.2.1 && Poly.beq' s.2.2 v.2.2

theorem eq3_false_of_odd : ∀ (s v : B3), Poly.odd3 s = false → Poly.odd3 v = true → eq3 s v = false
  | (a, b, c), (d, e, f), hs, hv => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      first | rfl | exact Bool.noConfusion hs | exact Bool.noConfusion hv

theorem eq3_false_of_odd' : ∀ (s v : B3), Poly.odd3 s = true → Poly.odd3 v = false → eq3 s v = false
  | (a, b, c), (d, e, f), hs, hv => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      first | rfl | exact Bool.noConfusion hs | exact Bool.noConfusion hv

theorem odd3_flip3 : ∀ s : B3, Poly.odd3 (Poly.flip3 s) = !Poly.odd3 s
  | (a, b, c) => by cases a <;> cases b <;> cases c <;> rfl

theorem odd3_flip3_of_true {s : B3} (h : Poly.odd3 s = true) : Poly.odd3 (Poly.flip3 s) = false :=
  (odd3_flip3 s).trans (congrArg (fun b => !b) h)

theorem odd3_flip3_of_false {s : B3} (h : Poly.odd3 s = false) : Poly.odd3 (Poly.flip3 s) = true :=
  (odd3_flip3 s).trans (congrArg (fun b => !b) h)

theorem band_true {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem all_mem {α : Type} (p : α → Bool) : ∀ (l : List α), l.all p = true → ∀ i, i ∈ l → p i = true
  | [], _, _, h => nomatch h
  | _ :: l, hl, _, h =>
    have hb := band_true hl
    match h with
    | List.Mem.head _ => hb.1
    | List.Mem.tail _ h' => all_mem p l hb.2 _ h'

/-! ## The vertices satisfy the inequalities (finite checks) -/

/-- Distinct cube vertices have scalar product at most `1`. -/
theorem vert_dot_le : ∀ s v : B3, eq3 s v = false → Real.Le (dot (vert s) (vert v)) Real.one
  | (false, false, false), (false, false, false) => fun h => Bool.noConfusion h
  | (false, false, false), (false, false, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * (-1)) + (-1) * 1)) (Ring.numeral 0) rfl)
  | (false, false, false), (false, true, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * 1) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (false, false, false), (false, true, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * 1) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (false, false, false), (true, false, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * (-1)) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (false, false, false), (true, false, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * (-1)) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (false, false, false), (true, true, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * 1) + (-1) * (-1))) (Ring.numeral 2) rfl)
  | (false, false, false), (true, true, true) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * 1) + (-1) * 1)) (Ring.numeral 4) rfl)
  | (false, false, true), (false, false, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * (-1)) + 1 * (-1))) (Ring.numeral 0) rfl)
  | (false, false, true), (false, false, true) => fun h => Bool.noConfusion h
  | (false, false, true), (false, true, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * 1) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (false, false, true), (false, true, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * 1) + 1 * 1)) (Ring.numeral 0) rfl)
  | (false, false, true), (true, false, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * (-1)) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (false, false, true), (true, false, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * (-1)) + 1 * 1)) (Ring.numeral 0) rfl)
  | (false, false, true), (true, true, false) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * 1) + 1 * (-1))) (Ring.numeral 4) rfl)
  | (false, false, true), (true, true, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * 1) + 1 * 1)) (Ring.numeral 2) rfl)
  | (false, true, false), (false, false, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * (-1)) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (false, true, false), (false, false, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * (-1)) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (false, true, false), (false, true, false) => fun h => Bool.noConfusion h
  | (false, true, false), (false, true, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * 1) + (-1) * 1)) (Ring.numeral 0) rfl)
  | (false, true, false), (true, false, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * (-1)) + (-1) * (-1))) (Ring.numeral 2) rfl)
  | (false, true, false), (true, false, true) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * (-1)) + (-1) * 1)) (Ring.numeral 4) rfl)
  | (false, true, false), (true, true, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * 1) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (false, true, false), (true, true, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * 1) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (false, true, true), (false, false, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * (-1)) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (false, true, true), (false, false, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * (-1)) + 1 * 1)) (Ring.numeral 0) rfl)
  | (false, true, true), (false, true, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * 1) + 1 * (-1))) (Ring.numeral 0) rfl)
  | (false, true, true), (false, true, true) => fun h => Bool.noConfusion h
  | (false, true, true), (true, false, false) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * (-1)) + 1 * (-1))) (Ring.numeral 4) rfl)
  | (false, true, true), (true, false, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * (-1)) + 1 * 1)) (Ring.numeral 2) rfl)
  | (false, true, true), (true, true, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * 1) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (false, true, true), (true, true, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * 1) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, false, false), (false, false, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * (-1)) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (true, false, false), (false, false, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * (-1)) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (true, false, false), (false, true, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * 1) + (-1) * (-1))) (Ring.numeral 2) rfl)
  | (true, false, false), (false, true, true) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * 1) + (-1) * 1)) (Ring.numeral 4) rfl)
  | (true, false, false), (true, false, false) => fun h => Bool.noConfusion h
  | (true, false, false), (true, false, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * (-1)) + (-1) * 1)) (Ring.numeral 0) rfl)
  | (true, false, false), (true, true, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * 1) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (true, false, false), (true, true, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * 1) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (true, false, true), (false, false, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * (-1)) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (true, false, true), (false, false, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * (-1)) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, false, true), (false, true, false) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * 1) + 1 * (-1))) (Ring.numeral 4) rfl)
  | (true, false, true), (false, true, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * 1) + 1 * 1)) (Ring.numeral 2) rfl)
  | (true, false, true), (true, false, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * (-1)) + 1 * (-1))) (Ring.numeral 0) rfl)
  | (true, false, true), (true, false, true) => fun h => Bool.noConfusion h
  | (true, false, true), (true, true, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * 1) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (true, false, true), (true, true, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * 1) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, true, false), (false, false, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * (-1)) + (-1) * (-1))) (Ring.numeral 2) rfl)
  | (true, true, false), (false, false, true) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * (-1)) + (-1) * 1)) (Ring.numeral 4) rfl)
  | (true, true, false), (false, true, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * 1) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (true, true, false), (false, true, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * 1) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (true, true, false), (true, false, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * (-1)) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (true, true, false), (true, false, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * (-1)) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (true, true, false), (true, true, false) => fun h => Bool.noConfusion h
  | (true, true, false), (true, true, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * 1) + (-1) * 1)) (Ring.numeral 0) rfl)
  | (true, true, true), (false, false, false) => fun _ => le_one_of_eqv 4 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * (-1)) + 1 * (-1))) (Ring.numeral 4) rfl)
  | (true, true, true), (false, false, true) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * (-1)) + 1 * 1)) (Ring.numeral 2) rfl)
  | (true, true, true), (false, true, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * 1) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (true, true, true), (false, true, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * 1) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, true, true), (true, false, false) => fun _ => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * (-1)) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (true, true, true), (true, false, true) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * (-1)) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, true, true), (true, true, false) => fun _ => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * 1) + 1 * (-1))) (Ring.numeral 0) rfl)
  | (true, true, true), (true, true, true) => fun h => Bool.noConfusion h

/-- Every cube vertex lies in the cube. -/
theorem ax_vert_le : ∀ (c : Axis) (t : Bool) (s : B3), Real.Le (dot (ax c t) (vert s)) Real.one
  | .x, false, (false, false, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 0 * (-1)) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .x, false, (false, false, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 0 * (-1)) + 0 * 1)) (Ring.numeral 0) rfl)
  | .x, false, (false, true, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 0 * 1) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .x, false, (false, true, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 0 * 1) + 0 * 1)) (Ring.numeral 0) rfl)
  | .x, false, (true, false, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 0 * (-1)) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .x, false, (true, false, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 0 * (-1)) + 0 * 1)) (Ring.numeral 2) rfl)
  | .x, false, (true, true, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 0 * 1) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .x, false, (true, true, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 0 * 1) + 0 * 1)) (Ring.numeral 2) rfl)
  | .x, true, (false, false, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 0 * (-1)) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .x, true, (false, false, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 0 * (-1)) + 0 * 1)) (Ring.numeral 2) rfl)
  | .x, true, (false, true, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 0 * 1) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .x, true, (false, true, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 0 * 1) + 0 * 1)) (Ring.numeral 2) rfl)
  | .x, true, (true, false, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 0 * (-1)) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .x, true, (true, false, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 0 * (-1)) + 0 * 1)) (Ring.numeral 0) rfl)
  | .x, true, (true, true, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 0 * 1) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .x, true, (true, true, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 0 * 1) + 0 * 1)) (Ring.numeral 0) rfl)
  | .y, false, (false, false, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + (-1) * (-1)) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .y, false, (false, false, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + (-1) * (-1)) + 0 * 1)) (Ring.numeral 0) rfl)
  | .y, false, (false, true, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + (-1) * 1) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .y, false, (false, true, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + (-1) * 1) + 0 * 1)) (Ring.numeral 2) rfl)
  | .y, false, (true, false, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + (-1) * (-1)) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .y, false, (true, false, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + (-1) * (-1)) + 0 * 1)) (Ring.numeral 0) rfl)
  | .y, false, (true, true, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + (-1) * 1) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .y, false, (true, true, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + (-1) * 1) + 0 * 1)) (Ring.numeral 2) rfl)
  | .y, true, (false, false, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 1 * (-1)) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .y, true, (false, false, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 1 * (-1)) + 0 * 1)) (Ring.numeral 2) rfl)
  | .y, true, (false, true, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 1 * 1) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .y, true, (false, true, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 1 * 1) + 0 * 1)) (Ring.numeral 0) rfl)
  | .y, true, (true, false, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 1 * (-1)) + 0 * (-1))) (Ring.numeral 2) rfl)
  | .y, true, (true, false, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 1 * (-1)) + 0 * 1)) (Ring.numeral 2) rfl)
  | .y, true, (true, true, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 1 * 1) + 0 * (-1))) (Ring.numeral 0) rfl)
  | .y, true, (true, true, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 1 * 1) + 0 * 1)) (Ring.numeral 0) rfl)
  | .z, false, (false, false, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * (-1)) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | .z, false, (false, false, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * (-1)) + (-1) * 1)) (Ring.numeral 2) rfl)
  | .z, false, (false, true, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * 1) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | .z, false, (false, true, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * 1) + (-1) * 1)) (Ring.numeral 2) rfl)
  | .z, false, (true, false, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * (-1)) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | .z, false, (true, false, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * (-1)) + (-1) * 1)) (Ring.numeral 2) rfl)
  | .z, false, (true, true, false) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * 1) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | .z, false, (true, true, true) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * 1) + (-1) * 1)) (Ring.numeral 2) rfl)
  | .z, true, (false, false, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * (-1)) + 1 * (-1))) (Ring.numeral 2) rfl)
  | .z, true, (false, false, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * (-1)) + 1 * 1)) (Ring.numeral 0) rfl)
  | .z, true, (false, true, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * 1) + 1 * (-1))) (Ring.numeral 2) rfl)
  | .z, true, (false, true, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * (-1) + 0 * 1) + 1 * 1)) (Ring.numeral 0) rfl)
  | .z, true, (true, false, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * (-1)) + 1 * (-1))) (Ring.numeral 2) rfl)
  | .z, true, (true, false, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * (-1)) + 1 * 1)) (Ring.numeral 0) rfl)
  | .z, true, (true, true, false) => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * 1) + 1 * (-1))) (Ring.numeral 2) rfl)
  | .z, true, (true, true, true) => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((0 * 1 + 0 * 1) + 1 * 1)) (Ring.numeral 0) rfl)

/-- Every octahedron vertex lies in the octahedron. -/
theorem vert_ax_le : ∀ (s : B3) (c : Axis) (t : Bool), Real.Le (dot (vert s) (ax c t)) Real.one
  | (false, false, false), .x, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * 0) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (false, false, false), .x, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * 0) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (false, false, false), .y, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * (-1)) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (false, false, false), .y, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * 1) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (false, false, false), .z, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * 0) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (false, false, false), .z, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * 0) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (false, false, true), .x, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + (-1) * 0) + 1 * 0)) (Ring.numeral 0) rfl)
  | (false, false, true), .x, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + (-1) * 0) + 1 * 0)) (Ring.numeral 2) rfl)
  | (false, false, true), .y, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * (-1)) + 1 * 0)) (Ring.numeral 0) rfl)
  | (false, false, true), .y, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * 1) + 1 * 0)) (Ring.numeral 2) rfl)
  | (false, false, true), .z, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * 0) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (false, false, true), .z, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + (-1) * 0) + 1 * 1)) (Ring.numeral 0) rfl)
  | (false, true, false), .x, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * 0) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (false, true, false), .x, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * 0) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (false, true, false), .y, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * (-1)) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (false, true, false), .y, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * 1) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (false, true, false), .z, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * 0) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (false, true, false), .z, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * 0) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (false, true, true), .x, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * (-1) + 1 * 0) + 1 * 0)) (Ring.numeral 0) rfl)
  | (false, true, true), .x, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 1 + 1 * 0) + 1 * 0)) (Ring.numeral 2) rfl)
  | (false, true, true), .y, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * (-1)) + 1 * 0)) (Ring.numeral 2) rfl)
  | (false, true, true), .y, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * 1) + 1 * 0)) (Ring.numeral 0) rfl)
  | (false, true, true), .z, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * 0) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (false, true, true), .z, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - (((-1) * 0 + 1 * 0) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, false, false), .x, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * 0) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (true, false, false), .x, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * 0) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (true, false, false), .y, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * (-1)) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (true, false, false), .y, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * 1) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (true, false, false), .z, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * 0) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (true, false, false), .z, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * 0) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (true, false, true), .x, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + (-1) * 0) + 1 * 0)) (Ring.numeral 2) rfl)
  | (true, false, true), .x, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + (-1) * 0) + 1 * 0)) (Ring.numeral 0) rfl)
  | (true, false, true), .y, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * (-1)) + 1 * 0)) (Ring.numeral 0) rfl)
  | (true, false, true), .y, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * 1) + 1 * 0)) (Ring.numeral 2) rfl)
  | (true, false, true), .z, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * 0) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (true, false, true), .z, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + (-1) * 0) + 1 * 1)) (Ring.numeral 0) rfl)
  | (true, true, false), .x, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * 0) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (true, true, false), .x, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * 0) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (true, true, false), .y, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * (-1)) + (-1) * 0)) (Ring.numeral 2) rfl)
  | (true, true, false), .y, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * 1) + (-1) * 0)) (Ring.numeral 0) rfl)
  | (true, true, false), .z, false => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * 0) + (-1) * (-1))) (Ring.numeral 0) rfl)
  | (true, true, false), .z, true => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * 0) + (-1) * 1)) (Ring.numeral 2) rfl)
  | (true, true, true), .x, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * (-1) + 1 * 0) + 1 * 0)) (Ring.numeral 2) rfl)
  | (true, true, true), .x, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 1 + 1 * 0) + 1 * 0)) (Ring.numeral 0) rfl)
  | (true, true, true), .y, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * (-1)) + 1 * 0)) (Ring.numeral 2) rfl)
  | (true, true, true), .y, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * 1) + 1 * 0)) (Ring.numeral 0) rfl)
  | (true, true, true), .z, false => le_one_of_eqv 2 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * 0) + 1 * (-1))) (Ring.numeral 2) rfl)
  | (true, true, true), .z, true => le_one_of_eqv 0 (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 - ((1 * 0 + 1 * 0) + 1 * 1)) (Ring.numeral 0) rfl)

/-! ## Convex combinations -/

section Comb

variable {I : Type}

/-- The sum of the weights over a list of indices. -/
def wsum (w : I → Real) : List I → Real
  | [] => Real.zero
  | i :: l => Real.add (w i) (wsum w l)

/-- The weighted sum of the vertices. -/
def vsum (w : I → Real) (V : I → V3) : List I → V3
  | [] => (Real.zero, Real.zero, Real.zero)
  | i :: l => (Real.add (Real.mul (w i) (V i).1) (vsum w V l).1,
      Real.add (Real.mul (w i) (V i).2.1) (vsum w V l).2.1,
      Real.add (Real.mul (w i) (V i).2.2) (vsum w V l).2.2)

/-- `x` is a convex combination of the vertices `V i`, `i ∈ l`. -/
def Hull (l : List I) (V : I → V3) (x : V3) : Prop :=
  ∃ w : I → Real, (∀ i, i ∈ l → Real.NonNeg (w i)) ∧ Real.Eqv (wsum w l) Real.one ∧ VEqv x (vsum w V l)

theorem hull_def (l : List I) (V : I → V3) (x : V3) : Hull l V x =
    ∃ w : I → Real, (∀ i, i ∈ l → Real.NonNeg (w i)) ∧ Real.Eqv (wsum w l) Real.one ∧ VEqv x (vsum w V l) :=
  rfl

/-- **A weighted sum of vertices satisfying `⟨a, v⟩ ≤ 1` satisfies `⟨a, x⟩ ≤ Σ w`.** -/
theorem comb_le (a : V3) (w : I → Real) (V : I → V3) : ∀ l : List I,
    (∀ i, i ∈ l → Real.NonNeg (w i)) → (∀ i, i ∈ l → Real.Le (dot a (V i)) Real.one) →
      Real.Le (dot a (vsum w V l)) (wsum w l)
  | [], _, _ =>
    Real.le_of_eqv (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a.1, a.2.1, a.2.2])
      (Ring.v 0 * 0 + Ring.v 1 * 0 + Ring.v 2 * 0) 0 rfl)
  | i :: l, hw, hv =>
    have ih := comb_le a w V l (fun j hj => hw j (List.Mem.tail _ hj)) (fun j hj => hv j (List.Mem.tail _ hj))
    have h1 : Real.Le (Real.mul (w i) (dot a (V i))) (Real.mul (w i) Real.one) :=
      Real.mul_le_mul_of_nonNeg_left (hv i (List.Mem.head _)) (hw i (List.Mem.head _))
    Real.le_congr'
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a.1, a.2.1, a.2.2, (V i).1, (V i).2.1, (V i).2.2,
          w i, (vsum w V l).1, (vsum w V l).2.1, (vsum w V l).2.2])
        (Ring.v 6 * (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5)
          + (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 8 + Ring.v 2 * Ring.v 9))
        (Ring.v 0 * (Ring.v 6 * Ring.v 3 + Ring.v 7) + Ring.v 1 * (Ring.v 6 * Ring.v 4 + Ring.v 8)
          + Ring.v 2 * (Ring.v 6 * Ring.v 5 + Ring.v 9)) rfl)
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [w i, wsum w l]) (Ring.v 0 * 1 + Ring.v 1)
        (Ring.v 0 + Ring.v 1) rfl)
      (Real.add_le_add' h1 ih)

/-- **A convex combination satisfies every inequality its vertices satisfy.** -/
theorem hull_le {l : List I} {V : I → V3} {x : V3} (a : V3) (h : Hull l V x)
    (hv : ∀ i, i ∈ l → Real.Le (dot a (V i)) Real.one) : Real.Le (dot a x) Real.one :=
  let ⟨w, hw, hs, hx⟩ := h
  Real.le_congr' (Real.eqv_symm (dot_congr_right a hx)) hs (comb_le a w V l hw hv)

/-- If every point of `S` is a convex combination of vertices `V i` with `⟨y, V i⟩ ≥ −1`, then `y`
is in the exchange of `S`. -/
theorem pol_of_hull {S : V3 → Prop} {l : List I} {V : I → V3} {y : V3} (hS : ∀ x, S x → Hull l V x)
    (hy : ∀ i, i ∈ l → Real.Le (dot (negv y) (V i)) Real.one) : Pol S y :=
  fun x hx => ge_neg_one_of_le (hull_le (negv y) (hS x hx) hy)
    (Real.eqv_trans (Real.eqv_symm (Ring.eqv_of_check Real.cring (Ring.env Real.cring [dot x y]) (-(-Ring.v 0)) (Ring.v 0) rfl))
      (Real.neg_congr (Real.eqv_symm (dot_negv x y))))

end Comb

/-! ## Index lists -/

/-- The eight cube vertices. -/
def cIdx : List B3 := [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
  (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The four vertices of `T`. -/
def tIdx : List B3 := [(false, false, true), (false, true, false), (true, false, false), (true, true, true)]

/-- The four vertices of `−T`. -/
def tnIdx : List B3 := [(false, false, false), (false, true, true), (true, false, true), (true, true, false)]

/-- The six octahedron vertices. -/
def oIdx : List (Axis × Bool) := [(.x, true), (.x, false), (.y, true), (.y, false), (.z, true), (.z, false)]

theorem tIdx_odd : ∀ i, i ∈ tIdx → Poly.odd3 i = true := all_mem Poly.odd3 tIdx rfl
theorem tnIdx_even : ∀ i, i ∈ tnIdx → (!Poly.odd3 i) = true := all_mem (fun s => !Poly.odd3 s) tnIdx rfl

theorem not_true_eq {b : Bool} (h : (!b) = true) : b = false := by cases b <;> first | rfl | exact Bool.noConfusion h

/-! ## Each solid is the convex hull of its vertices -/

/-- Twice a half. -/
theorem twoh_mul (u : Real) : Real.Eqv (Real.mul (Real.add halfR halfR) u) u :=
  Real.eqv_trans (Real.mul_congr Circle.halfR_add_halfR (Real.eqv_refl u))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u]) (1 * Ring.v 0) (Ring.v 0) rfl)

/-- The factor `(1 + σu)/2`. -/
def fac (σ : Bool) (u : Real) : Real := Real.mul halfR (Real.add Real.one (Real.mul (sg σ Real.one) u))

/-- The cube's weights: products of `(1 ± xᵢ)/2`. -/
def cubeW (x : V3) (s : B3) : Real := Real.mul (Real.mul (fac s.1 x.1) (fac s.2.1 x.2.1)) (fac s.2.2 x.2.2)

theorem fac_nonneg {u : Real} {b : Bool} (h : Real.NonNeg (Real.add Real.one (Real.mul (sg b Real.one) u))) :
    Real.NonNeg (fac b u) :=
  Real.nonNeg_mul Circle.nonNeg_halfR h

/-- `1 + σ xᵢ ≥ 0` in the cube, axis by axis. -/
theorem cube_side_x {x : V3} (h : InCube x) (b : Bool) :
    Real.NonNeg (Real.add Real.one (Real.mul (sg b Real.one) x.1)) :=
  Real.nonNeg_congr
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (dot_ax_flip .x b x)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg b Real.one, x.1, x.2.1, x.2.2])
        (1 + -(-(Ring.v 0 * Ring.v 1 + 0 * Ring.v 2 + 0 * Ring.v 3))) (1 + Ring.v 0 * Ring.v 1) rfl))
    (h .x (!b))

theorem cube_side_y {x : V3} (h : InCube x) (b : Bool) :
    Real.NonNeg (Real.add Real.one (Real.mul (sg b Real.one) x.2.1)) :=
  Real.nonNeg_congr
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (dot_ax_flip .y b x)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg b Real.one, x.1, x.2.1, x.2.2])
        (1 + -(-(0 * Ring.v 1 + Ring.v 0 * Ring.v 2 + 0 * Ring.v 3))) (1 + Ring.v 0 * Ring.v 2) rfl))
    (h .y (!b))

theorem cube_side_z {x : V3} (h : InCube x) (b : Bool) :
    Real.NonNeg (Real.add Real.one (Real.mul (sg b Real.one) x.2.2)) :=
  Real.nonNeg_congr
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (dot_ax_flip .z b x)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg b Real.one, x.1, x.2.1, x.2.2])
        (1 + -(-(0 * Ring.v 1 + 0 * Ring.v 2 + Ring.v 0 * Ring.v 3))) (1 + Ring.v 0 * Ring.v 3) rfl))
    (h .z (!b))

theorem cube_wsum (x : V3) : Real.Eqv (wsum (cubeW x) cIdx) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) Real.one))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    (((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) + 0)))))))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * 1))) rfl
theorem cube_v1 (x : V3) : Real.Eqv ((vsum (cubeW x) vert cIdx).1) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.1))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    (((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + 0)))))))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 1))) rfl
theorem cube_v2 (x : V3) : Real.Eqv ((vsum (cubeW x) vert cIdx).2.1) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.2.1))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    (((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + 0)))))))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 2))) rfl
theorem cube_v3 (x : V3) : Real.Eqv ((vsum (cubeW x) vert cIdx).2.2) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.2.2))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    (((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + (-1) * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + (-1) * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + (-1) * Ring.v 3))) * (-1) + ((((Ring.v 0 * (1 + 1 * Ring.v 1)) * (Ring.v 0 * (1 + 1 * Ring.v 2))) * (Ring.v 0 * (1 + 1 * Ring.v 3))) * 1 + 0)))))))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 3))) rfl


/-- **The cube is the convex hull of its eight vertices** (those of `T` and `−T`). -/
theorem inCube_iff_hull (x : V3) : InCube x ↔ Hull cIdx vert x :=
  ⟨fun h => ⟨cubeW x,
      fun i _ => Real.nonNeg_mul (Real.nonNeg_mul (fac_nonneg (cube_side_x h i.1))
        (fac_nonneg (cube_side_y h i.2.1))) (fac_nonneg (cube_side_z h i.2.2)),
      Real.eqv_trans (cube_wsum x) (Real.eqv_trans (twoh_mul _) (Real.eqv_trans (twoh_mul _) (Real.eqv_trans (twoh_mul _)
        (Real.eqv_refl _)))),
      ⟨Real.eqv_symm (Real.eqv_trans (cube_v1 x) (Real.eqv_trans (twoh_mul _) (Real.eqv_trans (twoh_mul _) (twoh_mul _)))),
       Real.eqv_symm (Real.eqv_trans (cube_v2 x) (Real.eqv_trans (twoh_mul _) (Real.eqv_trans (twoh_mul _) (twoh_mul _)))),
       Real.eqv_symm (Real.eqv_trans (cube_v3 x) (Real.eqv_trans (twoh_mul _) (Real.eqv_trans (twoh_mul _) (twoh_mul _))))⟩⟩,
   fun h c t => hull_le (ax c t) h (fun i _ => ax_vert_le c t i)⟩

/-- The tetrahedra's weights: `(1 + ⟨v, x⟩)/4`. -/
def tetW (x : V3) (s : B3) : Real := Real.mul (Real.mul halfR halfR) (Real.add Real.one (dot (vert s) x))

theorem tet_side {x : V3} {s : B3} (h : Real.Le (dot (vert (Poly.flip3 s)) x) Real.one) :
    Real.NonNeg (tetW x s) :=
  Real.nonNeg_mul (Real.nonNeg_mul Circle.nonNeg_halfR Circle.nonNeg_halfR)
    (Real.nonNeg_congr
      (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (dot_flip s x)))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [dot (vert s) x]) (1 + -(-Ring.v 0)) (1 + Ring.v 0) rfl))
      h)

theorem tet_wsum (x : V3) : Real.Eqv (wsum (tetW x) tIdx) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) Real.one)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * 1)) rfl
theorem tet_v1 (x : V3) : Real.Eqv ((vsum (tetW x) vert tIdx).1) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.1)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) * 1 + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 1)) rfl
theorem tet_v2 (x : V3) : Real.Eqv ((vsum (tetW x) vert tIdx).2.1) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.2.1)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) * 1 + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 2)) rfl
theorem tet_v3 (x : V3) : Real.Eqv ((vsum (tetW x) vert tIdx).2.2) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.2.2)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) * 1 + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 3)) rfl
theorem tetn_wsum (x : V3) : Real.Eqv (wsum (tetW x) tnIdx) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) Real.one)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * 1)) rfl
theorem tetn_v1 (x : V3) : Real.Eqv ((vsum (tetW x) vert tnIdx).1) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.1)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) * 1 + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 1)) rfl
theorem tetn_v2 (x : V3) : Real.Eqv ((vsum (tetW x) vert tnIdx).2.1) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.2.1)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) * 1 + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 2)) rfl
theorem tetn_v3 (x : V3) : Real.Eqv ((vsum (tetW x) vert tnIdx).2.2) (Real.mul (Real.add halfR halfR) (Real.mul (Real.add halfR halfR) x.2.2)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2])
    ((((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + (-1) * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + (((Ring.v 0 * Ring.v 0) * (1 + (((-1) * Ring.v 1 + 1 * Ring.v 2) + 1 * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + (-1) * Ring.v 2) + 1 * Ring.v 3))) * 1 + (((Ring.v 0 * Ring.v 0) * (1 + ((1 * Ring.v 1 + 1 * Ring.v 2) + (-1) * Ring.v 3))) * (-1) + 0)))))
    ((Ring.v 0 + Ring.v 0) * ((Ring.v 0 + Ring.v 0) * Ring.v 3)) rfl


/-- **The tetrahedron `T` is the convex hull of its four vertices.** -/
theorem inTet_iff_hull (x : V3) : InTet x ↔ Hull tIdx vert x :=
  ⟨fun h => ⟨tetW x, fun i hi => tet_side (h _ (odd3_flip3_of_true (tIdx_odd i hi))),
      Real.eqv_trans (tet_wsum x) (Real.eqv_trans (twoh_mul _) (twoh_mul _)),
      ⟨Real.eqv_symm (Real.eqv_trans (tet_v1 x) (Real.eqv_trans (twoh_mul _) (twoh_mul _))),
       Real.eqv_symm (Real.eqv_trans (tet_v2 x) (Real.eqv_trans (twoh_mul _) (twoh_mul _))),
       Real.eqv_symm (Real.eqv_trans (tet_v3 x) (Real.eqv_trans (twoh_mul _) (twoh_mul _)))⟩⟩,
   fun h s hs => hull_le (vert s) h (fun i hi => vert_dot_le s i (eq3_false_of_odd s i hs (tIdx_odd i hi)))⟩

/-- **The tetrahedron `−T` is the convex hull of its four vertices.** -/
theorem inTetNeg_iff_hull (x : V3) : InTetNeg x ↔ Hull tnIdx vert x :=
  ⟨fun h => ⟨tetW x, fun i hi => tet_side (h _ (odd3_flip3_of_false (not_true_eq (tnIdx_even i hi)))),
      Real.eqv_trans (tetn_wsum x) (Real.eqv_trans (twoh_mul _) (twoh_mul _)),
      ⟨Real.eqv_symm (Real.eqv_trans (tetn_v1 x) (Real.eqv_trans (twoh_mul _) (twoh_mul _))),
       Real.eqv_symm (Real.eqv_trans (tetn_v2 x) (Real.eqv_trans (twoh_mul _) (twoh_mul _))),
       Real.eqv_symm (Real.eqv_trans (tetn_v3 x) (Real.eqv_trans (twoh_mul _) (twoh_mul _)))⟩⟩,
   fun h s hs => hull_le (vert s) h
     (fun i hi => vert_dot_le s i (eq3_false_of_odd' s i hs (not_true_eq (tnIdx_even i hi))))⟩

/-! ### The octahedron, through absolute values -/

/-- `|u| = √(u²)`, the modulus of `u` as a complex number (module 48). -/
def absR (u : Real) : Real := Circle.absC ⟨u, Real.zero⟩

theorem le_absR (u : Real) : Real.Le u (absR u) := Circle.re_le_absC ⟨u, Real.zero⟩

theorem neg_le_absR (u : Real) : Real.Le (Real.neg u) (absR u) :=
  Real.le_congr' (Real.eqv_refl _)
    (Real.sqrt_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u])
      (-Ring.v 0 * -Ring.v 0 + 0 * 0) (Ring.v 0 * Ring.v 0 + 0 * 0) rfl))
    (Circle.re_le_absC ⟨Real.neg u, Real.zero⟩)

/-- `u ≤ z` and `−u ≤ z` give `|u| ≤ z`. -/
theorem absR_le {u z : Real} (h1 : Real.Le u z) (h2 : Real.Le (Real.neg u) z) : Real.Le (absR u) z :=
  have hz : Real.NonNeg z :=
    Real.nonNeg_congr
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, u, z])
          (Ring.v 0 * (Ring.v 2 + -Ring.v 1 + (Ring.v 2 + -(-Ring.v 1)))) ((Ring.v 0 + Ring.v 0) * Ring.v 2) rfl)
        (twoh_mul z))
      (Real.nonNeg_mul Circle.nonNeg_halfR (Real.nonNeg_add h1 h2))
  Circle.sqrt_le_of_le_mul_self (Real.nonNeg_add (Real.nonNeg_mul_self u) (Real.nonNeg_mul_self Real.zero)) hz
    (Real.nonNeg_congr
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u, z])
        ((Ring.v 1 + -Ring.v 0) * (Ring.v 1 + -(-Ring.v 0))) (Ring.v 1 * Ring.v 1 + -(Ring.v 0 * Ring.v 0 + 0 * 0)) rfl)
      (Real.nonNeg_mul h1 h2))

/-- The octahedron's slack `1 − |x₁| − |x₂| − |x₃|`. -/
def slack (x : V3) : Real :=
  Real.add (Real.add (Real.add Real.one (Real.neg (absR x.1))) (Real.neg (absR x.2.1))) (Real.neg (absR x.2.2))

theorem stepA {x : V3} (h : InOct x) (b c : Bool) :
    Real.Le (absR x.1) (Real.add (Real.add Real.one (Real.neg (Real.mul (sg b Real.one) x.2.1)))
      (Real.neg (Real.mul (sg c Real.one) x.2.2))) :=
  absR_le
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg b Real.one, sg c Real.one, x.1, x.2.1, x.2.2])
      (1 + -((1 * Ring.v 2 + Ring.v 0 * Ring.v 3) + Ring.v 1 * Ring.v 4))
      ((1 + -(Ring.v 0 * Ring.v 3) + -(Ring.v 1 * Ring.v 4)) + -Ring.v 2) rfl) (h (true, b, c)))
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg b Real.one, sg c Real.one, x.1, x.2.1, x.2.2])
      (1 + -((-1 * Ring.v 2 + Ring.v 0 * Ring.v 3) + Ring.v 1 * Ring.v 4))
      ((1 + -(Ring.v 0 * Ring.v 3) + -(Ring.v 1 * Ring.v 4)) + -(-Ring.v 2)) rfl) (h (false, b, c)))

theorem stepB {x : V3} (h : InOct x) (c : Bool) :
    Real.Le (absR x.2.1) (Real.add (Real.add Real.one (Real.neg (absR x.1))) (Real.neg (Real.mul (sg c Real.one) x.2.2))) :=
  absR_le
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg c Real.one, x.2.1, x.2.2, absR x.1])
      ((1 + -(1 * Ring.v 1) + -(Ring.v 0 * Ring.v 2)) + -Ring.v 3)
      ((1 + -Ring.v 3 + -(Ring.v 0 * Ring.v 2)) + -Ring.v 1) rfl) (stepA h true c))
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [sg c Real.one, x.2.1, x.2.2, absR x.1])
      ((1 + -(-1 * Ring.v 1) + -(Ring.v 0 * Ring.v 2)) + -Ring.v 3)
      ((1 + -Ring.v 3 + -(Ring.v 0 * Ring.v 2)) + -(-Ring.v 1)) rfl) (stepA h false c))

theorem stepC {x : V3} (h : InOct x) :
    Real.Le (absR x.2.2) (Real.add (Real.add Real.one (Real.neg (absR x.1))) (Real.neg (absR x.2.1))) :=
  absR_le
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.2.2, absR x.1, absR x.2.1])
      ((1 + -Ring.v 1 + -(1 * Ring.v 0)) + -Ring.v 2)
      ((1 + -Ring.v 1 + -Ring.v 2) + -Ring.v 0) rfl) (stepB h true))
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.2.2, absR x.1, absR x.2.1])
      ((1 + -Ring.v 1 + -(-1 * Ring.v 0)) + -Ring.v 2)
      ((1 + -Ring.v 1 + -Ring.v 2) + -(-Ring.v 0)) rfl) (stepB h false))

/-- **In the octahedron, `|x₁| + |x₂| + |x₃| ≤ 1`.** -/
theorem slack_nonneg {x : V3} (h : InOct x) : Real.NonNeg (slack x) := stepC h



/-- The octahedron's weights: positive and negative parts, the slack shared by `±e₁`. -/
def octW (x : V3) : Axis × Bool → Real
  | (.x, true) => Real.add (Real.mul halfR (Real.add (absR x.1) x.1)) (Real.mul halfR (slack x))
  | (.x, false) => Real.add (Real.mul halfR (Real.add (absR x.1) (Real.neg x.1))) (Real.mul halfR (slack x))
  | (.y, true) => Real.mul halfR (Real.add (absR x.2.1) x.2.1)
  | (.y, false) => Real.mul halfR (Real.add (absR x.2.1) (Real.neg x.2.1))
  | (.z, true) => Real.mul halfR (Real.add (absR x.2.2) x.2.2)
  | (.z, false) => Real.mul halfR (Real.add (absR x.2.2) (Real.neg x.2.2))

theorem pos_part (u : Real) : Real.NonNeg (Real.mul halfR (Real.add (absR u) u)) :=
  Real.nonNeg_mul Circle.nonNeg_halfR (Real.nonNeg_congr
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [absR u, u]) (Ring.v 0 + -(-Ring.v 1)) (Ring.v 0 + Ring.v 1) rfl)
    (neg_le_absR u))

theorem neg_part (u : Real) : Real.NonNeg (Real.mul halfR (Real.add (absR u) (Real.neg u))) :=
  Real.nonNeg_mul Circle.nonNeg_halfR (le_absR u)

theorem octW_nonneg {x : V3} (h : InOct x) : ∀ i : Axis × Bool, Real.NonNeg (octW x i)
  | (.x, true) => Real.nonNeg_add (pos_part _) (Real.nonNeg_mul Circle.nonNeg_halfR (slack_nonneg h))
  | (.x, false) => Real.nonNeg_add (neg_part _) (Real.nonNeg_mul Circle.nonNeg_halfR (slack_nonneg h))
  | (.y, true) => pos_part _
  | (.y, false) => neg_part _
  | (.z, true) => pos_part _
  | (.z, false) => neg_part _

theorem oct_wsum (x : V3) : Real.Eqv (wsum (octW x) oIdx) (Real.mul (Real.add halfR halfR) Real.one) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2, absR x.1, absR x.2.1, absR x.2.2])
    ((((Ring.v 0 * (Ring.v 4 + Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) + (((Ring.v 0 * (Ring.v 4 + -Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) + ((Ring.v 0 * (Ring.v 5 + Ring.v 2)) + ((Ring.v 0 * (Ring.v 5 + -Ring.v 2)) + ((Ring.v 0 * (Ring.v 6 + Ring.v 3)) + ((Ring.v 0 * (Ring.v 6 + -Ring.v 3)) + 0)))))))
    ((Ring.v 0 + Ring.v 0) * 1) rfl
theorem oct_v1 (x : V3) : Real.Eqv ((vsum (octW x) axv oIdx).1) (Real.mul (Real.add halfR halfR) x.1) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2, absR x.1, absR x.2.1, absR x.2.2])
    ((((Ring.v 0 * (Ring.v 4 + Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) * 1 + (((Ring.v 0 * (Ring.v 4 + -Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) * (-1) + ((Ring.v 0 * (Ring.v 5 + Ring.v 2)) * 0 + ((Ring.v 0 * (Ring.v 5 + -Ring.v 2)) * 0 + ((Ring.v 0 * (Ring.v 6 + Ring.v 3)) * 0 + ((Ring.v 0 * (Ring.v 6 + -Ring.v 3)) * 0 + 0)))))))
    ((Ring.v 0 + Ring.v 0) * Ring.v 1) rfl
theorem oct_v2 (x : V3) : Real.Eqv ((vsum (octW x) axv oIdx).2.1) (Real.mul (Real.add halfR halfR) x.2.1) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2, absR x.1, absR x.2.1, absR x.2.2])
    ((((Ring.v 0 * (Ring.v 4 + Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) * 0 + (((Ring.v 0 * (Ring.v 4 + -Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) * 0 + ((Ring.v 0 * (Ring.v 5 + Ring.v 2)) * 1 + ((Ring.v 0 * (Ring.v 5 + -Ring.v 2)) * (-1) + ((Ring.v 0 * (Ring.v 6 + Ring.v 3)) * 0 + ((Ring.v 0 * (Ring.v 6 + -Ring.v 3)) * 0 + 0)))))))
    ((Ring.v 0 + Ring.v 0) * Ring.v 2) rfl
theorem oct_v3 (x : V3) : Real.Eqv ((vsum (octW x) axv oIdx).2.2) (Real.mul (Real.add halfR halfR) x.2.2) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x.1, x.2.1, x.2.2, absR x.1, absR x.2.1, absR x.2.2])
    ((((Ring.v 0 * (Ring.v 4 + Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) * 0 + (((Ring.v 0 * (Ring.v 4 + -Ring.v 1)) + Ring.v 0 * (((1 + -Ring.v 4) + -Ring.v 5) + -Ring.v 6)) * 0 + ((Ring.v 0 * (Ring.v 5 + Ring.v 2)) * 0 + ((Ring.v 0 * (Ring.v 5 + -Ring.v 2)) * 0 + ((Ring.v 0 * (Ring.v 6 + Ring.v 3)) * 1 + ((Ring.v 0 * (Ring.v 6 + -Ring.v 3)) * (-1) + 0)))))))
    ((Ring.v 0 + Ring.v 0) * Ring.v 3) rfl

/-- **The octahedron is the convex hull of its six vertices.** -/
theorem inOct_iff_hull (x : V3) : InOct x ↔ Hull oIdx axv x :=
  ⟨fun h => ⟨octW x, fun i _ => octW_nonneg h i,
      Real.eqv_trans (oct_wsum x) (Real.eqv_trans (twoh_mul _)
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 1 1 rfl)),
      ⟨Real.eqv_symm (Real.eqv_trans (oct_v1 x) (twoh_mul _)),
       Real.eqv_symm (Real.eqv_trans (oct_v2 x) (twoh_mul _)),
       Real.eqv_symm (Real.eqv_trans (oct_v3 x) (twoh_mul _))⟩⟩,
   fun h s => hull_le (vert s) h (fun i _ => vert_ax_le s i.1 i.2)⟩

/-! ## The lattice of the four solids -/

/-- **The octahedron is the intersection of the two tetrahedra.** -/
theorem inOct_iff (x : V3) : InOct x ↔ InTet x ∧ InTetNeg x :=
  ⟨fun h => ⟨fun s _ => h s, fun s _ => h s⟩,
   fun ⟨h1, h2⟩ s => match hs : Poly.odd3 s with
     | false => h1 s hs
     | true => h2 s hs⟩

/-- **Each tetrahedron lies in the cube.** -/
theorem inTet_inCube {x : V3} (h : InTet x) : InCube x :=
  fun c t => hull_le (ax c t) ((inTet_iff_hull x).1 h) (fun i _ => ax_vert_le c t i)

theorem inTetNeg_inCube {x : V3} (h : InTetNeg x) : InCube x :=
  fun c t => hull_le (ax c t) ((inTetNeg_iff_hull x).1 h) (fun i _ => ax_vert_le c t i)

/-- `3 ≤ 1` fails. -/
theorem not_three_le_one : ¬ Real.Le (dot (vert (true, true, true)) (vert (true, true, true))) Real.one := fun h =>
  (Real.nonNeg_iff_not_pos_neg _).1 h
    (Real.pos_congr
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + 1) (-(1 + -((1 * 1 + 1 * 1) + 1 * 1))) rfl)
      (Real.pos_add Real.pos_one Real.pos_one))

theorem not_three_le_one' : ¬ Real.Le (dot (vert (false, false, false)) (vert (false, false, false))) Real.one := fun h =>
  (Real.nonNeg_iff_not_pos_neg _).1 h
    (Real.pos_congr
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [])
        (1 + 1) (-(1 + -((-1 * -1 + -1 * -1) + -1 * -1))) rfl)
      (Real.pos_add Real.pos_one Real.pos_one))

/-- **`T` is not contained in `−T`**: its vertex `(1, 1, 1)` is in `T` and not in `−T`. -/
theorem tet_not_sub : InTet (vert (true, true, true)) ∧ ¬ InTetNeg (vert (true, true, true)) :=
  ⟨fun s hs => vert_dot_le s _ (eq3_false_of_odd s _ hs rfl), fun h => not_three_le_one (h _ rfl)⟩

/-- **`−T` is not contained in `T`**: its vertex `(−1, −1, −1)` is in `−T` and not in `T`. -/
theorem tetNeg_not_sub : InTetNeg (vert (false, false, false)) ∧ ¬ InTet (vert (false, false, false)) :=
  ⟨fun s hs => vert_dot_le s _ (eq3_false_of_odd' s _ hs rfl), fun h => not_three_le_one' (h _ rfl)⟩

/-! ## The exchange -/

/-- **The exchange sends the octahedron to the cube.** -/
theorem pol_oct (y : V3) : Pol InOct y ↔ InCube y :=
  ⟨fun hP c t => le_one_of_ge_neg_one (hP (ax c (!t)) (fun s => vert_ax_le s c (!t))) (dot_ax_flip c t y),
   fun hy => pol_of_hull (fun x hx => (inOct_iff_hull x).1 hx)
     (fun i _ => Real.le_congr' (Real.eqv_symm (dot_negv_ax i.1 i.2 y)) (Real.eqv_refl _) (hy i.1 (!i.2)))⟩

/-- **The exchange sends the cube to the octahedron.** -/
theorem pol_cube (y : V3) : Pol InCube y ↔ InOct y :=
  ⟨fun hP s => le_one_of_ge_neg_one (hP (vert (Poly.flip3 s)) (fun c t => ax_vert_le c t _)) (dot_flip s y),
   fun hy => pol_of_hull (fun x hx => (inCube_iff_hull x).1 hx)
     (fun i _ => Real.le_congr' (Real.eqv_symm (dot_negv_vert i y)) (Real.eqv_refl _) (hy (Poly.flip3 i)))⟩

/-- **The exchange fixes the tetrahedron `T`.** -/
theorem pol_tet (y : V3) : Pol InTet y ↔ InTet y :=
  ⟨fun hP s hs => le_one_of_ge_neg_one
      (hP (vert (Poly.flip3 s)) (fun s' hs' => vert_dot_le s' _ (eq3_false_of_odd s' _ hs' (odd3_flip3_of_false hs))))
      (dot_flip s y),
   fun hy => pol_of_hull (fun x hx => (inTet_iff_hull x).1 hx)
     (fun i hi => Real.le_congr' (Real.eqv_symm (dot_negv_vert i y)) (Real.eqv_refl _)
       (hy (Poly.flip3 i) (odd3_flip3_of_true (tIdx_odd i hi))))⟩

/-- **The exchange fixes the tetrahedron `−T`.** -/
theorem pol_tetNeg (y : V3) : Pol InTetNeg y ↔ InTetNeg y :=
  ⟨fun hP s hs => le_one_of_ge_neg_one
      (hP (vert (Poly.flip3 s)) (fun s' hs' => vert_dot_le s' _ (eq3_false_of_odd' s' _ hs' (odd3_flip3_of_true hs))))
      (dot_flip s y),
   fun hy => pol_of_hull (fun x hx => (inTetNeg_iff_hull x).1 hx)
     (fun i hi => Real.le_congr' (Real.eqv_symm (dot_negv_vert i y)) (Real.eqv_refl _)
       (hy (Poly.flip3 i) (odd3_flip3_of_false (not_true_eq (tnIdx_even i hi)))))⟩

/-- **The tetrahedron is the fixed point of the exchange between the cube and the octahedron**
(summary): the four solids form a lattice with the octahedron as the intersection of the two
tetrahedra, the cube as the convex hull of their vertices, and the tetrahedra incomparable; the
exchange reverses inclusion, sends the octahedron and the cube to each other, and fixes each
tetrahedron. -/
theorem polar_exchange :
    (∀ x, InOct x ↔ InTet x ∧ InTetNeg x) ∧
    (∀ x, InTet x → InCube x) ∧ (∀ x, InTetNeg x → InCube x) ∧
    (∀ x, InCube x ↔ Hull cIdx vert x) ∧
    (InTet (vert (true, true, true)) ∧ ¬ InTetNeg (vert (true, true, true))) ∧
    (InTetNeg (vert (false, false, false)) ∧ ¬ InTet (vert (false, false, false))) ∧
    (∀ y, Pol InOct y ↔ InCube y) ∧ (∀ y, Pol InCube y ↔ InOct y) ∧
    (∀ y, Pol InTet y ↔ InTet y) ∧ (∀ y, Pol InTetNeg y ↔ InTetNeg y) :=
  ⟨inOct_iff, fun _ => inTet_inCube, fun _ => inTetNeg_inCube, inCube_iff_hull, tet_not_sub, tetNeg_not_sub,
   pol_oct, pol_cube, pol_tet, pol_tetNeg⟩

end Polar

end Geometry
