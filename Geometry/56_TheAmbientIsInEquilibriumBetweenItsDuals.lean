import Geometry.«55_TheMediatorsSpanSpaceAndTurnIt»

/-!
# 56 — The ambient is in equilibrium between its duals

(Title approved by the author 2026-12-22. Outline: "the ambient is in equilibrium via
mediation and the weld", "the cuboctahedron as ambient, cube as outward order, octahedron as
mediator".) No axioms.

The polyhedra are finite configurations of integer points of space; their combinatorics are
finite computations (over core `Int`, checked by `rfl`), and their link to the mediators of the
quaternions is proved over the reals.

* **The octahedron is the mediator** (`Poly.oct`, `Poly.oct_eq`): the integer points of the unit
  box of norm `1` are the six `±e₁, ±e₂, ±e₃`; in the quaternions they are `±i, ±j, ±k`, and each
  squares to `−1` (`Vec3.oct_mediators`).
* **The cuboctahedron is the ambient** (`Poly.cubo`): its twelve vertices are exactly the sums of
  two orthogonal mediators (`Poly.cubo_sums`, `Poly.sums_cubo`); every vertex has length² `2` and
  its nearest neighbours lie at distance² `2`: **radius = edge**, the vector equilibrium
  (`Poly.cubo_equilibrium`); each vertex has four neighbours (`Poly.cubo_degree`), and its faces
  are `8` triangles and `6` squares (`Poly.cubo_faces`).
* **The cube** (`Poly.cube`): eight vertices of length² `3`, three neighbours each; **dual to the
  octahedron**: each octahedron vertex is the centre of a square face of the cube and each cube
  vertex the centre of a triangular face of the octahedron (`Poly.cube_oct_dual`).
* **The rhombic dodecahedron** (`Poly.rhomb`): the cube together with the doubled octahedron
  (`14` vertices); **dual to the cuboctahedron**: each cuboctahedron vertex `w` is the normal of a
  rhombic face `⟨r, w⟩ = 2` with four vertices, and no vertex lies beyond it
  (`Poly.rhomb_cubo_dual`).
* **The cube is the outward order on three covers** (`Poly.outward_order_is_cube`; reading
  approved by the author 2026-12-22): with a cover on each axis, the outward order sees only whether each is
  inhabited (module 19), so it has exactly eight classes, empty or inhabited on each axis
  (`Poly.outward3_iff`, `Poly.outward3_equiv_iff`, `Poly.cls_rep`); as `(±1, ±1, ±1)` they are the
  cube, and one class is a step above another exactly along an edge of the cube
  (`Poly.classes_cube`, `Poly.adj_one_way`); all-empty and all-inhabited are opposite vertices
  (`Poly.bottom_top`).
* **The two tetrahedra** (reading approved by the author 2026-12-22): the cube's vertices split by
  parity into two regular tetrahedra `T` and `−T` (`Poly.tetra_halves`), the classes with an odd and
  an even number of inhabited axes; flipping every axis, which is negation, exchanges them
  (`Poly.tetra_neg`, `Poly.tetra_classes`); the dual of `T` is `−T` (`Poly.tetra_dual`); means within
  a tetrahedron are the octahedron (`Poly.tetra_within_means`), means across them along the cube's
  edges are the cuboctahedron (`Poly.tetra_across_means`).
-/

namespace Geometry

open NumberTheory

namespace Poly

/-- An integer point of space. -/
abbrev P3 : Type := Int × Int × Int

/-- Integer equality as a computed `Bool`. -/
def intEq (a b : Int) : Bool :=
  match Int.decEq a b with
  | isTrue _ => true
  | isFalse _ => false

def dot3 (u v : P3) : Int := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def add3 (u v : P3) : P3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def sub3 (u v : P3) : P3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def smul3 (a : Int) (u : P3) : P3 := (a * u.1, a * u.2.1, a * u.2.2)
def peq (u v : P3) : Bool := intEq u.1 v.1 && intEq u.2.1 v.2.1 && intEq u.2.2 v.2.2
/-- The squared length. -/
def n2 (u : P3) : Int := dot3 u u
/-- The squared distance. -/
def d2 (u v : P3) : Int := n2 (sub3 u v)
def sum3 : List P3 → P3
  | [] => (0, 0, 0)
  | u :: l => add3 u (sum3 l)
def mem3 (u : P3) (l : List P3) : Bool := l.any (peq u)

/-- The integer points of the unit box `{−1, 0, 1}³`. -/
def box : List P3 :=
  [(-1 : Int), 0, 1].flatMap fun x => [(-1 : Int), 0, 1].flatMap fun y => [(-1 : Int), 0, 1].map fun z => (x, y, z)

/-- **The octahedron**: the points of the box of length² `1`. -/
def oct : List P3 := box.filter fun v => intEq (n2 v) 1
/-- **The cuboctahedron**: the points of the box of length² `2`. -/
def cubo : List P3 := box.filter fun v => intEq (n2 v) 2
/-- **The cube**: the points of the box of length² `3`. -/
def cube : List P3 := box.filter fun v => intEq (n2 v) 3
/-- **The rhombic dodecahedron**: the cube with the doubled octahedron. -/
def rhomb : List P3 := cube ++ oct.map (smul3 2)

theorem oct_eq : oct = [(-1, 0, 0), (0, -1, 0), (0, 0, -1), (0, 0, 1), (0, 1, 0), (1, 0, 0)] := rfl

theorem counts : oct.length = 6 ∧ cubo.length = 12 ∧ cube.length = 8 ∧ rhomb.length = 14 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The cuboctahedron is the sums of two orthogonal mediators**: every vertex is such a sum… -/
theorem cubo_sums :
    cubo.all (fun w => oct.any fun u => oct.any fun v => intEq (dot3 u v) 0 && peq (add3 u v) w) = true := rfl

/-- …and every such sum is a vertex. -/
theorem sums_cubo :
    oct.all (fun u => oct.all fun v => !intEq (dot3 u v) 0 || mem3 (add3 u v) cubo) = true := rfl

/-- **The vector equilibrium**: every vertex has length² `2`, every other vertex lies at
distance² at least `2`, and each has a neighbour at distance² exactly `2`: radius = edge. -/
theorem cubo_equilibrium :
    cubo.all (fun w => intEq (n2 w) 2) = true ∧
    cubo.all (fun u => cubo.all fun v => peq u v || Nat.ble 2 (d2 u v).toNat) = true ∧
    cubo.all (fun u => cubo.any fun v => intEq (d2 u v) 2) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Each vertex of the cuboctahedron has four neighbours (`24` edges). -/
theorem cubo_degree : cubo.all (fun u => Nat.beq (cubo.filter fun v => intEq (d2 u v) 2).length 4) = true := rfl

/-- The faces of the cuboctahedron: in the direction of each cube vertex a triangle, of each
doubled octahedron vertex a square (the vertices maximizing `⟨r, w⟩ = 2`). -/
theorem cubo_faces :
    cube.all (fun r => Nat.beq (cubo.filter fun w => intEq (dot3 r w) 2).length 3) = true ∧
    (oct.map (smul3 2)).all (fun r => Nat.beq (cubo.filter fun w => intEq (dot3 r w) 2).length 4) = true ∧
    rhomb.all (fun r => cubo.all fun w => Nat.beq ((dot3 r w) - 2).toNat 0) = true :=
  ⟨rfl, rfl, rfl⟩

/-- The cube: length² `3`, three neighbours at distance² `4` each. -/
theorem cube_shape :
    cube.all (fun w => intEq (n2 w) 3) = true ∧
    cube.all (fun u => Nat.beq (cube.filter fun v => intEq (d2 u v) 4).length 3) = true :=
  ⟨rfl, rfl⟩

/-- **The cube and the octahedron are dual**: each octahedron vertex `u` is the centre of the
square face `⟨v, u⟩ = 1` of the cube (four vertices summing to `4u`), and each cube vertex `v` the
centre of the triangular face `⟨u, v⟩ = 1` of the octahedron (three vertices summing to `v`). -/
theorem cube_oct_dual :
    oct.all (fun u => Nat.beq (cube.filter fun v => intEq (dot3 u v) 1).length 4 &&
      peq (sum3 (cube.filter fun v => intEq (dot3 u v) 1)) (smul3 4 u)) = true ∧
    cube.all (fun v => Nat.beq (oct.filter fun u => intEq (dot3 u v) 1).length 3 &&
      peq (sum3 (oct.filter fun u => intEq (dot3 u v) 1)) v) = true :=
  ⟨rfl, rfl⟩

/-- **The rhombic dodecahedron and the cuboctahedron are dual**: each cuboctahedron vertex `w`
is the normal of a face `⟨r, w⟩ = 2` of the rhombic dodecahedron with four vertices (two of the
cube, two of the doubled octahedron: a rhombus), and no vertex lies beyond it. -/
theorem rhomb_cubo_dual :
    cubo.all (fun w => Nat.beq (rhomb.filter fun r => intEq (dot3 r w) 2).length 4 &&
      Nat.beq (cube.filter fun r => intEq (dot3 r w) 2).length 2) = true ∧
    cubo.all (fun w => rhomb.all fun r => Nat.beq ((dot3 r w) - 2).toNat 0) = true :=
  ⟨rfl, rfl⟩

end Poly

/-! ## The octahedron is the mediator -/

namespace Vec3

theorem neg_dot_self (v : Vec3) : Real.Eqv (dot (neg v) (neg v)) (dot v v) :=
  Real.add_congr (Real.add_congr (Ring.CRing.neg_mul_neg Real.cring _ _) (Ring.CRing.neg_mul_neg Real.cring _ _))
    (Ring.CRing.neg_mul_neg Real.cring _ _)

/-- **The six vertices of the octahedron are mediators**: `±e₁, ±e₂, ±e₃`, that is `±i, ±j, ±k`,
each square to `−1` in the quaternions. -/
theorem oct_mediators :
    ∀ v, (v = e1 ∨ v = neg e1 ∨ v = e2 ∨ v = neg e2 ∨ v = e3 ∨ v = neg e3) →
      NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (toQuat v) (toQuat v))
        (NumberTheory.Quat.neg NumberTheory.Quat.one) := by
  have h1 := dot_axes.1
  have h2 := dot_axes.2.1
  have h3 := dot_axes.2.2.1
  intro v hv
  refine (mul_self_iff v).2 ?_
  rcases hv with h | h | h | h | h | h <;> subst h
  · exact h1
  · exact Real.eqv_trans (neg_dot_self _) h1
  · exact h2
  · exact Real.eqv_trans (neg_dot_self _) h2
  · exact h3
  · exact Real.eqv_trans (neg_dot_self _) h3

end Vec3

namespace Poly

open Potentiality

/-! ## The cube is the outward order on three covers

Put a cover on each of the three axes. The outward order sees only whether a cover is inhabited
(`Distinction.outward_lt_iff`, module 19), so on three covers it has exactly eight classes, one for
each choice of empty or inhabited on each axis: the minimal binary of module 06, once per axis.
Ordered axis by axis, these classes are the vertices of the cube `(±1, ±1, ±1)`, and one class is
directly above another exactly when their vertices are joined by an edge of the cube. -/

/-- Three covers, one on each axis. -/
abbrev Cov3 : Type := Nat × Nat × Nat

/-- The outward order on three covers, axis by axis. -/
def Outward3 (a b : Cov3) : Prop :=
  Outward (Distinction.Seg a.1) (Distinction.Seg b.1) ∧ Outward (Distinction.Seg a.2.1) (Distinction.Seg b.2.1) ∧ Outward (Distinction.Seg a.2.2) (Distinction.Seg b.2.2)

theorem outward3_def (a b : Cov3) : Outward3 a b =
    (Outward (Distinction.Seg a.1) (Distinction.Seg b.1) ∧ Outward (Distinction.Seg a.2.1) (Distinction.Seg b.2.1) ∧ Outward (Distinction.Seg a.2.2) (Distinction.Seg b.2.2)) :=
  rfl

/-- Whether a cover is inhabited, computed. -/
def inhab : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- `inhab n` says `0 < n`. -/
theorem inhab_iff : (n : Nat) → inhab n = true ↔ 0 < n
  | 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | n + 1 => ⟨fun _ => Nat.zero_lt_succ n, fun _ => rfl⟩

/-- Implication between inhabitations, computed. -/
theorem imp_pos_iff : (a b : Nat) → (0 < a → 0 < b) ↔ (!inhab a || inhab b) = true
  | 0, _ => ⟨fun _ => rfl, fun _ h => absurd h (Nat.lt_irrefl 0)⟩
  | _ + 1, 0 => ⟨fun h => absurd (h (Nat.zero_lt_succ _)) (Nat.lt_irrefl 0), fun h => Bool.noConfusion h⟩
  | _ + 1, _ + 1 => ⟨fun _ => rfl, fun _ _ => Nat.zero_lt_succ _⟩

/-- The outward order on one axis is implication of inhabitation. -/
theorem outward_seg_iff (a b : Nat) : Outward (Distinction.Seg a) (Distinction.Seg b) ↔ (!inhab a || inhab b) = true :=
  (Distinction.outward_lt_iff a b).trans (imp_pos_iff a b)

/-- The class of three covers: which axes are inhabited. -/
def cls (a : Cov3) : Bool × Bool × Bool := (inhab a.1, inhab a.2.1, inhab a.2.2)

/-- Implication axis by axis. -/
def ble3 (s t : Bool × Bool × Bool) : Bool :=
  (!s.1 || t.1) && (!s.2.1 || t.2.1) && (!s.2.2 || t.2.2)

theorem and3_iff : (x y z : Bool) → (x && y && z) = true ↔ x = true ∧ y = true ∧ z = true
  | true, true, true => ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
  | false, _, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  | true, false, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2.1⟩
  | true, true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2.2⟩

/-- **The outward order on three covers is implication of their classes**, axis by axis. -/
theorem outward3_iff (a b : Cov3) : Outward3 a b ↔ ble3 (cls a) (cls b) = true :=
  ⟨fun ⟨h1, h2, h3⟩ => (and3_iff _ _ _).2
      ⟨(outward_seg_iff _ _).1 h1, (outward_seg_iff _ _).1 h2, (outward_seg_iff _ _).1 h3⟩,
   fun h => have ⟨h1, h2, h3⟩ := (and3_iff _ _ _).1 h
     ⟨(outward_seg_iff _ _).2 h1, (outward_seg_iff _ _).2 h2, (outward_seg_iff _ _).2 h3⟩⟩

theorem eq_of_imp_imp : (x y : Bool) → (!x || y) = true → (!y || x) = true → x = y
  | false, false, _, _ => rfl
  | true, true, _, _ => rfl
  | false, true, _, h => Bool.noConfusion h
  | true, false, h, _ => Bool.noConfusion h

theorem imp_refl : (x : Bool) → (!x || x) = true
  | false => rfl
  | true => rfl

/-- **Outward-equivalent covers are exactly those with the same class.** -/
theorem outward3_equiv_iff (a b : Cov3) : (Outward3 a b ∧ Outward3 b a) ↔ cls a = cls b :=
  ⟨fun ⟨hab, hba⟩ =>
    have ⟨p1, p2, p3⟩ := (and3_iff _ _ _).1 ((outward3_iff a b).1 hab)
    have ⟨q1, q2, q3⟩ := (and3_iff _ _ _).1 ((outward3_iff b a).1 hba)
    have e1 : inhab a.1 = inhab b.1 := eq_of_imp_imp _ _ p1 q1
    have e2 : inhab a.2.1 = inhab b.2.1 := eq_of_imp_imp _ _ p2 q2
    have e3 : inhab a.2.2 = inhab b.2.2 := eq_of_imp_imp _ _ p3 q3
    show (inhab a.1, inhab a.2.1, inhab a.2.2) = (inhab b.1, inhab b.2.1, inhab b.2.2) by
      rw [e1, e2, e3],
   fun h => ⟨(outward3_iff a b).2 (h ▸ (and3_iff _ _ _).2 ⟨imp_refl _, imp_refl _, imp_refl _⟩),
     (outward3_iff b a).2 (h ▸ (and3_iff _ _ _).2 ⟨imp_refl _, imp_refl _, imp_refl _⟩)⟩⟩

/-- `0` for empty, `1` for inhabited. -/
def bit : Bool → Nat
  | false => 0
  | true => 1

/-- A representative of each class. -/
def rep (s : Bool × Bool × Bool) : Cov3 := (bit s.1, bit s.2.1, bit s.2.2)

theorem inhab_bit : (x : Bool) → inhab (bit x) = x
  | false => rfl
  | true => rfl

/-- **Every choice of empty or inhabited on each axis is a class.** -/
theorem cls_rep (s : Bool × Bool × Bool) : cls (rep s) = s :=
  show (inhab (bit s.1), inhab (bit s.2.1), inhab (bit s.2.2)) = s by
    rw [inhab_bit, inhab_bit, inhab_bit]

/-- The eight classes. -/
def classes : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun x => [false, true].flatMap fun y => [false, true].map fun z => (x, y, z)

theorem classes_length : classes.length = 8 := rfl

/-- A class as a vertex `(±1, ±1, ±1)`: `−1` for empty, `+1` for inhabited. -/
def sgn : Bool → Int
  | false => -1
  | true => 1

def vertex (s : Bool × Bool × Bool) : P3 := (sgn s.1, sgn s.2.1, sgn s.2.2)

/-- Two booleans differ. -/
def bdiff (x y : Bool) : Bool := (x && !y) || (!x && y)

/-- Exactly one of three. -/
def one3 (x y z : Bool) : Bool := (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

/-- One class lies directly above or below another: they differ on exactly one axis. -/
def adj (s t : Bool × Bool × Bool) : Bool := one3 (bdiff s.1 t.1) (bdiff s.2.1 t.2.1) (bdiff s.2.2 t.2.2)

/-- Boolean equality, computed. -/
def beq' (x y : Bool) : Bool := (x && y) || (!x && !y)

/-- **The classes are the vertices of the cube, and the order's steps are its edges**: the eight
vertices are exactly the cube of module 56 (`Poly.cube`), and two classes are a step apart
exactly when their vertices are at distance² `4`, an edge of the cube. -/
theorem classes_cube :
    classes.all (fun s => mem3 (vertex s) cube) = true ∧
    cube.all (fun v => classes.any fun s => peq (vertex s) v) = true ∧
    classes.all (fun s => classes.all fun t => beq' (adj s t) (intEq (d2 (vertex s) (vertex t)) 4)) = true :=
  ⟨rfl, rfl, rfl⟩

/-- In each step the order goes one way: `ble3` holds in exactly one direction between adjacent
classes. -/
theorem adj_one_way :
    classes.all (fun s => classes.all fun t => !adj s t || bdiff (ble3 s t) (ble3 t s)) = true := rfl

/-- The bottom class (all axes empty) and the top class (all inhabited) are opposite vertices. -/
theorem bottom_top :
    cls (0, 0, 0) = (false, false, false) ∧ vertex (false, false, false) = (-1, -1, -1) ∧
    vertex (true, true, true) = (1, 1, 1) := ⟨rfl, rfl, rfl⟩

/-- **The cube is the outward order on three covers** (summary). -/
theorem outward_order_is_cube :
    (∀ a b, Outward3 a b ↔ ble3 (cls a) (cls b) = true) ∧
    (∀ a b, (Outward3 a b ∧ Outward3 b a) ↔ cls a = cls b) ∧
    (∀ s, cls (rep s) = s) ∧ classes.length = 8 ∧
    classes.all (fun s => mem3 (vertex s) cube) = true ∧
    cube.all (fun v => classes.any fun s => peq (vertex s) v) = true ∧
    classes.all (fun s => classes.all fun t => beq' (adj s t) (intEq (d2 (vertex s) (vertex t)) 4)) = true :=
  ⟨outward3_iff, outward3_equiv_iff, cls_rep, rfl, classes_cube.1, classes_cube.2.1, classes_cube.2.2⟩

end Poly

namespace Poly

/-! ## The two tetrahedra in the cube

The cube's vertices split by parity into two regular tetrahedra: `T`, the vertices with an even
number of `−1` (an odd number of inhabited axes), and `−T`. Negation exchanges them, and so does
flipping empty and inhabited on every axis of the outward order's classes. The faces of `T` are
the planes `⟨x, −v⟩ = 1` for `v ∈ T`, so its dual is `−T`. Every edge of the cube joins `T` to `−T`.
Means within a tetrahedron (its edge midpoints) are the octahedron; means across, along the cube's
edges, are the cuboctahedron. -/

/-- Negation of a point. -/
def neg3 (u : P3) : P3 := (-u.1, -u.2.1, -u.2.2)

/-- The product of the coordinates (`±1` on the cube's vertices). -/
def par (v : P3) : Int := v.1 * v.2.1 * v.2.2

/-- The tetrahedron `T`: the cube's vertices with coordinate product `1`. -/
def tetra : List P3 := cube.filter fun v => intEq (par v) 1

/-- The tetrahedron `−T`: the cube's vertices with coordinate product `−1`. -/
def tetraNeg : List P3 := cube.filter fun v => intEq (par v) (-1)

theorem tetra_eq : tetra = [(-1, -1, 1), (-1, 1, -1), (1, -1, -1), (1, 1, 1)] := rfl
theorem tetraNeg_eq : tetraNeg = [(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)] := rfl

/-- The pairs of distinct entries of a list. -/
def pairs : List P3 → List (P3 × P3)
  | [] => []
  | u :: l => l.map (fun v => (u, v)) ++ pairs l

/-- **The cube's vertices split into two regular tetrahedra**: four vertices each, every cube vertex
in exactly one, all six edges of each at distance² `8`. -/
theorem tetra_halves :
    tetra.length = 4 ∧ tetraNeg.length = 4 ∧
    cube.all (fun v => bdiff (mem3 v tetra) (mem3 v tetraNeg)) = true ∧
    (pairs tetra).all (fun p => intEq (d2 p.1 p.2) 8) = true ∧
    (pairs tetraNeg).all (fun p => intEq (d2 p.1 p.2) 8) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Negation exchanges the two tetrahedra.** -/
theorem tetra_neg :
    tetra.all (fun v => mem3 (neg3 v) tetraNeg) = true ∧
    tetraNeg.all (fun v => mem3 (neg3 v) tetra) = true := ⟨rfl, rfl⟩

/-- Flip empty and inhabited on every axis. -/
def flip3 (s : Bool × Bool × Bool) : Bool × Bool × Bool := (!s.1, !s.2.1, !s.2.2)

/-- An odd number of inhabited axes. -/
def odd3 (s : Bool × Bool × Bool) : Bool := bdiff (bdiff s.1 s.2.1) s.2.2

/-- **In the outward order's classes**: `T` is the classes with an odd number of inhabited axes, and
flipping every axis is negation of the vertex, so it exchanges `T` and `−T`. -/
theorem tetra_classes :
    classes.all (fun s => beq' (mem3 (vertex s) tetra) (odd3 s)) = true ∧
    classes.all (fun s => peq (vertex (flip3 s)) (neg3 (vertex s))) = true ∧
    classes.all (fun s => bdiff (odd3 s) (odd3 (flip3 s))) = true := ⟨rfl, rfl, rfl⟩

/-- **The dual of `T` is `−T`**: for each `v ∈ T`, the other three vertices lie on the plane
`⟨x, −v⟩ = 1` and `v` itself at `⟨v, −v⟩ = −3`; so the faces of `T` have the normals `−T`
(and likewise with `T` and `−T` exchanged). -/
theorem tetra_dual :
    tetra.all (fun v => tetra.all fun u => peq u v || intEq (dot3 u (neg3 v)) 1) = true ∧
    tetra.all (fun v => intEq (dot3 v (neg3 v)) (-3)) = true ∧
    tetraNeg.all (fun v => tetraNeg.all fun u => peq u v || intEq (dot3 u (neg3 v)) 1) = true ∧
    tetraNeg.all (fun v => intEq (dot3 v (neg3 v)) (-3)) = true := ⟨rfl, rfl, rfl, rfl⟩

/-- **Means within a tetrahedron are the octahedron**: twice the edge midpoints of `T` (the sums of
its pairs) are exactly twice the octahedron's vertices, and the same for `−T`. -/
theorem tetra_within_means :
    (pairs tetra).all (fun p => mem3 (add3 p.1 p.2) (oct.map (smul3 2))) = true ∧
    (oct.map (smul3 2)).all (fun w => (pairs tetra).any fun p => peq (add3 p.1 p.2) w) = true ∧
    (pairs tetraNeg).all (fun p => mem3 (add3 p.1 p.2) (oct.map (smul3 2))) = true ∧
    (oct.map (smul3 2)).all (fun w => (pairs tetraNeg).any fun p => peq (add3 p.1 p.2) w) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Means across the tetrahedra are the cuboctahedron**: every edge of the cube (distance² `4`)
joins `T` to `−T`, and twice its midpoints are exactly twice the cuboctahedron's vertices. -/
theorem tetra_across_means :
    (pairs cube).all (fun p => !intEq (d2 p.1 p.2) 4 || bdiff (mem3 p.1 tetra) (mem3 p.2 tetra)) = true ∧
    (pairs cube).all (fun p => !intEq (d2 p.1 p.2) 4 || mem3 (add3 p.1 p.2) (cubo.map (smul3 2))) = true ∧
    (cubo.map (smul3 2)).all (fun w => (pairs cube).any fun p => intEq (d2 p.1 p.2) 4 && peq (add3 p.1 p.2) w) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## The shapes behind the counts -/

/-- The vertices of the cuboctahedron on the plane `⟨r, w⟩ = 2`. -/
def cuboFace (r : P3) : List P3 := cubo.filter fun w => intEq (dot3 r w) 2

/-- **The faces are regular**: on the 8 planes of the cube's vertices, equilateral triangles; on the 6 of the
doubled octahedron's, squares (from each vertex two at distance² `2` and one at `4`); and every edge lies
on exactly two of the 14 planes, so no face is missing. -/
theorem cubo_faces_regular :
    cube.all (fun r => (pairs (cuboFace r)).all fun p => intEq (d2 p.1 p.2) 2) = true ∧
    (oct.map (smul3 2)).all (fun r => (cuboFace r).all fun u =>
      Nat.beq ((cuboFace r).filter fun v => intEq (d2 u v) 2).length 2 &&
      Nat.beq ((cuboFace r).filter fun v => intEq (d2 u v) 4).length 1) = true ∧
    (pairs cubo).all (fun p => !intEq (d2 p.1 p.2) 2 ||
      Nat.beq (rhomb.filter fun r => intEq (dot3 r p.1) 2 && intEq (dot3 r p.2) 2).length 2) = true :=
  ⟨rfl, rfl, rfl⟩

/-- **The faces of the rhombic dodecahedron are rhombi**: on each, every vertex has exactly two neighbours at
distance² `3` (four equal sides). -/
theorem rhomb_faces_equal_sides :
    cubo.all (fun w => (rhomb.filter fun r => intEq (dot3 r w) 2).all fun u =>
      Nat.beq ((rhomb.filter fun r => intEq (dot3 r w) 2).filter fun v => intEq (d2 u v) 3).length 2) = true := rfl

/-- `t` is strictly above `s`. -/
def ble3s (s t : Bool × Bool × Bool) : Bool := ble3 s t && !(ble3 t s)

/-- `t` is directly above `s`: strictly above, with nothing strictly between. -/
def covers3 (s t : Bool × Bool × Bool) : Bool := ble3s s t && !(classes.any fun u => ble3s s u && ble3s u t)

/-- The cube's edges are the covering pairs of the outward order. -/
theorem adj_covers : classes.all (fun s => classes.all fun t => beq' (adj s t) (covers3 s t || covers3 t s)) = true := rfl

end Poly

end Geometry
