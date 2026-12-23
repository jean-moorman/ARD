import Geometry.«57_TheIntegralMediatorsAreTheVerticesOfTheOctahedron»

/-!
# 58 — The vector equilibrium is the weld of the jitterbug

(Title approved by the author 2026-12-22; definition of the jitterbug approved the same day: the
Eisenstein flex.) No axioms.

The jitterbug is the family of twelve points `(0, ±a, ±b)` and their cyclic permutations, for
weights `a, b ≥ 0` with `a² − ab + b² = 1` (`Jitter.pt`, `Jitter.Flex`). The geometry is proved once,
over any commutative ring up to a relation:

* **Eight rigid triangles** (`Jitter.tri`, indexed by `Bool³`, the eight classes of the outward
  order on three covers of module 56): each has all three sides of length² `2(a² − ab + b²)`
  (`Jitter.tri_rigid`), so `2` all along the flex (`Jitter.flex_rigid`); each of the twelve
  labelled points lies in exactly two of them (`Jitter.two_triangles`; at the ends, where the labels merge in
  pairs, each point lies in four, `Jitter.four_at_end`).
* **The exchange of the weights is a mirror**: swapping `a` and `b` reflects the configuration in
  a plane (`Jitter.mirror_pt`, an isometry, `Jitter.d2_mirror`) and keeps the flex
  (`Jitter.nf_comm`, `Jitter.flex_swap`). Its fixed points are `a = b` (`Jitter.swap_fixed_iff`).
* **The weld is the vector equilibrium**: every point lies at length² `a² + b²` (`Jitter.radius`)
  and `edge² − radius² = (a − b)²` (`Jitter.edge_sub_radius`), so at `a = b` the radius equals the
  edge (`Jitter.weld_radius_eq_edge`); on the real flex, radius = edge exactly at the weld
  (`Jitter.real_radius_eq_edge_iff`).
* **The ends are the octahedron**: at `b = 0` (or `a = 0`) the points coincide in pairs
  (`Jitter.end_b`, `Jitter.end_a`); on the reals, two distinct points coincide only there
  (`Jitter.coincide_end`), and on the flex not both weights vanish (`Jitter.flex_not_both`). Read
  (approved by the author 2026-12-22) as the minimal geometry that collapses onto itself.

The particular moments are computed where equality is decided:

* over the integers of module 20, `(1, 1)` is the cuboctahedron: twelve distinct points, each at
  length² `2`, each with four neighbours at distance² `2`, twenty-four edges
  (`Jitter.cubo_moment`); `(1, 0)` is the octahedron: the twelve points fall in pairs onto six,
  each at length² `1` (`Jitter.octa_moment`);
* over `ℚ(√5)` (module 31), `(1, φ)` is the icosahedron: twelve distinct points, `a² − ab + b² = 2`,
  thirty pairs at distance² `4`, five at each point, twenty triangles (`Jitter.icosa_moment`); the
  golden pair `(φ, 1)` is its mirror image. The real point of the flex with ratio `1 : φ` is
  `(1, φ)/√2`; the transfer of these counts to the reals is not formalized.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Jitter

/-- The three axes. -/
inductive Axis where
  | x
  | y
  | z

/-- A label: the axis on which a point is `0`, and the signs of `a` and `b`. -/
abbrev Lbl : Type := Axis × Bool × Bool

section Generic

variable {R : Type} (K : Ring.CRing R)

/-- `u` or `−u`. -/
def sg : Bool → R → R
  | true, u => u
  | false, u => K.neg u

/-- The twelve points `(0, ±a, ±b)` and their cyclic permutations. -/
def pt (a b : R) : Lbl → R × R × R
  | (.x, s, t) => (K.zero, sg K s a, sg K t b)
  | (.y, s, t) => (sg K t b, K.zero, sg K s a)
  | (.z, s, t) => (sg K s a, sg K t b, K.zero)

/-- The squared distance. -/
def d2 (p q : R × R × R) : R :=
  K.add (K.add (K.mul (K.add p.1 (K.neg q.1)) (K.add p.1 (K.neg q.1)))
      (K.mul (K.add p.2.1 (K.neg q.2.1)) (K.add p.2.1 (K.neg q.2.1))))
    (K.mul (K.add p.2.2 (K.neg q.2.2)) (K.add p.2.2 (K.neg q.2.2)))

/-- The norm form `a² − ab + b²`. -/
def nf (a b : R) : R := K.add (K.add (K.mul a a) (K.neg (K.mul a b))) (K.mul b b)

/-- The squared edge `2(a² − ab + b²)`. -/
def edge2 (a b : R) : R := K.add (nf K a b) (nf K a b)

/-- The squared radius `a² + b²`. -/
def rad2 (a b : R) : R := K.add (K.mul a a) (K.mul b b)

/-- The origin. -/
def origin : R × R × R := (K.zero, K.zero, K.zero)

theorem nf_def (a b : R) : nf K a b = K.add (K.add (K.mul a a) (K.neg (K.mul a b))) (K.mul b b) := rfl

/-- The eight triangles, one for each choice of signs `e`. -/
def tri (e : Bool × Bool × Bool) : Lbl × Lbl × Lbl :=
  ((.x, e.2.1, e.2.2), (.y, e.2.2, e.1), (.z, e.1, e.2.1))

/-- **The triangles are rigid**: every side of every triangle has length² `2(a² − ab + b²)`. -/
theorem tri_rigid (a b : R) : ∀ e : Bool × Bool × Bool,
    K.eqv (d2 K (pt K a b (tri e).1) (pt K a b (tri e).2.1)) (edge2 K a b) ∧
    K.eqv (d2 K (pt K a b (tri e).2.1) (pt K a b (tri e).2.2)) (edge2 K a b) ∧
    K.eqv (d2 K (pt K a b (tri e).1) (pt K a b (tri e).2.2)) (edge2 K a b)
  | (true, true, true) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 1) * (0 - Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0) + (Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0) + (0 - Ring.v 1) * (0 - Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 0) * (0 - Ring.v 0) + (Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1) + (Ring.v 1 - 0) * (Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (true, true, false) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 1) * (0 - Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0) + (-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0) + (0 - Ring.v 1) * (0 - Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 0) * (0 - Ring.v 0) + (Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (true, false, true) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 1) * (0 - Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0) + (0 - -Ring.v 1) * (0 - -Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 0) * (0 - Ring.v 0) + (-Ring.v 0 - -Ring.v 1) * (-Ring.v 0 - -Ring.v 1) + (Ring.v 1 - 0) * (Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (true, false, false) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 1) * (0 - Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0) + (0 - -Ring.v 1) * (0 - -Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - Ring.v 0) * (0 - Ring.v 0) + (-Ring.v 0 - -Ring.v 1) * (-Ring.v 0 - -Ring.v 1) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (false, true, true) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 1) * (0 - -Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0) + (Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0) + (0 - Ring.v 1) * (0 - Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 0) * (0 - -Ring.v 0) + (Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1) + (Ring.v 1 - 0) * (Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (false, true, false) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 1) * (0 - -Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0) + (-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0) + (0 - Ring.v 1) * (0 - Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 0) * (0 - -Ring.v 0) + (Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (false, false, true) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 1) * (0 - -Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (Ring.v 1 - Ring.v 0) * (Ring.v 1 - Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0) + (0 - -Ring.v 1) * (0 - -Ring.v 1) + (Ring.v 0 - 0) * (Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 0) * (0 - -Ring.v 0) + (-Ring.v 0 - -Ring.v 1) * (-Ring.v 0 - -Ring.v 1) + (Ring.v 1 - 0) * (Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩
  | (false, false, false) =>
    ⟨Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 1) * (0 - -Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 1 - -Ring.v 0) * (-Ring.v 1 - -Ring.v 0) + (0 - -Ring.v 1) * (0 - -Ring.v 1) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl,
     Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - -Ring.v 0) * (0 - -Ring.v 0) + (-Ring.v 0 - -Ring.v 1) * (-Ring.v 0 - -Ring.v 1) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0)) ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl⟩

/-- **Every point lies at length² `a² + b²`.** -/
theorem radius (a b : R) : ∀ l : Lbl, K.eqv (d2 K (pt K a b l) (origin K)) (rad2 K a b)
  | (.x, true, true) => Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - 0) * (0 - 0) + (Ring.v 0 - 0) * (Ring.v 0 - 0) + (Ring.v 1 - 0) * (Ring.v 1 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.x, true, false) => Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - 0) * (0 - 0) + (Ring.v 0 - 0) * (Ring.v 0 - 0) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.x, false, true) => Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - 0) * (0 - 0) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (Ring.v 1 - 0) * (Ring.v 1 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.x, false, false) => Ring.eqv_of_check K (Ring.env K [a, b]) ((0 - 0) * (0 - 0) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.y, true, true) => Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 1 - 0) * (Ring.v 1 - 0) + (0 - 0) * (0 - 0) + (Ring.v 0 - 0) * (Ring.v 0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.y, true, false) => Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 1 - 0) * (-Ring.v 1 - 0) + (0 - 0) * (0 - 0) + (Ring.v 0 - 0) * (Ring.v 0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.y, false, true) => Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 1 - 0) * (Ring.v 1 - 0) + (0 - 0) * (0 - 0) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.y, false, false) => Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 1 - 0) * (-Ring.v 1 - 0) + (0 - 0) * (0 - 0) + (-Ring.v 0 - 0) * (-Ring.v 0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.z, true, true) => Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 0 - 0) * (Ring.v 0 - 0) + (Ring.v 1 - 0) * (Ring.v 1 - 0) + (0 - 0) * (0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.z, true, false) => Ring.eqv_of_check K (Ring.env K [a, b]) ((Ring.v 0 - 0) * (Ring.v 0 - 0) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0) + (0 - 0) * (0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.z, false, true) => Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (Ring.v 1 - 0) * (Ring.v 1 - 0) + (0 - 0) * (0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl
  | (.z, false, false) => Ring.eqv_of_check K (Ring.env K [a, b]) ((-Ring.v 0 - 0) * (-Ring.v 0 - 0) + (-Ring.v 1 - 0) * (-Ring.v 1 - 0) + (0 - 0) * (0 - 0)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl

/-- `edge² − radius² = (a − b)²`. -/
theorem edge_sub_radius (a b : R) :
    K.eqv (K.add (edge2 K a b) (K.neg (rad2 K a b))) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) :=
  Ring.eqv_of_check K (Ring.env K [a, b])
    ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)
      + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)
      + -(Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1))
    ((Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1)) rfl

/-- **At the weld `a = b` the radius equals the edge** (the vector equilibrium). -/
theorem weld_radius_eq_edge {a b : R} (h : K.eqv a b) : K.eqv (rad2 K a b) (edge2 K a b) :=
  have hz : K.eqv (K.add a (K.neg b)) K.zero :=
    K.trans (K.add_congr h (K.refl _)) (K.add_neg b)
  have hsq : K.eqv (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) K.zero :=
    K.trans (K.mul_congr hz hz)
      (Ring.eqv_of_check K (Ring.env K []) (0 * 0) 0 rfl)
  K.trans
    (Ring.eqv_of_check K (Ring.env K [a, b])
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)
      ((Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)
        + (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)
        + -((Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1))) rfl)
    (K.trans (K.add_congr (K.refl _) (K.neg_congr hsq))
      (Ring.eqv_of_check K (Ring.env K [edge2 K a b]) (Ring.v 0 + -0) (Ring.v 0) rfl))

/-- Reflection in the plane `y = z`. -/
def mirror (p : R × R × R) : R × R × R := (p.1, p.2.2, p.2.1)

/-- How the labels move under the exchange of `a` and `b`. -/
def swapL : Lbl → Lbl
  | (.x, s, t) => (.x, t, s)
  | (.y, s, t) => (.z, t, s)
  | (.z, s, t) => (.y, t, s)

/-- **Exchanging the weights mirrors the configuration.** -/
theorem mirror_pt (a b : R) : ∀ l : Lbl, mirror (pt K a b l) = pt K b a (swapL l)
  | (.x, _, _) => rfl
  | (.y, _, _) => rfl
  | (.z, _, _) => rfl

/-- The mirror is an isometry. -/
theorem d2_mirror (p q : R × R × R) : K.eqv (d2 K (mirror p) (mirror q)) (d2 K p q) :=
  Ring.eqv_of_check K (Ring.env K [p.1, p.2.1, p.2.2, q.1, q.2.1, q.2.2])
    ((Ring.v 0 - Ring.v 3) * (Ring.v 0 - Ring.v 3) + (Ring.v 2 - Ring.v 5) * (Ring.v 2 - Ring.v 5)
      + (Ring.v 1 - Ring.v 4) * (Ring.v 1 - Ring.v 4))
    ((Ring.v 0 - Ring.v 3) * (Ring.v 0 - Ring.v 3) + (Ring.v 1 - Ring.v 4) * (Ring.v 1 - Ring.v 4)
      + (Ring.v 2 - Ring.v 5) * (Ring.v 2 - Ring.v 5)) rfl

/-- The norm form is symmetric. -/
theorem nf_comm (a b : R) : K.eqv (nf K a b) (nf K b a) :=
  Ring.eqv_of_check K (Ring.env K [a, b])
    (Ring.v 0 * Ring.v 0 + -(Ring.v 0 * Ring.v 1) + Ring.v 1 * Ring.v 1)
    (Ring.v 1 * Ring.v 1 + -(Ring.v 1 * Ring.v 0) + Ring.v 0 * Ring.v 0) rfl

/-- The exchange `(a, b) ↦ (b, a)` fixes exactly the pairs with `a = b`. -/
theorem swap_fixed_iff (a b : R) : (K.eqv a b ∧ K.eqv b a) ↔ K.eqv a b :=
  ⟨fun h => h.1, fun h => ⟨h, K.symm h⟩⟩

/-- `±0 = 0`. -/
theorem sg_zero {u : R} (h : K.eqv u K.zero) : ∀ s : Bool, K.eqv (sg K s u) K.zero
  | true => h
  | false => K.trans (K.neg_congr h) (Ring.eqv_of_check K (Ring.env K []) (-0) 0 rfl)

/-- Componentwise equality of points. -/
def PEqv (p q : R × R × R) : Prop := K.eqv p.1 q.1 ∧ K.eqv p.2.1 q.2.1 ∧ K.eqv p.2.2 q.2.2

theorem pEqv_def (p q : R × R × R) :
    PEqv K p q = (K.eqv p.1 q.1 ∧ K.eqv p.2.1 q.2.1 ∧ K.eqv p.2.2 q.2.2) := rfl

/-- **At `b = 0` the points coincide in pairs** (the octahedral end): the two signs of `b` agree. -/
theorem end_b {a b : R} (h : K.eqv b K.zero) :
    ∀ (c : Axis) (s : Bool), PEqv K (pt K a b (c, s, true)) (pt K a b (c, s, false))
  | .x, _ => ⟨K.refl _, K.refl _, K.trans (sg_zero K h true) (K.symm (sg_zero K h false))⟩
  | .y, _ => ⟨K.trans (sg_zero K h true) (K.symm (sg_zero K h false)), K.refl _, K.refl _⟩
  | .z, _ => ⟨K.refl _, K.trans (sg_zero K h true) (K.symm (sg_zero K h false)), K.refl _⟩

/-- At `a = 0` the points coincide in pairs: the two signs of `a` agree. -/
theorem end_a {a b : R} (h : K.eqv a K.zero) :
    ∀ (c : Axis) (t : Bool), PEqv K (pt K a b (c, true, t)) (pt K a b (c, false, t))
  | .x, _ => ⟨K.refl _, K.trans (sg_zero K h true) (K.symm (sg_zero K h false)), K.refl _⟩
  | .y, _ => ⟨K.refl _, K.refl _, K.trans (sg_zero K h true) (K.symm (sg_zero K h false))⟩
  | .z, _ => ⟨K.trans (sg_zero K h true) (K.symm (sg_zero K h false)), K.refl _, K.refl _⟩

end Generic

/-! ## Incidence: each point lies in exactly two triangles -/

def axB : Axis → Axis → Bool
  | .x, .x => true
  | .y, .y => true
  | .z, .z => true
  | .x, .y => false
  | .x, .z => false
  | .y, .x => false
  | .y, .z => false
  | .z, .x => false
  | .z, .y => false

def boolB (u v : Bool) : Bool := (u && v) || (!u && !v)

def lblB (l m : Lbl) : Bool := axB l.1 m.1 && boolB l.2.1 m.2.1 && boolB l.2.2 m.2.2

/-- The twelve labels. -/
def labels : List Lbl :=
  [Axis.x, Axis.y, Axis.z].flatMap fun c => [false, true].flatMap fun s => [false, true].map fun t => (c, s, t)

theorem labels_length : labels.length = 12 := rfl

def inTri (l : Lbl) (e : Bool × Bool × Bool) : Bool :=
  lblB l (tri e).1 || lblB l (tri e).2.1 || lblB l (tri e).2.2

/-- **Each of the twelve labelled points lies in exactly two of the eight triangles.** -/
theorem two_triangles : labels.all (fun l => Nat.beq (Poly.classes.filter (inTri l)).length 2) = true := rfl

/-! ## The real flex -/

/-- The jitterbug: weights `a, b ≥ 0` with `a² − ab + b² = 1`. -/
def Flex (a b : Real) : Prop := Real.NonNeg a ∧ Real.NonNeg b ∧ Real.Eqv (nf Real.cring a b) Real.one

theorem flex_def (a b : Real) :
    Flex a b = (Real.NonNeg a ∧ Real.NonNeg b ∧ Real.Eqv (nf Real.cring a b) Real.one) := rfl

/-- **Along the flex every triangle keeps its sides**, of length² `2`. -/
theorem flex_rigid {a b : Real} (h : Flex a b) (e : Bool × Bool × Bool) :
    Real.Eqv (d2 Real.cring (pt Real.cring a b (tri e).1) (pt Real.cring a b (tri e).2.1)) (Real.add Real.one Real.one) ∧
    Real.Eqv (d2 Real.cring (pt Real.cring a b (tri e).2.1) (pt Real.cring a b (tri e).2.2)) (Real.add Real.one Real.one) ∧
    Real.Eqv (d2 Real.cring (pt Real.cring a b (tri e).1) (pt Real.cring a b (tri e).2.2)) (Real.add Real.one Real.one) :=
  have he : Real.Eqv (edge2 Real.cring a b) (Real.add Real.one Real.one) := Real.add_congr h.2.2 h.2.2
  have ⟨r1, r2, r3⟩ := tri_rigid Real.cring a b e
  ⟨Real.eqv_trans r1 he, Real.eqv_trans r2 he, Real.eqv_trans r3 he⟩

/-- The exchange keeps the flex. -/
theorem flex_swap {a b : Real} (h : Flex a b) : Flex b a :=
  ⟨h.2.1, h.1, Real.eqv_trans (Real.eqv_symm (nf_comm Real.cring a b)) h.2.2⟩

/-- **On the reals, radius = edge exactly at the weld `a = b`.** -/
theorem real_radius_eq_edge_iff (a b : Real) :
    Real.Eqv (rad2 Real.cring a b) (edge2 Real.cring a b) ↔ Real.Eqv a b :=
  ⟨fun h =>
    have hsq : Real.Eqv (Real.mul (Real.add a (Real.neg b)) (Real.add a (Real.neg b))) Real.zero :=
      Real.eqv_trans (Real.eqv_symm (edge_sub_radius Real.cring a b))
        (Real.eqv_trans (Real.add_congr (Real.eqv_symm h) (Real.eqv_refl _))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [rad2 Real.cring a b]) (Ring.v 0 + -Ring.v 0) 0 rfl))
    have hz := Quat.eqv_zero_of_mul_self hsq
    Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) (Ring.v 0) ((Ring.v 0 - Ring.v 1) + Ring.v 1) rfl)
      (Real.eqv_trans (Real.add_congr hz (Real.eqv_refl b))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b]) (0 + Ring.v 0) (Ring.v 0) rfl)),
   weld_radius_eq_edge Real.cring⟩

/-! ## The moments, decided -/

/-- Equality of integers, computed. -/
def zB (u v : Weight) : Bool := Nat.beq (u false + v true) (u true + v false)

def pzB (p q : Weight × Weight × Weight) : Bool := zB p.1 q.1 && zB p.2.1 q.2.1 && zB p.2.2 q.2.2

/-- How many labels give the same point as `l`. -/
def multZ (a b : Weight) (l : Lbl) : Nat := (labels.filter fun m => pzB (pt zcring a b l) (pt zcring a b m)).length

/-- How many labels give a point at distance² `k` from that of `l`. -/
def nbrZ (a b : Weight) (k : Nat) (l : Lbl) : Nat :=
  (labels.filter fun m => zB (d2 zcring (pt zcring a b l) (pt zcring a b m)) (zofNat k)).length

/-- **The weld `(1, 1)` is the cuboctahedron**: twelve distinct points, each at length² `2`, each
with four neighbours at distance² `2` (radius = edge), twenty-four edges in all. -/
theorem cubo_moment :
    labels.all (fun l => Nat.beq (multZ (zofNat 1) (zofNat 1) l) 1) = true ∧
    labels.all (fun l => zB (d2 zcring (pt zcring (zofNat 1) (zofNat 1) l) (origin zcring)) (zofNat 2)) = true ∧
    labels.all (fun l => Nat.beq (nbrZ (zofNat 1) (zofNat 1) 2 l) 4) = true ∧
    Nat.beq ((labels.map (nbrZ (zofNat 1) (zofNat 1) 2)).foldl (· + ·) 0) 48 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The end `(1, 0)` is the octahedron**: the twelve points fall in pairs onto six, each at
length² `1`. -/
theorem octa_moment :
    labels.all (fun l => Nat.beq (multZ (zofNat 1) (zofNat 0) l) 2) = true ∧
    labels.all (fun l => zB (d2 zcring (pt zcring (zofNat 1) (zofNat 0) l) (origin zcring)) (zofNat 1)) = true :=
  ⟨rfl, rfl⟩

/-- Equality in `ℚ(√5)`, computed. -/
def qB (p q : SFrac) : Bool :=
  match SFrac.decEqv p q with
  | isTrue _ => true
  | isFalse _ => false

def q5B (z w : Q5) : Bool := qB z.re w.re && qB z.im w.im

def pq5B (p q : Q5 × Q5 × Q5) : Bool := q5B p.1 q.1 && q5B p.2.1 q.2.1 && q5B p.2.2 q.2.2

/-- `4` in `ℚ(√5)`. -/
def four : Q5 := Q5.ofRat (SFrac.ofInt (zofNat 4))

def adjQ (a b : Q5) (l m : Lbl) : Bool := q5B (d2 Q5.cring (pt Q5.cring a b l) (pt Q5.cring a b m)) four

def multQ (a b : Q5) (l : Lbl) : Nat := (labels.filter fun m => pq5B (pt Q5.cring a b l) (pt Q5.cring a b m)).length

def degQ (a b : Q5) (l : Lbl) : Nat := (labels.filter (adjQ a b l)).length

/-- Ordered triples of pairwise adjacent points. -/
def triQ (a b : Q5) : Nat :=
  (labels.flatMap fun l => labels.flatMap fun m => (labels.filter fun n =>
    adjQ a b l m && adjQ a b m n && adjQ a b l n)).length

set_option maxRecDepth 100000 in
/-- **The golden moment `(1, φ)` is the icosahedron**: `a² − ab + b² = 2` (so the sides of the
triangles have length² `4`), twelve distinct points, five neighbours at distance² `4` at each,
thirty edges, twenty triangles (`120` ordered triples). -/
theorem icosa_moment :
    q5B (nf Q5.cring Q5.one Q5.phi) (Q5.ofRat (SFrac.ofInt (zofNat 2))) = true ∧
    labels.all (fun l => Nat.beq (multQ Q5.one Q5.phi l) 1) = true ∧
    labels.all (fun l => Nat.beq (degQ Q5.one Q5.phi l) 5) = true ∧
    Nat.beq ((labels.map (degQ Q5.one Q5.phi)).foldl (· + ·) 0) 60 = true ∧
    Nat.beq (triQ Q5.one Q5.phi) 120 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- The golden pair `(φ, 1)` is again the icosahedron (its mirror image): twelve distinct points, five
neighbours each, twenty triangles. -/
theorem icosa_moment_swap : labels.all (fun l => Nat.beq (degQ Q5.phi Q5.one l) 5) = true ∧
    labels.all (fun l => Nat.beq (multQ Q5.phi Q5.one l) 1) = true ∧ Nat.beq (triQ Q5.phi Q5.one) 120 = true :=
  ⟨rfl, rfl, rfl⟩

/-- An integer of module 20 as a core `Int`. -/
def toI (w : Weight) : Int := Int.ofNat (w false) - Int.ofNat (w true)
def toP (p : Weight × Weight × Weight) : Poly.P3 := (toI p.1, toI p.2.1, toI p.2.2)

/-- **The same figures as module 56's**: the points at `(1, 1)` are exactly the cuboctahedron's vertices, and
at `(1, 0)` exactly the octahedron's. -/
theorem moments_poly :
    labels.all (fun l => Poly.mem3 (toP (pt zcring (zofNat 1) (zofNat 1) l)) Poly.cubo) = true ∧
    Poly.cubo.all (fun v => labels.any fun l => Poly.peq (toP (pt zcring (zofNat 1) (zofNat 1) l)) v) = true ∧
    labels.all (fun l => Poly.mem3 (toP (pt zcring (zofNat 1) (zofNat 0) l)) Poly.oct) = true ∧
    Poly.oct.all (fun v => labels.any fun l => Poly.peq (toP (pt zcring (zofNat 1) (zofNat 0) l)) v) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both moments lie on the real flex. -/
theorem moments_flex : Flex Real.one Real.one ∧ Flex Real.one Real.zero :=
  ⟨⟨Real.nonNeg_one, Real.nonNeg_one,
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + -(1 * 1) + 1 * 1) 1 rfl⟩,
   ⟨Real.nonNeg_one, Real.nonNeg_zero,
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + -(1 * 0) + 0 * 0) 1 rfl⟩⟩

/-- At the end `(1, 0)` each point, as opposed to each label, lies in four of the eight triangles. -/
theorem four_at_end : labels.all (fun l => Nat.beq (Poly.classes.filter fun e =>
    let s := fun m => pzB (pt zcring (zofNat 1) (zofNat 0) l) (pt zcring (zofNat 1) (zofNat 0) m)
    s (tri e).1 || s (tri e).2.1 || s (tri e).2.2).length 4) = true := rfl

/-! ## Only the ends collapse

On the reals, two distinct labels give the same point only when one of the weights is `0`: a
coordinate `0` against `±u`, or `u` against `−u`, forces `u = 0` (`Circle.eqv_zero_of_neg_eqv`:
`0` is the only real fixed by negation). With `end_a` and `end_b`, the points coincide in pairs
exactly at the ends, and on the flex the two weights are never both `0`. -/

theorem zero_sg : ∀ (s : Bool) {u : Real}, Real.Eqv Real.zero (sg Real.cring s u) → Real.Eqv u Real.zero
  | true, _, h => Real.eqv_symm h
  | false, u, h =>
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u]) (Ring.v 0) (-(-Ring.v 0)) rfl)
      (Real.eqv_trans (Real.neg_congr (Real.eqv_symm h))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-0) 0 rfl))

theorem sg_zero' (s : Bool) {u : Real} (h : Real.Eqv (sg Real.cring s u) Real.zero) : Real.Eqv u Real.zero :=
  zero_sg s (Real.eqv_symm h)

theorem sg_true_false {u : Real} (h : Real.Eqv (sg Real.cring true u) (sg Real.cring false u)) :
    Real.Eqv u Real.zero :=
  Circle.eqv_zero_of_neg_eqv (Real.eqv_symm h)

theorem sg_false_true {u : Real} (h : Real.Eqv (sg Real.cring false u) (sg Real.cring true u)) :
    Real.Eqv u Real.zero :=
  Circle.eqv_zero_of_neg_eqv h

/-- **Only the ends collapse**: on the reals, if two distinct labels give the same point, one of the
weights is `0`. -/
theorem coincide_end {a b : Real} : ∀ l m : Lbl, lblB l m = false →
    PEqv Real.cring (pt Real.cring a b l) (pt Real.cring a b m) →
      Real.Eqv a Real.zero ∨ Real.Eqv b Real.zero
  | (.x, true, true), (.x, true, true) => fun hne _ => Bool.noConfusion hne
  | (.x, true, true), (.x, true, false) => fun _ h => Or.inr (sg_true_false h.2.2)
  | (.x, true, true), (.x, false, true) => fun _ h => Or.inl (sg_true_false h.2.1)
  | (.x, true, true), (.x, false, false) => fun _ h => Or.inl (sg_true_false h.2.1)
  | (.x, true, true), (.y, true, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, true, true), (.y, true, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, true, true), (.y, false, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, true, true), (.y, false, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, true, true), (.z, true, true) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, true, true), (.z, true, false) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, true, true), (.z, false, true) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, true, true), (.z, false, false) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, true, false), (.x, true, true) => fun _ h => Or.inr (sg_false_true h.2.2)
  | (.x, true, false), (.x, true, false) => fun hne _ => Bool.noConfusion hne
  | (.x, true, false), (.x, false, true) => fun _ h => Or.inl (sg_true_false h.2.1)
  | (.x, true, false), (.x, false, false) => fun _ h => Or.inl (sg_true_false h.2.1)
  | (.x, true, false), (.y, true, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, true, false), (.y, true, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, true, false), (.y, false, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, true, false), (.y, false, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, true, false), (.z, true, true) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, true, false), (.z, true, false) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, true, false), (.z, false, true) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, true, false), (.z, false, false) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, false, true), (.x, true, true) => fun _ h => Or.inl (sg_false_true h.2.1)
  | (.x, false, true), (.x, true, false) => fun _ h => Or.inl (sg_false_true h.2.1)
  | (.x, false, true), (.x, false, true) => fun hne _ => Bool.noConfusion hne
  | (.x, false, true), (.x, false, false) => fun _ h => Or.inr (sg_true_false h.2.2)
  | (.x, false, true), (.y, true, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, false, true), (.y, true, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, false, true), (.y, false, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, false, true), (.y, false, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, false, true), (.z, true, true) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, false, true), (.z, true, false) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, false, true), (.z, false, true) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, false, true), (.z, false, false) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, false, false), (.x, true, true) => fun _ h => Or.inl (sg_false_true h.2.1)
  | (.x, false, false), (.x, true, false) => fun _ h => Or.inl (sg_false_true h.2.1)
  | (.x, false, false), (.x, false, true) => fun _ h => Or.inr (sg_false_true h.2.2)
  | (.x, false, false), (.x, false, false) => fun hne _ => Bool.noConfusion hne
  | (.x, false, false), (.y, true, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, false, false), (.y, true, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, false, false), (.y, false, true) => fun _ h => Or.inr (zero_sg true h.1)
  | (.x, false, false), (.y, false, false) => fun _ h => Or.inr (zero_sg false h.1)
  | (.x, false, false), (.z, true, true) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, false, false), (.z, true, false) => fun _ h => Or.inl (zero_sg true h.1)
  | (.x, false, false), (.z, false, true) => fun _ h => Or.inl (zero_sg false h.1)
  | (.x, false, false), (.z, false, false) => fun _ h => Or.inl (zero_sg false h.1)
  | (.y, true, true), (.x, true, true) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, true, true), (.x, true, false) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, true, true), (.x, false, true) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, true, true), (.x, false, false) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, true, true), (.y, true, true) => fun hne _ => Bool.noConfusion hne
  | (.y, true, true), (.y, true, false) => fun _ h => Or.inr (sg_true_false h.1)
  | (.y, true, true), (.y, false, true) => fun _ h => Or.inl (sg_true_false h.2.2)
  | (.y, true, true), (.y, false, false) => fun _ h => Or.inr (sg_true_false h.1)
  | (.y, true, true), (.z, true, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, true, true), (.z, true, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, true, true), (.z, false, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, true, true), (.z, false, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, true, false), (.x, true, true) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, true, false), (.x, true, false) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, true, false), (.x, false, true) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, true, false), (.x, false, false) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, true, false), (.y, true, true) => fun _ h => Or.inr (sg_false_true h.1)
  | (.y, true, false), (.y, true, false) => fun hne _ => Bool.noConfusion hne
  | (.y, true, false), (.y, false, true) => fun _ h => Or.inr (sg_false_true h.1)
  | (.y, true, false), (.y, false, false) => fun _ h => Or.inl (sg_true_false h.2.2)
  | (.y, true, false), (.z, true, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, true, false), (.z, true, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, true, false), (.z, false, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, true, false), (.z, false, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, false, true), (.x, true, true) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, false, true), (.x, true, false) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, false, true), (.x, false, true) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, false, true), (.x, false, false) => fun _ h => Or.inr (sg_zero' true h.1)
  | (.y, false, true), (.y, true, true) => fun _ h => Or.inl (sg_false_true h.2.2)
  | (.y, false, true), (.y, true, false) => fun _ h => Or.inr (sg_true_false h.1)
  | (.y, false, true), (.y, false, true) => fun hne _ => Bool.noConfusion hne
  | (.y, false, true), (.y, false, false) => fun _ h => Or.inr (sg_true_false h.1)
  | (.y, false, true), (.z, true, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, false, true), (.z, true, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, false, true), (.z, false, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, false, true), (.z, false, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, false, false), (.x, true, true) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, false, false), (.x, true, false) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, false, false), (.x, false, true) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, false, false), (.x, false, false) => fun _ h => Or.inr (sg_zero' false h.1)
  | (.y, false, false), (.y, true, true) => fun _ h => Or.inr (sg_false_true h.1)
  | (.y, false, false), (.y, true, false) => fun _ h => Or.inl (sg_false_true h.2.2)
  | (.y, false, false), (.y, false, true) => fun _ h => Or.inr (sg_false_true h.1)
  | (.y, false, false), (.y, false, false) => fun hne _ => Bool.noConfusion hne
  | (.y, false, false), (.z, true, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, false, false), (.z, true, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.y, false, false), (.z, false, true) => fun _ h => Or.inr (zero_sg true h.2.1)
  | (.y, false, false), (.z, false, false) => fun _ h => Or.inr (zero_sg false h.2.1)
  | (.z, true, true), (.x, true, true) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, true), (.x, true, false) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, true), (.x, false, true) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, true), (.x, false, false) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, true), (.y, true, true) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, true, true), (.y, true, false) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, true, true), (.y, false, true) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, true, true), (.y, false, false) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, true, true), (.z, true, true) => fun hne _ => Bool.noConfusion hne
  | (.z, true, true), (.z, true, false) => fun _ h => Or.inr (sg_true_false h.2.1)
  | (.z, true, true), (.z, false, true) => fun _ h => Or.inl (sg_true_false h.1)
  | (.z, true, true), (.z, false, false) => fun _ h => Or.inl (sg_true_false h.1)
  | (.z, true, false), (.x, true, true) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, false), (.x, true, false) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, false), (.x, false, true) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, false), (.x, false, false) => fun _ h => Or.inl (sg_zero' true h.1)
  | (.z, true, false), (.y, true, true) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, true, false), (.y, true, false) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, true, false), (.y, false, true) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, true, false), (.y, false, false) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, true, false), (.z, true, true) => fun _ h => Or.inr (sg_false_true h.2.1)
  | (.z, true, false), (.z, true, false) => fun hne _ => Bool.noConfusion hne
  | (.z, true, false), (.z, false, true) => fun _ h => Or.inl (sg_true_false h.1)
  | (.z, true, false), (.z, false, false) => fun _ h => Or.inl (sg_true_false h.1)
  | (.z, false, true), (.x, true, true) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, true), (.x, true, false) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, true), (.x, false, true) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, true), (.x, false, false) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, true), (.y, true, true) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, false, true), (.y, true, false) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, false, true), (.y, false, true) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, false, true), (.y, false, false) => fun _ h => Or.inr (sg_zero' true h.2.1)
  | (.z, false, true), (.z, true, true) => fun _ h => Or.inl (sg_false_true h.1)
  | (.z, false, true), (.z, true, false) => fun _ h => Or.inl (sg_false_true h.1)
  | (.z, false, true), (.z, false, true) => fun hne _ => Bool.noConfusion hne
  | (.z, false, true), (.z, false, false) => fun _ h => Or.inr (sg_true_false h.2.1)
  | (.z, false, false), (.x, true, true) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, false), (.x, true, false) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, false), (.x, false, true) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, false), (.x, false, false) => fun _ h => Or.inl (sg_zero' false h.1)
  | (.z, false, false), (.y, true, true) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, false, false), (.y, true, false) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, false, false), (.y, false, true) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, false, false), (.y, false, false) => fun _ h => Or.inr (sg_zero' false h.2.1)
  | (.z, false, false), (.z, true, true) => fun _ h => Or.inl (sg_false_true h.1)
  | (.z, false, false), (.z, true, false) => fun _ h => Or.inl (sg_false_true h.1)
  | (.z, false, false), (.z, false, true) => fun _ h => Or.inr (sg_false_true h.2.1)
  | (.z, false, false), (.z, false, false) => fun hne _ => Bool.noConfusion hne
/-- On the flex the two weights are never both `0`. -/
theorem flex_not_both {a b : Real} (h : Flex a b) (ha : Real.Eqv a Real.zero) (hb : Real.Eqv b Real.zero) : False :=
  Real.zero_ne_one (Real.eqv_trans
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 0 (0 * 0 + -(0 * 0) + 0 * 0) rfl)
      (Real.add_congr (Real.add_congr (Real.mul_congr (Real.eqv_symm ha) (Real.eqv_symm ha))
        (Real.neg_congr (Real.mul_congr (Real.eqv_symm ha) (Real.eqv_symm hb))))
        (Real.mul_congr (Real.eqv_symm hb) (Real.eqv_symm hb))))
    h.2.2)

end Jitter

end Geometry
