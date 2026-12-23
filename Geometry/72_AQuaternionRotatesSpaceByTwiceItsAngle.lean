import Geometry.«71_TheLiftsOfAnExchangeGoHalfwayAround»

/-!
# 72 — A quaternion rotates space by twice its angle

(Title approved by the author 2026-12-23. The Hopf map and the halving tower, read as in 70 and 71.) No axioms.

* **A quaternion rotates space by twice its angle, about any axis** (`Axis.rot_axis`): for a unit vector `u`, the
  quaternion `cos θ + (sin θ) u` keeps `u` and takes each `v` across `u` to `cos 2θ · v + sin 2θ · (u × v)`. Every unit
  quaternion with imaginary part apart from `0` is one of these (`Axis.exists_axis`); `±1` turn nothing. Underneath is one identity for all
  quaternions (`Axis.rot_formula`).
* **About the axis `i` this is the doubling of the circle** (70): `v ↦ z v z̄` turns the plane across `i` by `z²`
  (`Axis.rot_circle`), and two points of the circle turn space alike iff their squares agree (`Axis.axis_square`).
* **The Hopf map asks where the axis goes** (45): over each mediator lie the unit quaternions turning `i` to it, a circle
  of them. Those that keep `i` are the circle itself (`Axis.keeps_axis_iff`).
* **What turns the axis around is a mediator** (`Axis.reverses_axis_iff`): a unit quaternion turns `i` to `−i` iff it is an
  imaginary unit across `i`; it then squares to `−1` (45), and its rotation is an exchange of space
  (`Axis.reverses_axis_mediator`).
* **Every rotation of space comes from a unit quaternion** (`Axis.rotation_is_spin`): the Hopf map finds where the axis
  goes, and the doubling finds the turn across it. So the unit quaternions cover all the rotations, two over each (68, 70), and
  the exchanges of space are exactly the turns about the mediators (`Axis.space_exchange_iff`).
* **The halving tower is a tower of doublings** (`Axis.tower_mediates`, `Axis.stage_compat`): each turn of module 47's
  tower mediates the one before; the line maps to the circle at every stage by `x ↦ e(x/2ⁿ)`, compatibly with the doublings; and the
  `n`-fold doubling is the `2ⁿ`-th power (`Axis.sq_iter`), whose fibres have `2ⁿ` points (`Axis.tower_fibre`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Circle

namespace Axis

/-! ## Turning about the axis `i` -/

/-- The vector with component `x` along `i` and the plane coordinate `y + w i` across it (`y j + w k`). -/
def across (x : Real) (p : Cpx) : Vec3 := ⟨x, p.re, p.im⟩

/-- **Turning about `i` by `z` turns the plane across it by `z²`**, and keeps the axis. -/
theorem rot_circle {z : Cpx} (hz : Quat.OnCircle z) (x : Real) (p : Cpx) :
    Vec3.Eqv (Vec3.rot (Quat.ofCpx z) (across x p)) (across x (Cpx.mul (Cover.sq z) p)) := by
  let ρ := Ring.env Real.cring [z.re, z.im, x, p.re, p.im]
  have e : NumberTheory.Quat.evalQ ρ (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (Quat.cpxE (Ring.v 0) (Ring.v 1))
      ⟨Ring.Expr.zero, Ring.v 2, Ring.v 3, Ring.v 4⟩) (Quat.conjE (Quat.cpxE (Ring.v 0) (Ring.v 1)))) =
      Vec3.conjAct (Quat.ofCpx z) (across x p) := by
    rw [Quat.evalQ_mulE, Quat.evalQ_mulE, Quat.evalQ_conjE]; rfl
  have c := NumberTheory.Quat.eqv_of_check ρ (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (Quat.cpxE (Ring.v 0) (Ring.v 1))
      ⟨Ring.Expr.zero, Ring.v 2, Ring.v 3, Ring.v 4⟩) (Quat.conjE (Quat.cpxE (Ring.v 0) (Ring.v 1))))
    ⟨Ring.Expr.zero, (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) * Ring.v 2,
     (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1)) * Ring.v 3 + -((Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0) * Ring.v 4),
     (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1)) * Ring.v 4 + (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0) * Ring.v 3⟩ rfl rfl rfl rfl
  rw [e] at c
  exact ⟨Real.eqv_trans c.2.1 (Real.eqv_trans (Real.mul_congr hz (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x)), c.2.2.1, c.2.2.2⟩

/-- **Two points of the circle turn space alike iff their squares agree**: about the axis `i`, the cover of the rotations is
the doubling. -/
theorem axis_square {z w : Cpx} (hz : Quat.OnCircle z) (hw : Quat.OnCircle w) :
    (∀ v, Vec3.Eqv (Vec3.rot (Quat.ofCpx z) v) (Vec3.rot (Quat.ofCpx w) v)) ↔ Cpx.Eqv (Cover.sq z) (Cover.sq w) := by
  constructor
  · intro h
    have e := Vec3.eqv_trans (Vec3.eqv_symm (rot_circle hz Real.zero Cpx.one))
      (Vec3.eqv_trans (h _) (rot_circle hw Real.zero Cpx.one))
    have e' : Cpx.Eqv (Cpx.mul (Cover.sq z) Cpx.one) (Cpx.mul (Cover.sq w) Cpx.one) := ⟨e.2.1, e.2.2⟩
    exact Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _)) (Cpx.eqv_trans e' (Cpx.mul_one _))
  · intro h v
    have m : Cpx.Eqv (Cpx.mul (Cover.sq z) ⟨v.y, v.z⟩) (Cpx.mul (Cover.sq w) ⟨v.y, v.z⟩) := Cpx.mul_congr h (Cpx.eqv_refl _)
    have m' : Vec3.Eqv (across v.x (Cpx.mul (Cover.sq z) ⟨v.y, v.z⟩)) (across v.x (Cpx.mul (Cover.sq w) ⟨v.y, v.z⟩)) :=
      ⟨Real.eqv_refl _, m.1, m.2⟩
    exact Vec3.eqv_trans (rot_circle hz v.x ⟨v.y, v.z⟩)
      (Vec3.eqv_trans m' (Vec3.eqv_symm (rot_circle hw v.x ⟨v.y, v.z⟩)))

/-! ## Turning about any axis -/

/-- `q v q̄` in the variables `q = (0, 1, 2, 3)`, `v = (4, 5, 6)`. -/
def actE : Quad Ring.Expr :=
  NumberTheory.Quat.mulE (NumberTheory.Quat.mulE ⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ ⟨Ring.Expr.zero, Ring.v 4, Ring.v 5, Ring.v 6⟩)
    (Quat.conjE ⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩)

/-- The formula, in the same variables. -/
def formulaE : Quad Ring.Expr :=
    ⟨Ring.Expr.zero,
     (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) * Ring.v 4
       + ((Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6) + (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) * Ring.v 1
       + (Ring.v 0 + Ring.v 0) * (Ring.v 2 * Ring.v 6 + -(Ring.v 3 * Ring.v 5)),
     (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) * Ring.v 5
       + ((Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6) + (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) * Ring.v 2
       + (Ring.v 0 + Ring.v 0) * (Ring.v 3 * Ring.v 4 + -(Ring.v 1 * Ring.v 6)),
     (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) * Ring.v 6
       + ((Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6) + (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) * Ring.v 3
       + (Ring.v 0 + Ring.v 0) * (Ring.v 1 * Ring.v 5 + -(Ring.v 2 * Ring.v 4))⟩

theorem actE_a : Ring.check actE.a formulaE.a = true := rfl
theorem actE_b : Ring.check actE.b formulaE.b = true := rfl
theorem actE_c : Ring.check actE.c formulaE.c = true := rfl
theorem actE_d : Ring.check actE.d formulaE.d = true := rfl

/-- **How a quaternion acts on space**, for every `q = a + w`:
`q v q̄ = (a² − |w|²) v + 2 (w · v) w + 2a (w × v)`. -/
theorem rot_formula (a : Real) (w v : Vec3) :
    Vec3.Eqv (Vec3.rot ⟨a, w.x, w.y, w.z⟩ v)
      (Vec3.add (Vec3.add (Vec3.smul (Real.add (Real.mul a a) (Real.neg (Vec3.dot w w))) v)
        (Vec3.smul (Real.add (Vec3.dot w v) (Vec3.dot w v)) w)) (Vec3.smul (Real.add a a) (Vec3.cross w v))) := by
  have e : NumberTheory.Quat.evalQ (Ring.env Real.cring [a, w.x, w.y, w.z, v.x, v.y, v.z]) actE = Vec3.conjAct ⟨a, w.x, w.y, w.z⟩ v := by
    unfold actE
    rw [Quat.evalQ_mulE, Quat.evalQ_mulE, Quat.evalQ_conjE]; rfl
  have c := NumberTheory.Quat.eqv_of_check (Ring.env Real.cring [a, w.x, w.y, w.z, v.x, v.y, v.z]) actE formulaE
    actE_a actE_b actE_c actE_d
  rw [e] at c
  exact c.2

/-- The quaternion at angle `θ` on the circle through `1` and `u`: `cos θ + (sin θ) u`, with `e(θ) = cos θ + i sin θ`. -/
def axisQ (u : Vec3) (θ : Real) : Quat :=
  ⟨(cexpR θ).re, Real.mul (cexpR θ).im u.x, Real.mul (cexpR θ).im u.y, Real.mul (cexpR θ).im u.z⟩

theorem axisQ_def (u : Vec3) (θ : Real) : axisQ u θ =
    ⟨(cexpR θ).re, Real.mul (cexpR θ).im u.x, Real.mul (cexpR θ).im u.y, Real.mul (cexpR θ).im u.z⟩ := rfl

theorem axisQ_normOne {u : Vec3} (hu : Real.Eqv (Vec3.dot u u) Real.one) (θ : Real) : Quat.NormOne (axisQ u θ) := by
  have h : Real.Eqv (Quat.nsq (axisQ u θ)) (Real.add (Real.mul (cexpR θ).re (cexpR θ).re)
      (Real.mul (Real.mul (cexpR θ).im (cexpR θ).im) (Vec3.dot u u))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [(cexpR θ).re, (cexpR θ).im, u.x, u.y, u.z])
      (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 2) * (Ring.v 1 * Ring.v 2) + (Ring.v 1 * Ring.v 3) * (Ring.v 1 * Ring.v 3)
        + (Ring.v 1 * Ring.v 4) * (Ring.v 1 * Ring.v 4))
      (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3 + Ring.v 4 * Ring.v 4)) rfl
  exact Real.eqv_trans h (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) hu) (Real.mul_one _))) (cexpR_onCircle θ))

/-- With `C = c² − s² |u|²`, `S = 2cs` and `D = w · v`: the formula for `w = s u`, in one coordinate. -/
theorem axis_coord {c s N D x y k : Real} (hN : Real.Eqv N Real.one) (hD : Real.Eqv D Real.zero) :
    Real.Eqv (Real.add (Real.add (Real.mul (Real.add (Real.mul c c) (Real.neg (Real.mul (Real.mul s s) N))) y)
        (Real.mul (Real.mul s (Real.add D D)) (Real.mul s x))) (Real.mul (Real.add c c) (Real.mul s k)))
      (Real.add (Real.mul (Real.add (Real.mul c c) (Real.neg (Real.mul s s))) y)
        (Real.mul (Real.add (Real.mul c s) (Real.mul s c)) k)) :=
  Real.eqv_trans (Real.add_congr (Real.add_congr (Real.mul_congr (Real.add_congr (Real.eqv_refl _)
      (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) hN))) (Real.eqv_refl _))
      (Real.mul_congr (Real.mul_congr (Real.eqv_refl _) (Real.add_congr hD hD)) (Real.eqv_refl _))) (Real.eqv_refl _))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, x, y, k])
      ((Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1 * 1)) * Ring.v 3 + (Ring.v 1 * (0 + 0)) * (Ring.v 1 * Ring.v 2)
        + (Ring.v 0 + Ring.v 0) * (Ring.v 1 * Ring.v 4))
      ((Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1)) * Ring.v 3 + (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0) * Ring.v 4) rfl)

/-- The same for `v = u`, where `D = 1` and the cross product vanishes. -/
theorem axis_self {c s N : Real} (hN : Real.Eqv N Real.one) (hcs : Real.Eqv (Real.add (Real.mul c c) (Real.mul s s)) Real.one)
    (x p q : Real) : Real.Eqv (Real.add (Real.add (Real.mul (Real.add (Real.mul c c) (Real.neg (Real.mul (Real.mul s s) N))) x)
      (Real.mul (Real.mul s (Real.add N N)) (Real.mul s x))) (Real.mul (Real.add c c) (Real.mul s
        (Real.add (Real.mul p q) (Real.neg (Real.mul q p)))))) x :=
  Real.eqv_trans (Real.add_congr (Real.add_congr (Real.mul_congr (Real.add_congr (Real.eqv_refl _)
      (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) hN))) (Real.eqv_refl _))
      (Real.mul_congr (Real.mul_congr (Real.eqv_refl _) (Real.add_congr hN hN)) (Real.eqv_refl _))) (Real.eqv_refl _))
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, x, p, q])
        ((Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1 * 1)) * Ring.v 2 + (Ring.v 1 * (1 + 1)) * (Ring.v 1 * Ring.v 2)
          + (Ring.v 0 + Ring.v 0) * (Ring.v 1 * (Ring.v 3 * Ring.v 4 + -(Ring.v 4 * Ring.v 3))))
        ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) * Ring.v 2) rfl)
      (Real.eqv_trans (Real.mul_congr hcs (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x)))

/-- The formula for `w = s u`, with `|u|²` and `u · v` collected. -/
theorem rot_scaled (c s : Real) (u v : Vec3) :
    Vec3.Eqv (Vec3.rot ⟨c, Real.mul s u.x, Real.mul s u.y, Real.mul s u.z⟩ v)
      (Vec3.add (Vec3.add (Vec3.smul (Real.add (Real.mul c c) (Real.neg (Real.mul (Real.mul s s) (Vec3.dot u u)))) v)
        (Vec3.smul (Real.mul s (Real.add (Vec3.dot u v) (Vec3.dot u v))) (Vec3.smul s u))) (Vec3.smul (Real.add c c) (Vec3.smul s (Vec3.cross u v)))) := by
  have h := rot_formula c (Vec3.smul s u) v
  have d : Real.Eqv (Vec3.dot (Vec3.smul s u) (Vec3.smul s u)) (Real.mul (Real.mul s s) (Vec3.dot u u)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, u.x, u.y, u.z])
      ((Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1) + (Ring.v 0 * Ring.v 2) * (Ring.v 0 * Ring.v 2) + (Ring.v 0 * Ring.v 3) * (Ring.v 0 * Ring.v 3))
      ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl
  have d' : Real.Eqv (Real.add (Vec3.dot (Vec3.smul s u) v) (Vec3.dot (Vec3.smul s u) v)) (Real.mul s (Real.add (Vec3.dot u v) (Vec3.dot u v))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, u.x, u.y, u.z, v.x, v.y, v.z])
      (((Ring.v 0 * Ring.v 1) * Ring.v 4 + (Ring.v 0 * Ring.v 2) * Ring.v 5 + (Ring.v 0 * Ring.v 3) * Ring.v 6)
        + ((Ring.v 0 * Ring.v 1) * Ring.v 4 + (Ring.v 0 * Ring.v 2) * Ring.v 5 + (Ring.v 0 * Ring.v 3) * Ring.v 6))
      (Ring.v 0 * ((Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6) + (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6))) rfl
  have k : ∀ p q r t : Real, Real.Eqv (Real.add (Real.mul (Real.mul s p) q) (Real.neg (Real.mul (Real.mul s r) t)))
      (Real.mul s (Real.add (Real.mul p q) (Real.neg (Real.mul r t)))) := fun p q r t =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, p, q, r, t]) ((Ring.v 0 * Ring.v 1) * Ring.v 2 + -((Ring.v 0 * Ring.v 3) * Ring.v 4))
      (Ring.v 0 * (Ring.v 1 * Ring.v 2 + -(Ring.v 3 * Ring.v 4))) rfl
  have g : ∀ {m m' : Real} (p : Vec3), Real.Eqv m m' → Vec3.Eqv (Vec3.smul m p) (Vec3.smul m' p) := fun p h =>
    ⟨Real.mul_congr h (Real.eqv_refl _), Real.mul_congr h (Real.eqv_refl _), Real.mul_congr h (Real.eqv_refl _)⟩
  exact Vec3.eqv_trans h (Vec3.add_congr (Vec3.add_congr (g v (Real.add_congr (Real.eqv_refl _) (Real.neg_congr d))) (g _ d'))
    (Vec3.smul_congr (Real.add c c) ⟨k _ _ _ _, k _ _ _ _, k _ _ _ _⟩))

/-- **A quaternion rotates space by twice its angle, about any axis.** For a unit vector `u`, the quaternion at angle `θ`
on the circle through `1` and `u` keeps `u`, and turns every `v` across `u` through `2θ`: to
`cos 2θ · v + sin 2θ · (u × v)`. -/
theorem rot_axis {u : Vec3} (hu : Real.Eqv (Vec3.dot u u) Real.one) (θ : Real) :
    Vec3.Eqv (Vec3.rot (axisQ u θ) u) u ∧
    ∀ v, Real.Eqv (Vec3.dot u v) Real.zero → Vec3.Eqv (Vec3.rot (axisQ u θ) v)
      (Vec3.add (Vec3.smul (cexpR (Real.add θ θ)).re v) (Vec3.smul (cexpR (Real.add θ θ)).im (Vec3.cross u v))) := by
  let c := (cexpR θ).re
  let s := (cexpR θ).im
  have hcs : Real.Eqv (Real.add (Real.mul c c) (Real.mul s s)) Real.one := cexpR_onCircle θ
  constructor
  · exact Vec3.eqv_trans (rot_scaled c s u u)
      ⟨axis_self hu hcs u.x u.y u.z, axis_self hu hcs u.y u.z u.x, axis_self hu hcs u.z u.x u.y⟩
  · intro v hv
    have h2 := cexpR_add θ θ
    have t : ∀ y k : Real, Real.Eqv (Real.add (Real.mul (Real.add (Real.mul c c) (Real.neg (Real.mul s s))) y)
        (Real.mul (Real.add (Real.mul c s) (Real.mul s c)) k))
        (Real.add (Real.mul (cexpR (Real.add θ θ)).re y) (Real.mul (cexpR (Real.add θ θ)).im k)) := fun y k =>
      Real.add_congr (Real.mul_congr (Real.eqv_symm h2.1) (Real.eqv_refl y)) (Real.mul_congr (Real.eqv_symm h2.2) (Real.eqv_refl k))
    exact Vec3.eqv_trans (rot_scaled c s u v)
      ⟨Real.eqv_trans (axis_coord hu hv) (t _ _), Real.eqv_trans (axis_coord hu hv) (t _ _), Real.eqv_trans (axis_coord hu hv) (t _ _)⟩

/-- **Every unit quaternion off the real line has an axis and an angle**: if its imaginary part is not `0`, `q` is
`cos θ + (sin θ) u` for a unit vector `u` and an angle `θ`. (For `q = ±1`, which turn nothing, any `u` will do.) -/
theorem exists_axis {q : Quat} (hq : Quat.NormOne q) (hi : Real.Pos (Quat.imSq q)) :
    ∃ (u : Vec3) (θ : Real), Real.Eqv (Vec3.dot u u) Real.one ∧ NumberTheory.Quat.Eqv q (axisQ u θ) := by
  let s := Real.sqrt (Quat.imSq q)
  have hs : Real.Eqv (Real.mul s s) (Quat.imSq q) := Real.sqrt_mul_self (Real.nonNeg_of_pos hi)
  obtain ⟨t0, ht0⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 hi))
  -- `t = s t0` inverts `s`
  let t := Real.mul s t0
  have hst : Real.Eqv (Real.mul s t) Real.one :=
    Real.eqv_trans (Real.eqv_symm (Real.mul_assoc s s t0)) (Real.eqv_trans (Real.mul_congr hs (Real.eqv_refl t0)) ht0)
  have hc : Quat.OnCircle ⟨q.a, s⟩ :=
    Real.eqv_trans (Real.add_congr (Real.eqv_refl _) hs) (Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d])
        (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3))
        (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) rfl) hq)
  obtain ⟨θ, hθ⟩ := cexpR_onto hc
  refine ⟨⟨Real.mul t q.b, Real.mul t q.c, Real.mul t q.d⟩, θ, ?_, ?_⟩
  · have h1 : Real.Eqv (Vec3.dot ⟨Real.mul t q.b, Real.mul t q.c, Real.mul t q.d⟩ ⟨Real.mul t q.b, Real.mul t q.c, Real.mul t q.d⟩)
        (Real.mul (Real.mul t t) (Quat.imSq q)) :=
      Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, q.b, q.c, q.d])
        ((Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1) + (Ring.v 0 * Ring.v 2) * (Ring.v 0 * Ring.v 2) + (Ring.v 0 * Ring.v 3) * (Ring.v 0 * Ring.v 3))
        ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl
    refine Real.eqv_trans h1 (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm hs)) ?_)
    exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, s]) ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1))
      ((Ring.v 1 * Ring.v 0) * (Ring.v 1 * Ring.v 0)) rfl) (Real.eqv_trans (Real.mul_congr hst hst) (Real.mul_one _))
  · have k : ∀ x : Real, Real.Eqv x (Real.mul (cexpR θ).im (Real.mul t x)) := fun x =>
      Real.eqv_symm (Real.eqv_trans (Real.mul_congr hθ.2 (Real.eqv_refl _)) (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc s t x))
        (Real.eqv_trans (Real.mul_congr hst (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x))))
    exact ⟨Real.eqv_symm hθ.1, k _, k _, k _⟩

/-! ## The Hopf map: where the axis goes -/

/-- `hopf q` is where the rotation by `q` sends the axis `i`. -/
theorem hopf_is_axis (q : Quat) :
    NumberTheory.Quat.Eqv (Vec3.toQuat (Vec3.rot q Vec3.e1)) (Quat.hopf q) := Vec3.toQuat_rot q Vec3.e1

theorem normOne_one : Quat.NormOne NumberTheory.Quat.one :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + 0 * 0 + 0 * 0 + 0 * 0) 1 rfl

theorem hopf_one : NumberTheory.Quat.Eqv (Quat.hopf NumberTheory.Quat.one) NumberTheory.Quat.i := by
  have h := Quat.hopf_ofCpx Cpx.one
  exact NumberTheory.Quat.eqv_trans h (Quat.smul_eqv_of_eqv_one onCircle_one _)

/-- **The unit quaternions that keep the axis are the circle through `1` and `i`.** -/
theorem keeps_axis_iff {q : Quat} (hq : Quat.NormOne q) :
    NumberTheory.Quat.Eqv (Quat.hopf q) NumberTheory.Quat.i ↔
      ∃ z : Cpx, Quat.OnCircle z ∧ NumberTheory.Quat.Eqv q (Quat.ofCpx z) :=
  (⟨fun h => NumberTheory.Quat.eqv_trans hopf_one (NumberTheory.Quat.eqv_symm h),
    fun h => NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm h) hopf_one⟩ :
    NumberTheory.Quat.Eqv (Quat.hopf q) NumberTheory.Quat.i ↔
      NumberTheory.Quat.Eqv (Quat.hopf NumberTheory.Quat.one) (Quat.hopf q)).trans
    ((Quat.hopf_fiber normOne_one hq).trans
      ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, NumberTheory.Quat.eqv_trans e (NumberTheory.Quat.one_mul _)⟩,
       fun ⟨z, hz, e⟩ => ⟨z, hz, NumberTheory.Quat.eqv_trans e (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.one_mul _))⟩⟩)

/-- The `i`-component of `hopf q`: `|q|² − 2(c² + d²)`, and also `2(a² + b²) − |q|²`. -/
theorem hopf_b (q : Quat) : Real.Eqv (Quat.hopf q).b
    (Real.add (Real.add (Real.add (Real.mul q.a q.a) (Real.mul q.b q.b)) (Real.add (Real.mul q.a q.a) (Real.mul q.b q.b)))
      (Real.neg (Quat.nsq q))) :=
  Real.eqv_trans (Vec3.rot_e1_x q) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d])
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)
      + -((Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) + (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)))
    (((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1))
      + -(Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl)

/-- **A unit quaternion turns the axis around iff it lies across it**: `q i q̄ = −i` iff `q = c j + d k`. -/
theorem reverses_axis_iff {q : Quat} (hq : Quat.NormOne q) :
    NumberTheory.Quat.Eqv (Quat.hopf q) (NumberTheory.Quat.neg NumberTheory.Quat.i) ↔
      Real.Eqv q.a Real.zero ∧ Real.Eqv q.b Real.zero := by
  constructor
  · intro h
    have hb : Real.Eqv (Quat.hopf q).b (Real.neg Real.one) := h.2.1
    let s := Real.add (Real.mul q.a q.a) (Real.mul q.b q.b)
    have hs : Real.Eqv (Real.add s s) Real.zero :=
      Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, Quat.nsq q]) (Ring.v 0 + Ring.v 0)
          (((Ring.v 0 + Ring.v 0) + -Ring.v 1) + Ring.v 1) rfl)
        (Real.eqv_trans (Real.add_congr (Real.eqv_trans (Real.eqv_symm (hopf_b q)) hb) hq)
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 + 1) 0 rfl))
    have h0 := Quat.eqv_zero_of_add_self hs
    exact ⟨Quat.eqv_zero_of_sq_add_sq h0, Quat.eqv_zero_of_sq_add_sq (Real.eqv_trans (Real.add_comm _ _) h0)⟩
  · intro ⟨ha, hb⟩
    have e : NumberTheory.Quat.Eqv q ⟨Real.zero, Real.zero, q.c, q.d⟩ := ⟨ha, hb, Real.eqv_refl _, Real.eqv_refl _⟩
    have hn : Real.Eqv (Real.add (Real.mul q.c q.c) (Real.mul q.d q.d)) Real.one :=
      Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr ha ha)
          (Real.mul_congr hb hb)) (Real.eqv_refl (Real.mul q.c q.c))) (Real.eqv_refl (Real.mul q.d q.d)))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.c, q.d]) (0 * 0 + 0 * 0 + Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)
          (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl))) hq
    have c := NumberTheory.Quat.eqv_of_check (Ring.env Real.cring [q.c, q.d])
      (Quat.hopfE ⟨Ring.Expr.zero, Ring.Expr.zero, Ring.v 0, Ring.v 1⟩)
      ⟨Ring.Expr.zero, -(Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1), Ring.Expr.zero, Ring.Expr.zero⟩ rfl rfl rfl rfl
    rw [Quat.evalQ_hopfE] at c
    have z : Real.Eqv Real.zero (Real.neg Real.zero) := Real.eqv_symm (Ring.CRing.neg_zero Real.cring)
    exact NumberTheory.Quat.eqv_trans (Quat.hopf_congr e) (NumberTheory.Quat.eqv_trans c ⟨z, Real.neg_congr hn, z, z⟩)

/-- **What turns the axis around is a mediator**: it squares to `−1`, and its rotation is an exchange of space. -/
theorem reverses_axis_mediator (q : {q : Quat // Quat.NormOne q})
    (h : NumberTheory.Quat.Eqv (Quat.hopf q.1) (NumberTheory.Quat.neg NumberTheory.Quat.i)) :
    Quat.UnitImag q.1 ∧ Lift.Exchange Lift.rotGrp (Lift.spinCover.f q) := by
  have ⟨ha, _⟩ := (reverses_axis_iff q.2).1 h
  have hs : Real.Eqv (Quat.nsq q.1) (Real.add (Real.mul q.1.a q.1.a) (Quat.imSq q.1)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.1.a, q.1.b, q.1.c, q.1.d])
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)
      (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl
  have hz : Real.Eqv (Real.mul q.1.a q.1.a) Real.zero :=
    Real.eqv_trans (Real.mul_congr ha (Real.eqv_refl _)) (Ring.CRing.zero_mul Real.cring _)
  have hi : Quat.UnitImag q.1 := ⟨ha, Real.eqv_trans (Real.eqv_symm (Real.eqv_trans hs
    (Real.eqv_trans (Real.add_congr hz (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _)))) q.2⟩
  exact ⟨hi, (Lift.spin_exchange_iff q).2.2 hi⟩

/-! ## Every rotation of space comes from a unit quaternion -/

/-- Two rotations that agree at the axes `e₁` and `e₂` agree everywhere. -/
theorem eqv_of_axes {f g : Vec3 → Vec3} (hf : Vec3.IsRotation f) (hg : Vec3.IsRotation g)
    (h1 : Vec3.Eqv (f Vec3.e1) (g Vec3.e1)) (h2 : Vec3.Eqv (f Vec3.e2) (g Vec3.e2)) (v : Vec3) : Vec3.Eqv (f v) (g v) :=
  have t : ∀ {k : Vec3 → Vec3}, Vec3.IsRotation k → Vec3.Eqv (k Vec3.e3) (Vec3.cross (k Vec3.e1) (k Vec3.e2)) := fun hk =>
    Vec3.eqv_trans (hk.congr (Vec3.eqv_symm Vec3.cross_e1_e2)) (Vec3.eqv_symm (hk.cross Vec3.e1 Vec3.e2))
  have h3 : Vec3.Eqv (f Vec3.e3) (g Vec3.e3) := Vec3.eqv_trans (t hf) (Vec3.eqv_trans (Vec3.cross_congr h1 h2) (Vec3.eqv_symm (t hg)))
  Vec3.eqv_trans (hf.congr (Vec3.coords v)) (Vec3.eqv_trans (Vec3.rotation_combo hf v.x v.y v.z Vec3.e1 Vec3.e2 Vec3.e3)
    (Vec3.eqv_trans (Vec3.add_congr (Vec3.add_congr (Vec3.smul_congr v.x h1) (Vec3.smul_congr v.y h2)) (Vec3.smul_congr v.z h3))
      (Vec3.eqv_trans (Vec3.eqv_symm (Vec3.rotation_combo hg v.x v.y v.z Vec3.e1 Vec3.e2 Vec3.e3))
        (hg.congr (Vec3.eqv_symm (Vec3.coords v))))))

theorem normOne_ofCpx {z : Cpx} (hz : Quat.OnCircle z) : Quat.NormOne (Quat.ofCpx z) :=
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
    (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + 0 * 0 + 0 * 0) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl) hz

/-- A rotation that keeps the axis `i` is a turn about it: the turn across it is some `u`, and a square root of `u`
gives the quaternion. -/
theorem rotation_about_axis {g : Vec3 → Vec3} (hg : Vec3.IsRotation g) (h1 : Vec3.Eqv (g Vec3.e1) Vec3.e1) :
    ∃ z : Cpx, Quat.OnCircle z ∧ ∀ v, Vec3.Eqv (g v) (Vec3.rot (Quat.ofCpx z) v) := by
  have d0 : Real.Eqv (Vec3.dot Vec3.e1 (g Vec3.e2)) Real.zero :=
    Real.eqv_trans (Vec3.dot_congr (Vec3.eqv_symm h1) (Vec3.eqv_refl _)) (Real.eqv_trans (hg.dot Vec3.e1 Vec3.e2) Vec3.dot_axes.2.2.2.1)
  have hx : Real.Eqv (g Vec3.e2).x Real.zero :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [(g Vec3.e2).x, (g Vec3.e2).y, (g Vec3.e2).z])
      (Ring.v 0) (1 * Ring.v 0 + 0 * Ring.v 1 + 0 * Ring.v 2) rfl) d0
  have d1 : Real.Eqv (Vec3.dot (g Vec3.e2) (g Vec3.e2)) Real.one := Real.eqv_trans (hg.dot Vec3.e2 Vec3.e2) Vec3.dot_axes.2.1
  have hu : Quat.OnCircle ⟨(g Vec3.e2).y, (g Vec3.e2).z⟩ :=
    Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.mul_congr hx hx) (Real.eqv_refl _)) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [(g Vec3.e2).y, (g Vec3.e2).z])
        (0 * 0 + Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl))) d1
  obtain ⟨z, hz, hzz⟩ := Cover.exists_over hu (Nat.zero_lt_succ 1 : 0 < 2)
  have hsq : Cpx.Eqv (Cover.sq z) ⟨(g Vec3.e2).y, (g Vec3.e2).z⟩ := Cpx.eqv_trans (Cover.sq_eqv_pow z) hzz
  refine ⟨z, hz, eqv_of_axes hg (Vec3.rot_isRotation (normOne_ofCpx hz)) ?_ ?_⟩
  · have r := rot_circle hz Real.one ⟨Real.zero, Real.zero⟩
    have m0 : Cpx.Eqv (Cpx.mul (Cover.sq z) ⟨Real.zero, Real.zero⟩) ⟨Real.zero, Real.zero⟩ := Ring.CRing.mul_zero Cpx.cring _
    exact Vec3.eqv_trans h1 (Vec3.eqv_symm (Vec3.eqv_trans r ⟨Real.eqv_refl _, m0.1, m0.2⟩))
  · have r := rot_circle hz Real.zero ⟨Real.one, Real.zero⟩
    have m1 : Cpx.Eqv (Cpx.mul (Cover.sq z) ⟨Real.one, Real.zero⟩) ⟨(g Vec3.e2).y, (g Vec3.e2).z⟩ := Cpx.eqv_trans (Cpx.mul_one _) hsq
    exact Vec3.eqv_symm (Vec3.eqv_trans r ⟨Real.eqv_symm hx, m1.1, m1.2⟩)

/-- **Every rotation of space is `v ↦ q v q̄` for a unit quaternion `q`.** -/
theorem rotation_is_spin {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) :
    ∃ q, Quat.NormOne q ∧ ∀ v, Vec3.Eqv (f v) (Vec3.rot q v) := by
  have hp : Quat.UnitImag (Vec3.toQuat (f Vec3.e1)) :=
    ⟨Real.eqv_refl _, Real.eqv_trans (hf.dot Vec3.e1 Vec3.e1) Vec3.dot_axes.1⟩
  obtain ⟨p, hpn, hpe⟩ := Quat.hopf_onto _ hp
  have e1 : Vec3.Eqv (Vec3.rot p Vec3.e1) (f Vec3.e1) :=
    (Vec3.toQuat_eqv_iff _ _).1 (NumberTheory.Quat.eqv_trans (hopf_is_axis p) hpe)
  have hpc := Vec3.normOne_conj hpn
  have hg : Vec3.IsRotation (fun v => Vec3.rot (Quat.conj p) (f v)) := Vec3.comp_isRotation (Vec3.rot_isRotation hpc) hf
  have hg1 : Vec3.Eqv (Vec3.rot (Quat.conj p) (f Vec3.e1)) Vec3.e1 :=
    Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_refl _) (Vec3.eqv_symm e1)) (Vec3.rot_conj_rot hpn Vec3.e1)
  obtain ⟨z, hz, h⟩ := rotation_about_axis hg hg1
  refine ⟨NumberTheory.Quat.mul p (Quat.ofCpx z), Vec3.normOne_mul hpn (normOne_ofCpx hz), fun v => ?_⟩
  -- `f v = p (p̄ f v)`
  have back : Vec3.Eqv (f v) (Vec3.rot p (Vec3.rot (Quat.conj p) (f v))) :=
    Vec3.eqv_symm ((Lift.spinCover.f ⟨p, hpn⟩).fg (f v))
  exact Vec3.eqv_trans back (Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_refl p) (h v))
    (Vec3.eqv_symm (Vec3.rot_mul p (Quat.ofCpx z) v)))

/-- The unit quaternions cover all the rotations. -/
theorem spin_onto (r : Lift.Rot) : ∃ q, Lift.rotGrp.eqv (Lift.spinCover.f q) r :=
  let ⟨q, hq, h⟩ := rotation_is_spin r.hf
  ⟨⟨q, hq⟩, fun v => Vec3.eqv_symm (h v)⟩

/-- **The exchanges of space are exactly the turns about the mediators**: `v ↦ u v ū` for a unit imaginary `u`. -/
theorem space_exchange_iff (r : Lift.Rot) :
    Lift.Exchange Lift.rotGrp r ↔ ∃ u, Quat.UnitImag u ∧ ∀ v, Vec3.Eqv (r.f v) (Vec3.rot u v) := by
  have tr : ∀ {a b : Lift.Rot}, Lift.rotGrp.eqv a b → Lift.Exchange Lift.rotGrp a → Lift.Exchange Lift.rotGrp b := fun h ⟨h1, h2⟩ =>
    ⟨Lift.rotGrp.trans (Lift.rotGrp.add_congr (Lift.rotGrp.symm h) (Lift.rotGrp.symm h)) h1, fun h' => h2 (Lift.rotGrp.trans h h')⟩
  constructor
  · intro hr
    obtain ⟨q, hq⟩ := spin_onto r
    exact ⟨q.1, (Lift.spin_exchange_iff q).2.1 (tr (Lift.rotGrp.symm hq) hr), fun v => Vec3.eqv_symm (hq v)⟩
  · intro ⟨u, hu, h⟩
    have hn : Quat.NormOne u := Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u.a, u.b, u.c, u.d])
        (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)
        (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl)
      (Real.eqv_trans (Real.add_congr (Real.eqv_trans (Real.mul_congr hu.1 (Real.eqv_refl _)) (Ring.CRing.zero_mul Real.cring _)) hu.2)
        (Ring.CRing.zero_add Real.cring _))
    exact tr (a := Lift.spinCover.f ⟨u, hn⟩) (fun v => Vec3.eqv_symm (h v)) ((Lift.spin_exchange_iff ⟨u, hn⟩).2.2 hu)

/-! ## The halving tower as a tower of doublings -/

/-- **Each stage of the tower mediates the one before.** -/
theorem tower_mediates (n : Nat) : OpMediator Cpx.Eqv (Cpx.mul (rot n)) (Cpx.mul (rot (n + 1))) :=
  (Cover.mediators_are_fibre _ _).2 (rot_succ_mul_self n)

/-- `x/2ⁿ`. -/
def halve (x : Real) (n : Nat) : Real := Real.mul (Real.ofRat (SFrac.dyadic n)) x

theorem halve_add (x : Real) (n : Nat) : Real.Eqv (Real.add (halve x (n + 1)) (halve x (n + 1))) (halve x n) :=
  have h : Real.Eqv (Real.add (Real.ofRat (SFrac.dyadic (n + 1))) (Real.ofRat (SFrac.dyadic (n + 1)))) (Real.ofRat (SFrac.dyadic n)) :=
    Real.eqv_symm (Real.ofRat_dyadic_eqv n)
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat (SFrac.dyadic (n + 1)), x])
    (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) ((Ring.v 0 + Ring.v 0) * Ring.v 1) rfl) (Real.mul_congr h (Real.eqv_refl x))

/-- **The line maps to every stage, compatibly with the doublings**: `e(x/2ⁿ⁺¹)² = e(x/2ⁿ)`. -/
theorem stage_compat (x : Real) (n : Nat) : Cpx.Eqv (Cover.sq (cexpR (halve x (n + 1)))) (cexpR (halve x n)) :=
  Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _)) (cexpR_congr (halve_add x n))

/-- Doubling `n` times. -/
def sqN : Nat → Cpx → Cpx
  | 0, z => z
  | n + 1, z => sqN n (Cover.sq z)

/-- **Doubling `n` times is the `2ⁿ`-th power.** -/
theorem sq_iter : ∀ (n : Nat) (z : Cpx), Cpx.Eqv (sqN n z) (pow z (2 ^ n))
  | 0, z => Cpx.eqv_symm (Ring.CRing.one_mul Cpx.cring z)
  | n + 1, z => Cpx.eqv_trans (sq_iter n (Cover.sq z)) (Cpx.eqv_trans (Cpx.eqv_symm (pow_add_self z (2 ^ n)))
      (by rw [show 2 ^ n + 2 ^ n = 2 ^ (n + 1) from (Nat.mul_two (2 ^ n)).symm]; exact Cpx.eqv_refl _))

/-- **The fibres of the `n`-fold doubling have `2ⁿ` points.** -/
theorem tower_fibre {b : Cpx} (hb : Quat.OnCircle b) (n : Nat) :
    ∃ w, Quat.OnCircle w ∧ Cpx.Eqv (sqN n w) b ∧
      (∀ v, Quat.OnCircle v → (Cpx.Eqv (sqN n v) b ↔
        ∃ k, k < 2 ^ n ∧ Cpx.Eqv v (Cpx.mul w (Cover.root k (2 ^ n) (two_pow_pos n))))) ∧
      ∀ j k, j < 2 ^ n → k < 2 ^ n → Cpx.Eqv (Cpx.mul w (Cover.root j (2 ^ n) (two_pow_pos n)))
        (Cpx.mul w (Cover.root k (2 ^ n) (two_pow_pos n))) → j = k :=
  let ⟨w, hw, h1, h2, h3⟩ := Cover.fibre hb (two_pow_pos n)
  have t : ∀ v, Cpx.Eqv (sqN n v) b ↔ Cpx.Eqv (pow v (2 ^ n)) b := fun v =>
    ⟨fun h => Cpx.eqv_trans (Cpx.eqv_symm (sq_iter n v)) h, fun h => Cpx.eqv_trans (sq_iter n v) h⟩
  ⟨w, hw, (t w).2 h1, fun v hv => (t v).trans (h2 v hv), h3⟩

end Axis

end Geometry
