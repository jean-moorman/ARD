import Geometry.«47_HalvingTheTurnIsTheTowerOfRotations»

/-!
# 48 — The isometric presentation of the turn is its arc length

(Title approved by the author 2026-12-22. Stage 2 of "A self-relating line is the phase circle".)

The author's reading (2026-12-21/22): a full turn has two presentations, `1` (radial, supported by
the outward order: the turn counted by repeated halving, module 47) and `2π` (isometric, supported
by the refinement order: its arc length). This module defines `2π` as the limit of the
perimeters of the regular inscribed polygons; that no inscribed polygon is longer, so that it is the arc length, is
proved at the end of module 50 (`Circle.polyLen_le`). No axioms.

* **The modulus of a complex number** `|z| = √(x² + y²)` (`Circle.absC`): multiplicative,
  `1` on the circle, at least each of `±x`, `±y`, and the triangle inequality.
* **The chord bound** `|t_{m+2} − 1| ≤ 2/2ᵐ` (`Circle.chord_le`), from `q(w²) = q(w)(4 − q(w))` on
  the circle (`q = |w − 1|²`) by the division-free invariant `4ᵐ q ≤ 4 − q`
  (`Circle.chord_invariant`): the circumscribed perimeters never exceed the first,
  the square's `8`, multiplied out.
* **The arc length.** The perimeters of the inscribed `2ᴺ`-gons, `P_m = 2^{m+2} |t_{m+2} − 1|`
  (`Circle.per`; all sides are equal, `Circle.side_eq`), do not decrease (`Circle.per_mono`), by at most `4/2ᵐ` at each step
  (`Circle.per_succ_le`), and are bounded by `8` (`Circle.per_le_eight`). They form a regular
  sequence (`Circle.arc_reg`); its limit is **`2π`** (`Circle.twoPi`), with
  `P_m ≤ 2π` (`Circle.per_le_twoPi`) and `4 ≤ 2π ≤ 8` (`Circle.four_le_twoPi`,
  `Circle.twoPi_le_eight`).
* **Telescoping**: on the circle `|zᵏ − 1| ≤ k |z − 1|` (`Circle.absC_pow_sub_one_le`).
* **Integer angles** `k/2ⁿ ↦ tₙ^{k₊} t̄ₙ^{k₋}` (`Circle.cexpW`): equal integers give equal points,
  sums go to products, refinement, natural `k` gives module 47's `cexpD`; and the Lipschitz bound
  at one level (`Circle.absC_cexpW_sub_le`, `Circle.absC_cexpW_sub_le_chord`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Circle

/-! ## Order helpers -/

theorem le_of_mul_self_le {a b : Real} (hb : Real.NonNeg b)
    (h : Real.Le (Real.mul a a) (Real.mul b b)) : Real.Le a b :=
  Real.le_of_not_lt fun hlt => Real.not_lt_of_le h (Real.mul_self_lt_mul_self hb hlt)

theorem sqrt_le_of_le_mul_self {x b : Real} (hx : Real.NonNeg x) (hb : Real.NonNeg b)
    (h : Real.Le x (Real.mul b b)) : Real.Le (Real.sqrt x) b :=
  Real.le_congr' (Real.eqv_refl _) (Real.sqrt_mul_self_eqv hb) (Real.sqrt_le_sqrt hx h)

theorem le_of_mul_le_mul_pos {a b p : Real} (hp : Real.Pos p)
    (h : Real.Le (Real.mul a p) (Real.mul b p)) : Real.Le a b :=
  Real.le_of_not_lt fun hlt => Real.not_lt_of_le h
    (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, p])
      ((Ring.v 0 + -Ring.v 1) * Ring.v 2) (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 2)) rfl)
      (Real.pos_mul hlt hp))

theorem le_add_of_nonNeg {x y : Real} (hy : Real.NonNeg y) : Real.Le x (Real.add x y) :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y])
    (Ring.v 1) (Ring.v 0 + Ring.v 1 + -Ring.v 0) rfl) hy

/-! ## The modulus -/

/-- `x² + y²` for `z = x + y i`. -/
def nsqC (z : Cpx) : Real := Real.add (Real.mul z.re z.re) (Real.mul z.im z.im)

/-- The modulus `|z| = √(x² + y²)`. -/
def absC (z : Cpx) : Real := Real.sqrt (nsqC z)

theorem nsqC_def (z : Cpx) : nsqC z = Real.add (Real.mul z.re z.re) (Real.mul z.im z.im) := rfl
theorem absC_def (z : Cpx) : absC z = Real.sqrt (nsqC z) := rfl

theorem nonNeg_nsqC (z : Cpx) : Real.NonNeg (nsqC z) :=
  Real.nonNeg_add (Real.nonNeg_mul_self _) (Real.nonNeg_mul_self _)

theorem absC_nonneg (z : Cpx) : Real.NonNeg (absC z) := Real.sqrt_nonneg _

theorem absC_mul_self (z : Cpx) : Real.Eqv (Real.mul (absC z) (absC z)) (nsqC z) :=
  Real.sqrt_mul_self (nonNeg_nsqC z)

theorem nsqC_congr {z w : Cpx} (h : Cpx.Eqv z w) : Real.Eqv (nsqC z) (nsqC w) :=
  Real.add_congr (Real.mul_congr h.1 h.1) (Real.mul_congr h.2 h.2)

theorem absC_congr {z w : Cpx} (h : Cpx.Eqv z w) : Real.Eqv (absC z) (absC w) :=
  Real.sqrt_congr (nsqC_congr h)

theorem nsqC_mul (z w : Cpx) : Real.Eqv (nsqC (Cpx.mul z w)) (Real.mul (nsqC z) (nsqC w)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, w.re, w.im])
    ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) * (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) +
      (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) * (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2))
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl

theorem absC_mul (z w : Cpx) : Real.Eqv (absC (Cpx.mul z w)) (Real.mul (absC z) (absC w)) :=
  Real.eqv_trans (Real.sqrt_congr (nsqC_mul z w)) (Real.sqrt_mul (nonNeg_nsqC z) (nonNeg_nsqC w))

theorem nsqC_conj (z : Cpx) : Real.Eqv (nsqC (conj z)) (nsqC z) :=
  Real.add_congr (Real.eqv_refl _) (Ring.CRing.neg_mul_neg Real.cring _ _)

theorem absC_conj (z : Cpx) : Real.Eqv (absC (conj z)) (absC z) := Real.sqrt_congr (nsqC_conj z)

theorem absC_of_onCircle {z : Cpx} (hz : Quat.OnCircle z) : Real.Eqv (absC z) Real.one :=
  Real.eqv_trans (Real.sqrt_congr hz) Real.sqrt_one

/-- `x ≤ |z|`. -/
theorem re_le_absC (z : Cpx) : Real.Le z.re (absC z) :=
  le_of_mul_self_le (absC_nonneg z) (Real.le_congr' (Real.eqv_refl _)
    (Real.eqv_symm (absC_mul_self z)) (le_add_of_nonNeg (Real.nonNeg_mul_self _)))

/-- `−x ≤ |z|`. -/
theorem neg_re_le_absC (z : Cpx) : Real.Le (Real.neg z.re) (absC z) :=
  le_of_mul_self_le (absC_nonneg z) (Real.le_congr' (Real.eqv_symm (Ring.CRing.neg_mul_neg Real.cring _ _))
    (Real.eqv_symm (absC_mul_self z)) (le_add_of_nonNeg (Real.nonNeg_mul_self _)))

/-- `y ≤ |z|`. -/
theorem im_le_absC (z : Cpx) : Real.Le z.im (absC z) :=
  le_of_mul_self_le (absC_nonneg z) (Real.le_congr' (Real.eqv_refl _)
    (Real.eqv_trans (Real.add_comm _ _) (Real.eqv_symm (absC_mul_self z)))
    (le_add_of_nonNeg (Real.nonNeg_mul_self _)))

/-- `−y ≤ |z|`. -/
theorem neg_im_le_absC (z : Cpx) : Real.Le (Real.neg z.im) (absC z) :=
  le_of_mul_self_le (absC_nonneg z) (Real.le_congr' (Real.eqv_symm (Ring.CRing.neg_mul_neg Real.cring _ _))
    (Real.eqv_trans (Real.add_comm _ _) (Real.eqv_symm (absC_mul_self z)))
    (le_add_of_nonNeg (Real.nonNeg_mul_self _)))

/-- The triangle inequality `|z + w| ≤ |z| + |w|`. -/
theorem absC_add_le (z w : Cpx) :
    Real.Le (absC (Cpx.add z w)) (Real.add (absC z) (absC w)) := by
  let a := absC z
  let b := absC w
  let u := Cpx.mul z (conj w)
  -- `Re(z w̄) ≤ |z w̄| = |z| |w|`
  have hu : Real.Le u.re (Real.mul a b) :=
    Real.le_congr' (Real.eqv_refl _)
      (Real.eqv_trans (absC_mul z (conj w)) (Real.mul_congr (Real.eqv_refl _) (absC_conj w)))
      (re_le_absC u)
  have e1 : Real.Eqv (nsqC (Cpx.add z w)) (Real.add (Real.add (nsqC z) (nsqC w)) (Real.add u.re u.re)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, w.re, w.im])
      ((Ring.v 0 + Ring.v 2) * (Ring.v 0 + Ring.v 2) + (Ring.v 1 + Ring.v 3) * (Ring.v 1 + Ring.v 3))
      ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) +
        ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * -Ring.v 3)) + (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * -Ring.v 3))))
      rfl
  have e2 : Real.Eqv (Real.add (Real.add (nsqC z) (nsqC w)) (Real.add (Real.mul a b) (Real.mul a b)))
      (Real.mul (Real.add a b) (Real.add a b)) :=
    Real.eqv_trans (Real.add_congr (Real.add_congr (Real.eqv_symm (absC_mul_self z))
        (Real.eqv_symm (absC_mul_self w))) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b])
        (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1))
        ((Ring.v 0 + Ring.v 1) * (Ring.v 0 + Ring.v 1)) rfl)
  exact sqrt_le_of_le_mul_self (nonNeg_nsqC _) (Real.nonNeg_add (absC_nonneg z) (absC_nonneg w))
    (Real.le_congr' (Real.eqv_symm e1) e2
      (Real.add_le_add' (Real.le_refl' _) (Real.add_le_add' hu hu)))

/-- Complex numbers whose real parts and imaginary parts are within `e`. -/
def CClose (z w : Cpx) (e : SFrac) : Prop := Real.Close z.re w.re e ∧ Real.Close z.im w.im e

theorem cclose_def (z w : Cpx) (e : SFrac) :
    CClose z w e = (Real.Close z.re w.re e ∧ Real.Close z.im w.im e) := rfl

/-- `|z − w| ≤ e` gives closeness of the parts. -/
theorem cclose_of_absC_le {z w : Cpx} {e : SFrac}
    (h : Real.Le (absC (Cpx.add z (Cpx.neg w))) (Real.ofRat e)) : CClose z w e :=
  have nr : Real.Eqv (Real.neg (Real.add z.re (Real.neg w.re))) (Real.add w.re (Real.neg z.re)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, w.re])
      (-(Ring.v 0 + -Ring.v 1)) (Ring.v 1 + -Ring.v 0) rfl
  have ni : Real.Eqv (Real.neg (Real.add z.im (Real.neg w.im))) (Real.add w.im (Real.neg z.im)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.im, w.im])
      (-(Ring.v 0 + -Ring.v 1)) (Ring.v 1 + -Ring.v 0) rfl
  let u := Cpx.add z (Cpx.neg w)
  ⟨⟨Real.le_trans' (re_le_absC u) h,
    Real.le_trans' (Real.le_congr' nr (Real.eqv_refl _) (neg_re_le_absC u)) h⟩,
   ⟨Real.le_trans' (im_le_absC u) h,
    Real.le_trans' (Real.le_congr' ni (Real.eqv_refl _) (neg_im_le_absC u)) h⟩⟩

/-! ## The chord bound -/

/-- `z − 1`. -/
def sub1 (z : Cpx) : Cpx := Cpx.add z (Cpx.neg Cpx.one)

/-- `|z − 1|²`. -/
def qC (z : Cpx) : Real := nsqC (sub1 z)

/-- `4` as a real. -/
def fourR : Real := Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one)

/-- `4ᵐ`. -/
def pow4 : Nat → Real
  | 0 => Real.one
  | m + 1 => Real.mul fourR (pow4 m)

theorem qC_congr {z w : Cpx} (h : Cpx.Eqv z w) : Real.Eqv (qC z) (qC w) :=
  nsqC_congr (Cpx.add_congr h (Cpx.eqv_refl _))

/-- On the circle, `|z − 1|² = 2 − 2x`. -/
theorem qC_onCircle {z : Cpx} (hz : Quat.OnCircle z) :
    Real.Eqv (qC z) (Real.add (Real.add Real.one Real.one) (Real.neg (Real.add z.re z.re))) :=
  Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, nsqC z])
      ((Ring.v 0 + -1) * (Ring.v 0 + -1) + (Ring.v 1 + -0) * (Ring.v 1 + -0))
      ((1 + 1) + -(Ring.v 0 + Ring.v 0) + (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + -1)) rfl)
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
      (Real.eqv_trans (Real.add_congr hz (Real.eqv_refl _)) (Real.add_neg Real.one))) (Real.add_zero _))

/-- `z + 1`. -/
def add1 (z : Cpx) : Cpx := Cpx.add z Cpx.one

/-- `w² − 1 = (w − 1)(w + 1)`. -/
theorem sub1_mul_self (w : Cpx) : Cpx.Eqv (sub1 (Cpx.mul w w)) (Cpx.mul (sub1 w) (add1 w)) :=
  Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [w])
    (Ring.v 0 * Ring.v 0 + -1) ((Ring.v 0 + -1) * (Ring.v 0 + 1)) rfl

/-- On the circle, `|w + 1|² = 4 − |w − 1|²`. -/
theorem nsqC_add1 {w : Cpx} (hw : Quat.OnCircle w) :
    Real.Eqv (nsqC (add1 w)) (Real.add fourR (Real.neg (qC w))) :=
  let c := w.re
  let s := w.im
  have e : Real.Eqv (nsqC (add1 w)) (Real.add (Real.add fourR (Real.neg (qC w)))
      (Real.mul (Real.add Real.one Real.one) (Real.add (nsqC w) (Real.neg Real.one)))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s])
      ((Ring.v 0 + 1) * (Ring.v 0 + 1) + (Ring.v 1 + 0) * (Ring.v 1 + 0))
      ((1 + 1 + (1 + 1)) + -((Ring.v 0 + -1) * (Ring.v 0 + -1) + (Ring.v 1 + -0) * (Ring.v 1 + -0)) +
        (1 + 1) * ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + -1)) rfl
  Real.eqv_trans e (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
      (Real.eqv_trans (Real.add_congr hw (Real.eqv_refl _)) (Real.add_neg Real.one)))
      (Ring.CRing.mul_zero Real.cring _))) (Real.add_zero _))

/-- On the circle, `|w² − 1|² = q(4 − q)` with `q = |w − 1|²`. -/
theorem qC_mul_self {w : Cpx} (hw : Quat.OnCircle w) :
    Real.Eqv (qC (Cpx.mul w w)) (Real.mul (qC w) (Real.add fourR (Real.neg (qC w)))) :=
  Real.eqv_trans (nsqC_congr (sub1_mul_self w))
    (Real.eqv_trans (nsqC_mul (sub1 w) (add1 w)) (Real.mul_congr (Real.eqv_refl _) (nsqC_add1 hw)))

theorem nonNeg_fourR : Real.NonNeg fourR :=
  Real.nonNeg_add (Real.nonNeg_add Real.nonNeg_one Real.nonNeg_one)
    (Real.nonNeg_add Real.nonNeg_one Real.nonNeg_one)

theorem nonNeg_pow4 : (m : Nat) → Real.NonNeg (pow4 m)
  | 0 => Real.nonNeg_one
  | m + 1 => Real.nonNeg_mul nonNeg_fourR (nonNeg_pow4 m)

/-- The step of the invariant, over abstract reals: if `0 ≤ Q ≤ 2` and
`P · Q(4 − Q) ≤ 4 − Q(4 − Q)`, then `4P · Q ≤ 4 − Q`. -/
theorem chord_step {P Q : Real} (hQ0 : Real.NonNeg Q)
    (hQ2 : Real.Le Q (Real.add Real.one Real.one))
    (h : Real.Le (Real.mul P (Real.mul Q (Real.add fourR (Real.neg Q))))
      (Real.add fourR (Real.neg (Real.mul Q (Real.add fourR (Real.neg Q)))))) :
    Real.Le (Real.mul (Real.mul fourR P) Q) (Real.add fourR (Real.neg Q)) := by
  let R := Real.add fourR (Real.neg Q)
  let T := Real.add (Real.add Real.one Real.one) (Real.neg Q)
  have hT : Real.NonNeg T := hQ2
  -- `4 · P Q (4 − Q) ≤ 4 (2 − Q)² ≤ (4 − Q)²`
  have h1 : Real.Le (Real.mul (Real.mul (Real.mul fourR P) Q) R) (Real.mul fourR (Real.mul T T)) :=
    Real.le_congr'
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [P, Q])
        ((1 + 1 + (1 + 1)) * (Ring.v 0 * (Ring.v 1 * ((1 + 1 + (1 + 1)) + -Ring.v 1))))
        ((1 + 1 + (1 + 1)) * Ring.v 0 * Ring.v 1 * ((1 + 1 + (1 + 1)) + -Ring.v 1)) rfl)
      (Real.mul_congr (Real.eqv_refl _) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q])
        ((1 + 1 + (1 + 1)) + -(Ring.v 0 * ((1 + 1 + (1 + 1)) + -Ring.v 0)))
        ((1 + 1 + -Ring.v 0) * (1 + 1 + -Ring.v 0)) rfl))
      (Real.mul_le_mul_of_nonNeg_left h nonNeg_fourR)
  have h2 : Real.Le (Real.mul fourR (Real.mul T T)) (Real.mul R R) :=
    -- the difference is `Q (2 + 3(2 − Q))`
    Real.nonNeg_congr
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q])
        (Ring.v 0 * ((1 + 1) + (1 + 1 + 1) * (1 + 1 + -Ring.v 0)))
        (((1 + 1 + (1 + 1)) + -Ring.v 0) * ((1 + 1 + (1 + 1)) + -Ring.v 0) +
          -((1 + 1 + (1 + 1)) * ((1 + 1 + -Ring.v 0) * (1 + 1 + -Ring.v 0)))) rfl)
      (Real.nonNeg_mul hQ0 (Real.nonNeg_add (Real.nonNeg_add Real.nonNeg_one Real.nonNeg_one)
        (Real.nonNeg_mul (Real.nonNeg_add (Real.nonNeg_add Real.nonNeg_one Real.nonNeg_one)
          Real.nonNeg_one) hT)))
  -- `4 − Q ≥ 2 > 0`
  have hR : Real.Pos R :=
    Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q])
        ((1 + 1) + (1 + 1 + -Ring.v 0)) ((1 + 1 + (1 + 1)) + -Ring.v 0) rfl)
      (Real.pos_add_nonneg (Real.pos_add Real.pos_one Real.pos_one) hT)
  exact le_of_mul_le_mul_pos hR (Real.le_trans' h1 h2)

/-- `|w − 1|² ≤ 2` in the closed first quarter. -/
theorem qC_le_two {z : Cpx} (hz : Quarter z) : Real.Le (qC z) (Real.add Real.one Real.one) :=
  Real.le_congr' (Real.eqv_symm (qC_onCircle hz.2.2.2)) (Real.eqv_refl _)
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re])
      (Ring.v 0 + Ring.v 0) (1 + 1 + -((1 + 1) + -(Ring.v 0 + Ring.v 0))) rfl)
      (Real.nonNeg_add hz.1 hz.1))

/-- **Archimedes' invariant**: `4ᵐ q ≤ 4 − q` for `q = |rotUp m − 1|²` (the circumscribed
perimeters never exceed the circumscribed square's, `8`). -/
theorem chord_invariant : (m : Nat) →
    Real.Le (Real.mul (pow4 m) (qC (rotUp m))) (Real.add fourR (Real.neg (qC (rotUp m))))
  | 0 => Real.le_of_eqv (Ring.eqv_of_check Real.cring (Ring.env Real.cring [])
      (1 * ((0 + -1) * (0 + -1) + (1 + -0) * (1 + -0)))
      ((1 + 1 + (1 + 1)) + -((0 + -1) * (0 + -1) + (1 + -0) * (1 + -0))) rfl)
  | m + 1 =>
    let w := rotUp (m + 1)
    have hw := rotUp_quarter (m + 1)
    have hrel : Real.Eqv (qC (rotUp m)) (Real.mul (qC w) (Real.add fourR (Real.neg (qC w)))) :=
      Real.eqv_trans (qC_congr (Cpx.eqv_symm (halfAngle_mul_self (rotUp_quarter m))))
        (qC_mul_self hw.2.2.2)
    chord_step (nonNeg_nsqC _) (qC_le_two hw)
      (Real.le_congr' (Real.mul_congr (Real.eqv_refl _) hrel)
        (Real.add_congr (Real.eqv_refl _) (Real.neg_congr hrel)) (chord_invariant m))

/-- `4ᵐ (1/2ᵐ)² = 1`. -/
theorem pow4_mul_dyadic : (m : Nat) →
    Real.Eqv (Real.mul (pow4 m) (Real.mul (Real.ofRat (SFrac.dyadic m)) (Real.ofRat (SFrac.dyadic m))))
      Real.one
  | 0 => Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
      (Real.mul_congr ((Real.ofRat_eqv_iff (SFrac.dyadic 0) SFrac.one).2 rfl)
        ((Real.ofRat_eqv_iff (SFrac.dyadic 0) SFrac.one).2 rfl)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * (1 * 1)) 1 rfl)
  | m + 1 =>
    let d := Real.ofRat (SFrac.dyadic (m + 1))
    -- `d + d = 1/2ᵐ`
    have hd : Real.Eqv (Real.add d d) (Real.ofRat (SFrac.dyadic m)) :=
      Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _))
        ((Real.ofRat_eqv_iff _ _).2 (SFrac.dyadic_add_dyadic m))
    Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [pow4 m, d])
        ((1 + 1 + (1 + 1)) * Ring.v 0 * (Ring.v 1 * Ring.v 1))
        (Ring.v 0 * ((Ring.v 1 + Ring.v 1) * (Ring.v 1 + Ring.v 1))) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.mul_congr hd hd)) (pow4_mul_dyadic m))

/-- **The chord bound**: `|rotUp m − 1| ≤ 2/2ᵐ`, i.e. `|t_N − 1| ≤ 8/2ᴺ` for `N = m + 2`. -/
theorem chord_le (m : Nat) :
    Real.Le (absC (sub1 (rotUp m)))
      (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic m))) := by
  let q := qC (rotUp m)
  let d := Real.ofRat (SFrac.dyadic m)
  have hq0 : Real.NonNeg q := nonNeg_nsqC _
  have hPq : Real.Le (Real.mul (pow4 m) q) fourR :=
    Real.le_trans' (chord_invariant m)
      (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [fourR, q])
        (Ring.v 1) (Ring.v 0 + -(Ring.v 0 + -Ring.v 1)) rfl) hq0)
  -- `q = (4ᵐ q) d² ≤ 4 d² = (2d)²`
  have hd0 : Real.NonNeg (Real.mul d d) := Real.nonNeg_mul_self d
  have h : Real.Le q (Real.mul (Real.add d d) (Real.add d d)) :=
    Real.le_congr'
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [pow4 m, q, d])
          ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 2)) (Ring.v 1 * (Ring.v 0 * (Ring.v 2 * Ring.v 2))) rfl)
        (Real.eqv_trans (Real.mul_congr (Real.eqv_refl q) (pow4_mul_dyadic m)) (Real.mul_one q)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [d])
        ((1 + 1 + (1 + 1)) * (Ring.v 0 * Ring.v 0)) ((Ring.v 0 + Ring.v 0) * (Ring.v 0 + Ring.v 0)) rfl)
      (Real.le_congr' (Real.mul_comm _ _) (Real.mul_comm _ _)
        (Real.mul_le_mul_of_nonNeg_left hPq hd0))
  have hdd : Real.Eqv (Real.add d d) (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic m))) :=
    Real.eqv_symm (Real.ofRat_add _ _)
  exact Real.le_congr' (Real.eqv_refl _) hdd
    (sqrt_le_of_le_mul_self hq0 (Real.nonNeg_add (Real.nonNeg_ofRat (SFrac.dyadic_nonneg m))
      (Real.nonNeg_ofRat (SFrac.dyadic_nonneg m))) h)

/-! ## Telescoping -/

theorem absC_zero_like {z : Cpx} (h : Cpx.Eqv z Cpx.zero) : Real.Eqv (absC z) Real.zero :=
  Real.eqv_trans (absC_congr h) (Real.eqv_trans (Real.sqrt_congr
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 0 * 0) (0 * 0) rfl))
    (Real.sqrt_mul_self_eqv Real.nonNeg_zero))

/-- On the circle, `|zᵏ − 1| ≤ k |z − 1|`. -/
theorem absC_pow_sub_one_le {z : Cpx} (hz : Quat.OnCircle z) : (k : Nat) →
    Real.Le (absC (sub1 (pow z k))) (Real.mul (Real.natR k) (absC (sub1 z)))
  | 0 => Real.le_of_eqv (Real.eqv_trans (absC_zero_like (Cpx.add_neg Cpx.one))
      (Real.eqv_symm (Real.eqv_trans (Real.mul_congr Real.natR_zero (Real.eqv_refl _))
        (Ring.CRing.zero_mul Real.cring _))))
  | k + 1 =>
    let P := pow z k
    -- `P z − 1 = P (z − 1) + (P − 1)`
    have e : Cpx.Eqv (sub1 (Cpx.mul P z)) (Cpx.add (Cpx.mul P (sub1 z)) (sub1 P)) :=
      Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [P, z])
        (Ring.v 0 * Ring.v 1 + -1) (Ring.v 0 * (Ring.v 1 + -1) + (Ring.v 0 + -1)) rfl
    have hP : Real.Eqv (absC (Cpx.mul P (sub1 z))) (absC (sub1 z)) :=
      Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr
        (absC_of_onCircle (onCircle_pow hz k)) (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _))
    Real.le_congr' (Real.eqv_symm (absC_congr e))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [absC (sub1 z), Real.natR k])
          (Ring.v 0 + Ring.v 1 * Ring.v 0) ((Ring.v 1 + 1) * Ring.v 0) rfl)
        (Real.mul_congr (Real.eqv_symm (Real.natR_succ k)) (Real.eqv_refl _)))
      (Real.le_trans' (absC_add_le _ _)
        (Real.add_le_add' (Real.le_of_eqv hP) (absC_pow_sub_one_le hz k)))

/-! ## Integer angles -/

/-- The point at the integer angle `k/2ⁿ` of a turn: `tₙ^{k₊} t̄ₙ^{k₋}`. -/
def cexpW (k : Weight) (n : Nat) : Cpx := Cpx.mul (pow (rot n) (k false)) (pow (conj (rot n)) (k true))

theorem cexpW_def (k : Weight) (n : Nat) :
    cexpW k n = Cpx.mul (pow (rot n) (k false)) (pow (conj (rot n)) (k true)) := rfl

theorem cexpW_onCircle (k : Weight) (n : Nat) : Quat.OnCircle (cexpW k n) :=
  onCircle_mul (onCircle_pow (rot_onCircle n) _)
    (onCircle_pow (Real.eqv_trans (nsqC_conj _) (rot_onCircle n)) _)

/-- `t^(a + c) s^(b + c) = t^a s^b` when `t s = 1`. -/
theorem pow_mul_pow_absorb {t s : Cpx} (h : Cpx.Eqv (Cpx.mul t s) Cpx.one) (a b c : Nat) :
    Cpx.Eqv (Cpx.mul (pow t (a + c)) (pow s (b + c))) (Cpx.mul (pow t a) (pow s b)) :=
  Cpx.eqv_trans (Cpx.mul_congr (pow_add t a c) (pow_add s b c))
    (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring
        (Ring.env Cpx.cring [pow t a, pow t c, pow s b, pow s c])
        ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3)) ((Ring.v 0 * Ring.v 2) * (Ring.v 1 * Ring.v 3)) rfl)
      (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _)
        (Cpx.eqv_trans (Cpx.eqv_symm (mul_pow t s c))
          (Cpx.eqv_trans (pow_congr h c) (one_pow c)))) (Cpx.mul_one _)))

theorem rot_mul_conj (n : Nat) : Cpx.Eqv (Cpx.mul (rot n) (conj (rot n))) Cpx.one :=
  Cpx.eqv_trans (Cpx.mul_comm _ _) (conj_mul_self_eqv_one (rot_onCircle n))

/-- Equal integers give equal points. -/
theorem cexpW_congr {k k' : Weight} (h : Isometric k k') (n : Nat) :
    Cpx.Eqv (cexpW k n) (cexpW k' n) :=
  let t := rot n
  let s := conj (rot n)
  have hts := rot_mul_conj n
  have e₁ : k false + k' true = k' false + k true :=
    (h : k false + k' true = k true + k' false).trans (Nat.add_comm _ _)
  have e₂ : k true + k' true = k' true + k true := Nat.add_comm _ _
  Cpx.eqv_trans (Cpx.eqv_symm (pow_mul_pow_absorb hts (k false) (k true) (k' true)))
    (Cpx.eqv_trans (Eq.subst (motive := fun N => Cpx.Eqv (Cpx.mul (pow t (k false + k' true))
        (pow s (k true + k' true))) (Cpx.mul (pow t N) (pow s (k true + k' true)))) e₁ (Cpx.eqv_refl _))
      (Cpx.eqv_trans (Eq.subst (motive := fun M => Cpx.Eqv (Cpx.mul (pow t (k' false + k true))
          (pow s (k true + k' true))) (Cpx.mul (pow t (k' false + k true)) (pow s M))) e₂ (Cpx.eqv_refl _))
        (pow_mul_pow_absorb hts (k' false) (k' true) (k true))))

/-- Sums of angles go to products. -/
theorem cexpW_add (k l : Weight) (n : Nat) :
    Cpx.Eqv (cexpW (zadd k l) n) (Cpx.mul (cexpW k n) (cexpW l n)) :=
  let t := rot n
  let s := conj (rot n)
  Cpx.eqv_trans (Cpx.mul_congr (pow_add t (k false) (l false)) (pow_add s (k true) (l true)))
    (Ring.eqv_of_check Cpx.cring
      (Ring.env Cpx.cring [pow t (k false), pow t (l false), pow s (k true), pow s (l true)])
      ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3))
      ((Ring.v 0 * Ring.v 2) * (Ring.v 1 * Ring.v 3)) rfl)

theorem conj_mul (z w : Cpx) : Cpx.Eqv (conj (Cpx.mul z w)) (Cpx.mul (conj z) (conj w)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, w.re, w.im])
      (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) (Ring.v 0 * Ring.v 2 + -(-Ring.v 1 * -Ring.v 3)) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, w.re, w.im])
      (-(Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2)) (Ring.v 0 * -Ring.v 3 + -Ring.v 1 * Ring.v 2) rfl⟩

theorem conj_congr {z w : Cpx} (h : Cpx.Eqv z w) : Cpx.Eqv (conj z) (conj w) :=
  ⟨h.1, Real.neg_congr h.2⟩

/-- Refinement: `2k/2ⁿ⁺¹` and `k/2ⁿ` are the same point. -/
theorem cexpW_refine (k : Weight) (n : Nat) : Cpx.Eqv (cexpW (zadd k k) (n + 1)) (cexpW k n) :=
  Cpx.mul_congr (rot_succ_pow_add_self n (k false))
    (Cpx.eqv_trans (pow_add_self _ (k true)) (pow_congr (Cpx.eqv_trans
      (Cpx.eqv_symm (conj_mul _ _)) (conj_congr (rot_succ_mul_self n))) (k true)))

theorem cexpW_refineW (k : Weight) (n : Nat) :
    ∀ j, Cpx.Eqv (cexpW (Real.refineW k j) (n + j)) (cexpW k n)
  | 0 => Cpx.eqv_refl _
  | j + 1 => Cpx.eqv_trans (cexpW_refine (Real.refineW k j) (n + j)) (cexpW_refineW k n j)

/-- Natural angles are module 47's dyadic angles. -/
theorem cexpW_ofNat (k n : Nat) : Cpx.Eqv (cexpW (zofNat k) n) (cexpD k n) := Cpx.mul_one _

/-! ## The Lipschitz bound -/

/-- At level `m + 2`: if `k = K + j` then `|e(k) − e(K)| ≤ j · 2/2ᵐ`. -/
theorem absC_cexpW_sub_le {K k : Weight} {j : Nat} (h : Isometric k (zadd K (zofNat j))) (m : Nat) :
    Real.Le (absC (Cpx.add (cexpW k (m + 2)) (Cpx.neg (cexpW K (m + 2)))))
      (Real.mul (Real.natR j) (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic m)))) :=
  let E := cexpW K (m + 2)
  let P := pow (rot (m + 2)) j
  -- `e(k) − e(K) = e(K)(tʲ − 1)`
  have e1 : Cpx.Eqv (cexpW k (m + 2)) (Cpx.mul E P) :=
    Cpx.eqv_trans (cexpW_congr h _) (Cpx.eqv_trans (cexpW_add K (zofNat j) _)
      (Cpx.mul_congr (Cpx.eqv_refl _) (cexpW_ofNat j _)))
  have e2 : Cpx.Eqv (Cpx.add (Cpx.mul E P) (Cpx.neg E)) (Cpx.mul E (sub1 P)) :=
    Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [E, P])
      (Ring.v 0 * Ring.v 1 + -Ring.v 0) (Ring.v 0 * (Ring.v 1 + -1)) rfl
  have hE : Real.Eqv (absC (Cpx.mul E (sub1 P))) (absC (sub1 P)) :=
    Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr
      (absC_of_onCircle (cexpW_onCircle K _)) (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _))
  Real.le_congr' (Real.eqv_symm (Real.eqv_trans
      (absC_congr (Cpx.eqv_trans (Cpx.add_congr e1 (Cpx.eqv_refl _)) e2)) hE)) (Real.eqv_refl _)
    (Real.le_trans' (absC_pow_sub_one_le (rot_onCircle (m + 2)) j)
      (Real.mul_le_mul_of_nonNeg_left (chord_le m) (Real.natR_nonneg j)))

/-- At level `m + 2`: if `k = K + j` then `|e(k) − e(K)| ≤ j |t_{m+2} − 1|`. -/
theorem absC_cexpW_sub_le_chord {K k : Weight} {j : Nat} (h : Isometric k (zadd K (zofNat j))) (m : Nat) :
    Real.Le (absC (Cpx.add (cexpW k (m + 2)) (Cpx.neg (cexpW K (m + 2)))))
      (Real.mul (Real.natR j) (absC (sub1 (rot (m + 2))))) :=
  let E := cexpW K (m + 2)
  let P := pow (rot (m + 2)) j
  have e1 : Cpx.Eqv (cexpW k (m + 2)) (Cpx.mul E P) :=
    Cpx.eqv_trans (cexpW_congr h _) (Cpx.eqv_trans (cexpW_add K (zofNat j) _)
      (Cpx.mul_congr (Cpx.eqv_refl _) (cexpW_ofNat j _)))
  have e2 : Cpx.Eqv (Cpx.add (Cpx.mul E P) (Cpx.neg E)) (Cpx.mul E (sub1 P)) :=
    Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [E, P])
      (Ring.v 0 * Ring.v 1 + -Ring.v 0) (Ring.v 0 * (Ring.v 1 + -1)) rfl
  have hE : Real.Eqv (absC (Cpx.mul E (sub1 P))) (absC (sub1 P)) :=
    Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr
      (absC_of_onCircle (cexpW_onCircle K _)) (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _))
  Real.le_congr' (Real.eqv_symm (Real.eqv_trans
      (absC_congr (Cpx.eqv_trans (Cpx.add_congr e1 (Cpx.eqv_refl _)) e2)) hE)) (Real.eqv_refl _)
    (absC_pow_sub_one_le (rot_onCircle (m + 2)) j)

/-- `8 · 1/2ᵐ⁺² = 2/2ᵐ`. -/
theorem eight_dyadic (m : Nat) :
    SFrac.Eqv (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic (m + 2)))
      (SFrac.add (SFrac.dyadic m) (SFrac.dyadic m)) :=
  have h1 := SFrac.dyadic_add_dyadic m
  have h2 := SFrac.dyadic_add_dyadic (m + 1)
  have e8 : SFrac.Eqv (SFrac.ofNat 8) (SFrac.add (SFrac.add (SFrac.add SFrac.one SFrac.one)
      (SFrac.add SFrac.one SFrac.one)) (SFrac.add (SFrac.add SFrac.one SFrac.one)
      (SFrac.add SFrac.one SFrac.one))) := rfl
  let D := SFrac.dyadic (m + 2)
  SFrac.eqv_trans (SFrac.mul_congr e8 (SFrac.eqv_refl D))
    (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D])
        (((1 + 1) + (1 + 1) + ((1 + 1) + (1 + 1))) * Ring.v 0)
        (((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) + ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0))) rfl)
      (SFrac.add_congr (SFrac.eqv_trans (SFrac.add_congr h2 h2) h1)
        (SFrac.eqv_trans (SFrac.add_congr h2 h2) h1)))


/-! ## The arc length -/

/-- `2ⁿ` as a real. -/
def twoPowR : Nat → Real
  | 0 => Real.one
  | n + 1 => Real.add (twoPowR n) (twoPowR n)

theorem nonNeg_twoPowR : (n : Nat) → Real.NonNeg (twoPowR n)
  | 0 => Real.nonNeg_one
  | n + 1 => Real.nonNeg_add (nonNeg_twoPowR n) (nonNeg_twoPowR n)

theorem ofRat_dyadic_add (n : Nat) :
    Real.Eqv (Real.add (Real.ofRat (SFrac.dyadic (n + 1))) (Real.ofRat (SFrac.dyadic (n + 1))))
      (Real.ofRat (SFrac.dyadic n)) :=
  Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 (SFrac.dyadic_add_dyadic n))

/-- `2ⁿ · 1/2ⁿ = 1`. -/
theorem twoPowR_mul_dyadic : (n : Nat) →
    Real.Eqv (Real.mul (twoPowR n) (Real.ofRat (SFrac.dyadic n))) Real.one
  | 0 => Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
      ((Real.ofRat_eqv_iff (SFrac.dyadic 0) SFrac.one).2 rfl)) (Real.mul_one Real.one)
  | n + 1 => Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [twoPowR n, Real.ofRat (SFrac.dyadic (n + 1))])
        ((Ring.v 0 + Ring.v 0) * Ring.v 1) (Ring.v 0 * (Ring.v 1 + Ring.v 1)) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (ofRat_dyadic_add n)) (twoPowR_mul_dyadic n))

/-- The chord `|t_{m+2} − 1|`. -/
def chord (m : Nat) : Real := absC (sub1 (rotUp m))

/-- **The perimeter of the inscribed `2^{m+2}`-gon**: `2^{m+2} |t_{m+2} − 1|`. -/
def per (m : Nat) : Real := Real.mul (twoPowR (m + 2)) (chord m)

theorem per_def (m : Nat) : per m = Real.mul (twoPowR (m + 2)) (chord m) := rfl

theorem chord_nonneg (m : Nat) : Real.NonNeg (chord m) := absC_nonneg _

/-- The squared chord one level down: `q_m = q_{m+1}(4 − q_{m+1})`. -/
theorem qC_rel (m : Nat) :
    Real.Eqv (qC (rotUp m)) (Real.mul (qC (rotUp (m + 1))) (Real.add fourR (Real.neg (qC (rotUp (m + 1)))))) :=
  Real.eqv_trans (qC_congr (Cpx.eqv_symm (halfAngle_mul_self (rotUp_quarter m))))
    (qC_mul_self (rotUp_quarter (m + 1)).2.2.2)

/-- The algebra of one halving, over abstract reals: if `c² = q(4 − q)` and `c'² = q`, then
`c ≤ 2c'` and `2c' − c ≤ q`. -/
theorem arc_step {c c' q : Real} (h0 : Real.NonNeg c) (h0' : Real.NonNeg c')
    (hc : Real.Eqv (Real.mul c c) (Real.mul q (Real.add fourR (Real.neg q))))
    (hc' : Real.Eqv (Real.mul c' c') q) :
    Real.Le c (Real.add c' c') ∧ Real.Le (Real.add (Real.add c' c') (Real.neg c)) q := by
  have hq : Real.NonNeg q := Real.nonNeg_congr hc' (Real.nonNeg_mul_self c')
  -- `4c'² − c² = 4q − q(4 − q) = q²`
  have k1 : Real.Eqv (Real.add (Real.mul fourR (Real.mul c' c')) (Real.neg (Real.mul c c)))
      (Real.add (Real.mul fourR q) (Real.neg (Real.mul q (Real.add fourR (Real.neg q))))) :=
    Real.add_congr (Real.mul_congr (Real.eqv_refl _) hc') (Real.neg_congr hc)
  have k2 : Real.Eqv (Real.add (Real.mul fourR q) (Real.neg (Real.mul q (Real.add fourR (Real.neg q)))))
      (Real.mul q q) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [q])
      ((1 + 1 + (1 + 1)) * Ring.v 0 + -(Ring.v 0 * ((1 + 1 + (1 + 1)) + -Ring.v 0))) (Ring.v 0 * Ring.v 0) rfl
  have e1 : Real.Eqv (Real.add (Real.mul (Real.add c' c') (Real.add c' c')) (Real.neg (Real.mul c c)))
      (Real.add (Real.mul fourR (Real.mul c' c')) (Real.neg (Real.mul c c))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, c'])
      ((Ring.v 1 + Ring.v 1) * (Ring.v 1 + Ring.v 1) + -(Ring.v 0 * Ring.v 0))
      ((1 + 1 + (1 + 1)) * (Ring.v 1 * Ring.v 1) + -(Ring.v 0 * Ring.v 0)) rfl
  have h1 : Real.Le c (Real.add c' c') :=
    le_of_mul_self_le (Real.nonNeg_add h0' h0')
      (Real.nonNeg_congr (Real.eqv_symm (Real.eqv_trans e1 (Real.eqv_trans k1 k2))) (Real.nonNeg_mul hq hq))
  have hX : Real.NonNeg (Real.add (Real.add c' c') (Real.neg c)) := h1
  have e2 : Real.Eqv (Real.add c c)
      (Real.add (Real.add (Real.add c' c') c) (Real.neg (Real.add (Real.add c' c') (Real.neg c)))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, c'])
      (Ring.v 0 + Ring.v 0) (Ring.v 1 + Ring.v 1 + Ring.v 0 + -(Ring.v 1 + Ring.v 1 + -Ring.v 0)) rfl
  have hXle : Real.Le (Real.add (Real.add c' c') (Real.neg c)) (Real.add (Real.add c' c') c) :=
    Real.nonNeg_congr e2 (Real.nonNeg_add h0 h0)
  have e3 : Real.Eqv (Real.mul (Real.add (Real.add c' c') (Real.neg c)) (Real.add (Real.add c' c') c))
      (Real.add (Real.mul fourR (Real.mul c' c')) (Real.neg (Real.mul c c))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, c'])
      ((Ring.v 1 + Ring.v 1 + -Ring.v 0) * (Ring.v 1 + Ring.v 1 + Ring.v 0))
      ((1 + 1 + (1 + 1)) * (Ring.v 1 * Ring.v 1) + -(Ring.v 0 * Ring.v 0)) rfl
  exact ⟨h1, le_of_mul_self_le hq (Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans e3 (Real.eqv_trans k1 k2))
    (Real.mul_le_mul_of_nonNeg_left hXle hX))⟩

theorem arc_step_at (m : Nat) :
    Real.Le (chord m) (Real.add (chord (m + 1)) (chord (m + 1))) ∧
    Real.Le (Real.add (Real.add (chord (m + 1)) (chord (m + 1))) (Real.neg (chord m))) (qC (rotUp (m + 1))) :=
  arc_step (chord_nonneg m) (chord_nonneg (m + 1))
    (Real.eqv_trans (absC_mul_self _) (qC_rel m)) (absC_mul_self _)

/-- **The perimeters increase.** -/
theorem per_mono (m : Nat) : Real.Le (per m) (per (m + 1)) :=
  Real.le_congr' (Real.eqv_refl _)
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [twoPowR (m + 2), chord (m + 1)])
      (Ring.v 0 * (Ring.v 1 + Ring.v 1)) ((Ring.v 0 + Ring.v 0) * Ring.v 1) rfl)
    (Real.mul_le_mul_of_nonNeg_left (arc_step_at m).1 (nonNeg_twoPowR (m + 2)))

theorem per_mono_add (m : Nat) : (j : Nat) → Real.Le (per m) (per (m + j))
  | 0 => Real.le_refl' _
  | j + 1 => Real.le_trans' (per_mono_add m j) (per_mono (m + j))

theorem per_mono_le {a b : Nat} (h : a ≤ b) : Real.Le (per a) (per b) :=
  let ⟨j, hj⟩ := Nat.le.dest h
  hj ▸ per_mono_add a j

/-- The algebra of a step, over abstract reals. -/
theorem per_step_aux {T A d c c' q : Real} (hT : Real.Eqv T (Real.add (Real.add A A) (Real.add A A)))
    (hTn : Real.NonNeg T) (hAd : Real.Eqv (Real.mul A d) Real.one)
    (hX : Real.Le (Real.add (Real.add c' c') (Real.neg c)) q) (hq : Real.Le q (Real.mul d d)) :
    Real.Le (Real.mul (Real.add T T) c') (Real.add (Real.mul T c) (Real.mul fourR d)) := by
  have e1 : Real.Eqv (Real.mul (Real.add (Real.add A A) (Real.add A A)) (Real.mul d d))
      (Real.mul (Real.mul fourR (Real.mul A d)) d) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, d])
      ((Ring.v 0 + Ring.v 0 + (Ring.v 0 + Ring.v 0)) * (Ring.v 1 * Ring.v 1))
      ((1 + 1 + (1 + 1)) * (Ring.v 0 * Ring.v 1) * Ring.v 1) rfl
  have e2 : Real.Eqv (Real.mul (Real.mul fourR (Real.mul A d)) d) (Real.mul fourR d) :=
    Real.mul_congr (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) hAd) (Real.mul_one _)) (Real.eqv_refl _)
  have hTd : Real.Eqv (Real.mul T (Real.mul d d)) (Real.mul fourR d) :=
    Real.eqv_trans (Real.mul_congr hT (Real.eqv_refl _)) (Real.eqv_trans e1 e2)
  have hb : Real.Le (Real.mul T (Real.add (Real.add c' c') (Real.neg c))) (Real.mul fourR d) :=
    Real.le_congr' (Real.eqv_refl _) hTd (Real.mul_le_mul_of_nonNeg_left (Real.le_trans' hX hq) hTn)
  have e3 : Real.Eqv (Real.add (Real.mul T c) (Real.mul T (Real.add (Real.add c' c') (Real.neg c))))
      (Real.mul (Real.add T T) c') :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [T, c, c'])
      (Ring.v 0 * Ring.v 1 + Ring.v 0 * (Ring.v 2 + Ring.v 2 + -Ring.v 1)) ((Ring.v 0 + Ring.v 0) * Ring.v 2) rfl
  exact Real.le_congr' e3 (Real.eqv_refl _) (Real.add_le_add' (Real.le_refl' _) hb)

/-- **Each step adds at most `4/2ᵐ`.** -/
theorem per_succ_le (m : Nat) :
    Real.Le (per (m + 1)) (Real.add (per m) (Real.mul fourR (Real.ofRat (SFrac.dyadic m)))) :=
  have hc'd : Real.Le (chord (m + 1)) (Real.ofRat (SFrac.dyadic m)) :=
    Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans (Real.ofRat_add _ _) (ofRat_dyadic_add m)) (chord_le (m + 1))
  have hq : Real.Le (qC (rotUp (m + 1))) (Real.mul (Real.ofRat (SFrac.dyadic m)) (Real.ofRat (SFrac.dyadic m))) :=
    Real.le_congr' (absC_mul_self _) (Real.eqv_refl _) (Real.mul_self_le_mul_self (chord_nonneg (m + 1)) hc'd)
  per_step_aux (A := twoPowR m) (Real.eqv_refl _) (nonNeg_twoPowR (m + 2)) (twoPowR_mul_dyadic m)
    (arc_step_at m).2 hq

/-- `8` as a real. -/
def eightR : Real := Real.add fourR fourR

/-- **The perimeters are bounded by `8`.** -/
theorem per_le_eight (m : Nat) : Real.Le (per m) eightR :=
  have hc : Real.Le (chord m) (Real.add (Real.ofRat (SFrac.dyadic m)) (Real.ofRat (SFrac.dyadic m))) :=
    Real.le_congr' (Real.eqv_refl _) (Real.ofRat_add _ _) (chord_le m)
  have e1 : Real.Eqv (Real.mul (Real.add (Real.add (twoPowR m) (twoPowR m)) (Real.add (twoPowR m) (twoPowR m)))
        (Real.add (Real.ofRat (SFrac.dyadic m)) (Real.ofRat (SFrac.dyadic m))))
      (Real.mul eightR (Real.mul (twoPowR m) (Real.ofRat (SFrac.dyadic m)))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [twoPowR m, Real.ofRat (SFrac.dyadic m)])
      ((Ring.v 0 + Ring.v 0 + (Ring.v 0 + Ring.v 0)) * (Ring.v 1 + Ring.v 1))
      ((1 + 1 + (1 + 1) + (1 + 1 + (1 + 1))) * (Ring.v 0 * Ring.v 1)) rfl
  Real.le_trans' (Real.mul_le_mul_of_nonNeg_left hc (nonNeg_twoPowR (m + 2)))
    (Real.le_of_eqv (Real.eqv_trans e1 (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
      (twoPowR_mul_dyadic m)) (Real.mul_one _))))

/-- The square's perimeter is at least `4`. -/
theorem four_le_per_zero : Real.Le fourR (per 0) :=
  have e : Real.Eqv Real.one (Real.add (qC Cpx.i) (Real.neg Real.one)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 1
      ((0 + -1) * (0 + -1) + (1 + -0) * (1 + -0) + -1) rfl
  have h1 : Real.Le Real.one (chord 0) := Real.one_le_sqrt (Real.nonNeg_congr e Real.nonNeg_one)
  Real.le_congr' (Real.mul_one fourR) (Real.eqv_refl _)
    (Real.mul_le_mul_of_nonNeg_left h1 nonNeg_fourR)

/-- `4d + 8a = 8d` when `a + a = d` (over abstract reals). -/
theorem four_eight_aux {P d a : Real} (h : Real.Eqv (Real.add a a) d) :
    Real.Eqv (Real.add (Real.add P (Real.mul fourR d)) (Real.mul eightR a))
      (Real.add P (Real.mul eightR d)) :=
  have e1 : Real.Eqv (Real.add (Real.add P (Real.mul fourR d)) (Real.mul eightR a))
      (Real.add (Real.add P (Real.mul fourR d)) (Real.mul fourR (Real.add a a))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [P, d, a])
      (Ring.v 0 + (1 + 1 + (1 + 1)) * Ring.v 1 + (1 + 1 + (1 + 1) + (1 + 1 + (1 + 1))) * Ring.v 2)
      (Ring.v 0 + (1 + 1 + (1 + 1)) * Ring.v 1 + (1 + 1 + (1 + 1)) * (Ring.v 2 + Ring.v 2)) rfl
  have e2 : Real.Eqv (Real.add (Real.add P (Real.mul fourR d)) (Real.mul fourR (Real.add a a)))
      (Real.add (Real.add P (Real.mul fourR d)) (Real.mul fourR d)) :=
    Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl _) h)
  have e3 : Real.Eqv (Real.add (Real.add P (Real.mul fourR d)) (Real.mul fourR d))
      (Real.add P (Real.mul eightR d)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [P, d])
      (Ring.v 0 + (1 + 1 + (1 + 1)) * Ring.v 1 + (1 + 1 + (1 + 1)) * Ring.v 1)
      (Ring.v 0 + (1 + 1 + (1 + 1) + (1 + 1 + (1 + 1))) * Ring.v 1) rfl
  Real.eqv_trans e1 (Real.eqv_trans e2 e3)

/-- Telescoping: `P_{m+j} + 8/2^{m+j} ≤ P_m + 8/2ᵐ`. -/
theorem per_telescope (m : Nat) : (j : Nat) →
    Real.Le (Real.add (per (m + j)) (Real.mul eightR (Real.ofRat (SFrac.dyadic (m + j)))))
      (Real.add (per m) (Real.mul eightR (Real.ofRat (SFrac.dyadic m))))
  | 0 => Real.le_refl' _
  | j + 1 =>
    Real.le_trans' (Real.le_congr' (Real.eqv_refl _) (four_eight_aux (ofRat_dyadic_add (m + j)))
      (Real.add_le_add_right' _ (per_succ_le (m + j)))) (per_telescope m j)

/-- The perimeters from level 5 (the 32-gon) on: `A n = P_{n+3}`. -/
def arcSeq (n : Nat) : Real := per (n + 3)

/-- `8a = 4(a + a)`, `4b = 2(b + b)`, `2c = c + c` (over abstract reals). -/
theorem eight_halvings {a b c d : Real} (hab : Real.Eqv (Real.add a a) b) (hbc : Real.Eqv (Real.add b b) c)
    (hcd : Real.Eqv (Real.add c c) d) : Real.Eqv (Real.mul eightR a) d :=
  have e1 : Real.Eqv (Real.mul eightR a) (Real.mul fourR (Real.add a a)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [a])
      ((1 + 1 + (1 + 1) + (1 + 1 + (1 + 1))) * Ring.v 0) ((1 + 1 + (1 + 1)) * (Ring.v 0 + Ring.v 0)) rfl
  have e2 : Real.Eqv (Real.mul fourR b) (Real.add (Real.add b b) (Real.add b b)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [b])
      ((1 + 1 + (1 + 1)) * Ring.v 0) (Ring.v 0 + Ring.v 0 + (Ring.v 0 + Ring.v 0)) rfl
  Real.eqv_trans e1 (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) hab)
    (Real.eqv_trans e2 (Real.eqv_trans (Real.add_congr hbc hbc) hcd)))

/-- `8/2^{m+3} = 1/2ᵐ`. -/
theorem eight_dyadic_three' (m : Nat) :
    Real.Eqv (Real.mul eightR (Real.ofRat (SFrac.dyadic (m + 3)))) (Real.ofRat (SFrac.dyadic m)) :=
  eight_halvings (ofRat_dyadic_add (m + 2)) (ofRat_dyadic_add (m + 1)) (ofRat_dyadic_add m)

/-- Later terms exceed earlier ones by at most `1/2ᵐ`. -/
theorem arc_diff (m j : Nat) :
    Real.Le (Real.add (arcSeq (m + j)) (Real.neg (arcSeq m))) (Real.ofRat (SFrac.dyadic m)) ∧
    Real.Le (Real.add (arcSeq m) (Real.neg (arcSeq (m + j)))) Real.zero := by
  have e : m + j + 3 = m + 3 + j := Nat.add_right_comm m j 3
  have ht : Real.Le (per (m + 3 + j)) (Real.add (per (m + 3)) (Real.mul eightR (Real.ofRat (SFrac.dyadic (m + 3))))) :=
    Real.le_trans' (le_add_of_nonNeg (Real.nonNeg_mul (Real.nonNeg_add nonNeg_fourR nonNeg_fourR)
      (Real.nonNeg_ofRat (SFrac.dyadic_nonneg _)))) (per_telescope (m + 3) j)
  have hm : Real.Le (per (m + 3)) (per (m + 3 + j)) := per_mono_add (m + 3) j
  show Real.Le (Real.add (per (m + j + 3)) (Real.neg (per (m + 3)))) _ ∧
    Real.Le (Real.add (per (m + 3)) (Real.neg (per (m + j + 3)))) Real.zero
  rw [e]
  exact ⟨Real.nonNeg_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring
        (Ring.env Real.cring [per (m + 3), per (m + 3 + j), Real.mul eightR (Real.ofRat (SFrac.dyadic (m + 3)))])
        (Ring.v 0 + Ring.v 2 + -Ring.v 1) (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) rfl)
        (Real.add_congr (eight_dyadic_three' m) (Real.eqv_refl _))) ht,
    Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [per (m + 3), per (m + 3 + j)])
      (Ring.v 1 + -Ring.v 0) (0 + -(Ring.v 0 + -Ring.v 1)) rfl) hm⟩

theorem arc_close (m n : Nat) :
    Real.Close (arcSeq m) (arcSeq n) (SFrac.add (SFrac.dyadic m) (SFrac.dyadic n)) := by
  have hm : Real.Le (Real.ofRat (SFrac.dyadic m)) (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic n))) :=
    Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm (Real.ofRat_add _ _)) (le_add_of_nonNeg
      (Real.nonNeg_ofRat (SFrac.dyadic_nonneg n)))
  have hn : Real.Le (Real.ofRat (SFrac.dyadic n)) (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic n))) :=
    Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans (Real.add_comm _ _) (Real.eqv_symm (Real.ofRat_add _ _)))
      (le_add_of_nonNeg (Real.nonNeg_ofRat (SFrac.dyadic_nonneg m)))
  have h0 : Real.Le Real.zero (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic n))) :=
    Real.le_trans' ((Real.le_ofRat_iff SFrac.zero _).2 (SFrac.dyadic_nonneg m)) hm
  cases Nat.le_total m n with
  | inl h =>
    obtain ⟨j, hj⟩ := Nat.le.dest h
    subst hj
    exact ⟨Real.le_trans' (arc_diff m j).2 h0, Real.le_trans' (arc_diff m j).1 hm⟩
  | inr h =>
    obtain ⟨j, hj⟩ := Nat.le.dest h
    subst hj
    exact ⟨Real.le_trans' (arc_diff n j).1 hn, Real.le_trans' (arc_diff n j).2 h0⟩

theorem arc_reg : Real.IsRegSeq arcSeq := fun m n => Real.distLe_of_close (arc_close m n)

/-- **`2π`**, the limit of the perimeters of the regular inscribed polygons `2ᴺ |t_N − 1|`. It is the arc length of the
turn: no inscribed polygon is longer (`Circle.polyLen_le`, module 50). -/
def twoPi : Real := Real.lim arcSeq arc_reg

theorem twoPi_def : twoPi = Real.lim arcSeq arc_reg := rfl

theorem close_arcSeq_twoPi (n : Nat) : Real.Close (arcSeq n) twoPi (SFrac.dyadic n) :=
  Real.close_of_distLe (Real.tendsto_lim arcSeq arc_reg n)

/-- Reals below `Y + 1/2ⁿ` for every `n` are below `Y`. -/
theorem le_of_forall_le_add {X Y : Real} (h : ∀ n, Real.Le X (Real.add Y (Real.ofRat (SFrac.dyadic n)))) :
    Real.Le X Y :=
  Real.le_of_not_lt fun hlt =>
    let ⟨k, hk⟩ := Real.exists_dyadic_lt_of_pos hlt
    Real.not_lt_of_le (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
        (Ring.env Real.cring [X, Y, Real.ofRat (SFrac.dyadic k)])
        (Ring.v 1 + Ring.v 2 + -Ring.v 0) (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) rfl) (h k)) hk

/-- **Every inscribed perimeter is at most `2π`.** -/
theorem per_le_twoPi (m : Nat) : Real.Le (per m) twoPi :=
  le_of_forall_le_add fun n =>
    have h1 : Real.Le (per m) (arcSeq (n + m)) := per_mono_le (Nat.le_trans (Nat.le_add_left m n)
      (Nat.le_add_right _ 3))
    have h2 := (close_arcSeq_twoPi (n + m)).1
    have h3 : Real.Le (Real.ofRat (SFrac.dyadic (n + m))) (Real.ofRat (SFrac.dyadic n)) :=
      (Real.le_ofRat_iff _ _).2 (SFrac.dyadic_anti (Nat.le_add_right n m))
    Real.le_trans' h1 (Real.le_trans'
      (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
          (Ring.env Real.cring [arcSeq (n + m), twoPi, Real.ofRat (SFrac.dyadic (n + m))])
          (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) (Ring.v 1 + Ring.v 2 + -Ring.v 0) rfl) h2)
      (Real.add_le_add' (Real.le_refl' twoPi) h3))

/-- **`2π ≤ 8`.** -/
theorem twoPi_le_eight : Real.Le twoPi eightR :=
  le_of_forall_le_add fun n =>
    Real.le_trans' (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
        (Ring.env Real.cring [arcSeq n, twoPi, Real.ofRat (SFrac.dyadic n)])
        (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) (Ring.v 0 + Ring.v 2 + -Ring.v 1) rfl)
        (close_arcSeq_twoPi n).2)
      (Real.add_le_add' (per_le_eight (n + 3)) (Real.le_refl' _))

/-- **`4 ≤ 2π`.** -/
theorem four_le_twoPi : Real.Le fourR twoPi := Real.le_trans' four_le_per_zero (per_le_twoPi 0)

/-- `4√2 ≤ 2π`: the perimeter of the inscribed square. -/
theorem four_sqrt_two_le_twoPi : Real.Le (Real.mul fourR (Real.sqrt (Real.add Real.one Real.one))) twoPi :=
  have e : Real.Eqv (qC Cpx.i) (Real.add Real.one Real.one) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) ((0 + -1) * (0 + -1) + (1 + -0) * (1 + -0)) (1 + 1) rfl
  have t : Real.Eqv (twoPowR 2) fourR := Real.eqv_refl _
  Real.le_congr' (Real.mul_congr t (Real.sqrt_congr e)) (Real.eqv_refl _) (per_le_twoPi 0)

theorem nonNeg_twoPi : Real.NonNeg twoPi :=
  Real.nonNeg_of_le nonNeg_fourR four_le_twoPi

/-- **Every side of the regular polygon `1, t, t², …` has the length of the first.** -/
theorem side_eq (m k : Nat) :
    Real.Eqv (absC (Cpx.add (cexpD (k + 1) (m + 2)) (Cpx.neg (cexpD k (m + 2))))) (chord m) :=
  let P := pow (rot (m + 2)) k
  let t := rotUp m
  Real.eqv_trans (absC_congr (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [P, t])
      (Ring.v 0 * Ring.v 1 + -Ring.v 0) (Ring.v 0 * (Ring.v 1 + -1)) rfl))
    (Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr
      (absC_of_onCircle (onCircle_pow (rot_onCircle (m+2)) k)) (Real.eqv_refl _))
      (Ring.CRing.one_mul Real.cring _)))

end Circle

end Geometry
