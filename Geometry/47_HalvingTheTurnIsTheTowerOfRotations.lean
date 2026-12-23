import Geometry.«46_SelfRelationHasThreeSpatialAxesAndOneParametricAxis»

/-!
# 47 — Halving the turn is the tower of rotations

(Title approved by the author 2026-12-21. First stage of the outline module
"A self-relating line is the phase circle": the dyadic points of the line.)

The full turn is normalized to `1`, so that the dyadic tower of module 32 (levels `k/2ⁿ`) is
carried to the unit circle of the complex register. No axioms.

* **Halving an angle** (`Circle.halfAngle`): for `z = c + s i` on the unit circle with
  `c, s ≥ 0`, the point `√((1 + c)/2) + √((1 − c)/2) i` is again such a point and squares to `z`
  (`Circle.halfAngle_quarter`, `Circle.halfAngle_mul_self`). Only square roots of nonnegative reals
  (module 36) are used; no inverse.
* **The tower of rotations** (`Circle.rot`): `t₀ = 1` (the full turn), `t₁ = −1` (half),
  `t₂ = i` (quarter), `tₙ₊₁ = halfAngle tₙ` for `n ≥ 2`; every level squares to the one below
  (`Circle.rot_succ_mul_self`) and lies on the circle (`Circle.rot_onCircle`).
* **The dyadic angles** `k/2ⁿ ↦ tₙᵏ` (`Circle.cexpD`): refinement `(2k)/2ⁿ⁺¹ = k/2ⁿ`
  (`Circle.cexpD_refine`), sums to products (`Circle.cexpD_add`), period one turn
  (`Circle.cexpD_period`).
* **The kernel is the integers.** `tₙᵏ = 1` exactly when `2ⁿ` divides `k`
  (`Circle.rot_pow_eqv_one_iff`): an odd power of `tₙ₊₁` equal to `1` would give, squaring `n`
  times, `(−1)^odd = 1`. Hence two dyadic angles at a level give the same point exactly when they
  differ by whole turns (`Circle.cexpD_eqv_iff`): the dyadic line modulo its integers is carried
  faithfully into the circle (natural representatives, level by level; not onto it).
-/

namespace Geometry

open NumberTheory

namespace Circle

/-! ## Powers and conjugates of complex numbers -/

/-- `½` as a real. -/
def halfR : Real := Real.ofRat SFrac.half

theorem nonNeg_halfR : Real.NonNeg halfR := Real.nonNeg_ofRat (SFrac.dyadic_nonneg 1)

/-- `zᵏ`. -/
def pow (z : Cpx) : Nat → Cpx
  | 0 => Cpx.one
  | k + 1 => Cpx.mul (pow z k) z

/-- The conjugate `c − s i`. -/
def conj (z : Cpx) : Cpx := ⟨z.re, Real.neg z.im⟩

theorem pow_congr {z w : Cpx} (h : Cpx.Eqv z w) : (k : Nat) → Cpx.Eqv (pow z k) (pow w k)
  | 0 => Cpx.eqv_refl _
  | k + 1 => Cpx.mul_congr (pow_congr h k) h

theorem pow_add (z : Cpx) (k : Nat) : (l : Nat) →
    Cpx.Eqv (pow z (k + l)) (Cpx.mul (pow z k) (pow z l))
  | 0 => Cpx.eqv_symm (Cpx.mul_one _)
  | l + 1 => Cpx.eqv_trans (Cpx.mul_congr (pow_add z k l) (Cpx.eqv_refl z)) (Cpx.mul_assoc _ _ _)

theorem one_pow : (k : Nat) → Cpx.Eqv (pow Cpx.one k) Cpx.one
  | 0 => Cpx.eqv_refl _
  | k + 1 => Cpx.eqv_trans (Cpx.mul_one _) (one_pow k)

theorem mul_pow (z w : Cpx) : (k : Nat) →
    Cpx.Eqv (pow (Cpx.mul z w) k) (Cpx.mul (pow z k) (pow w k))
  | 0 => Cpx.eqv_symm (Cpx.mul_one _)
  | k + 1 => Cpx.eqv_trans (Cpx.mul_congr (mul_pow z w k) (Cpx.eqv_refl _))
      (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [pow z k, pow w k, z, w])
        (Ring.v 0 * Ring.v 1 * (Ring.v 2 * Ring.v 3)) (Ring.v 0 * Ring.v 2 * (Ring.v 1 * Ring.v 3)) rfl)

/-- `z^(a b) = (z^b)^a`. -/
theorem pow_mul (z : Cpx) (a : Nat) : (b : Nat) → Cpx.Eqv (pow z (a * b)) (pow (pow z b) a)
  | 0 => Cpx.eqv_symm (one_pow a)
  | b + 1 => Cpx.eqv_trans (pow_add z (a * b) a)
      (Cpx.eqv_trans (Cpx.mul_congr (pow_mul z a b) (Cpx.eqv_refl _))
        (Cpx.eqv_symm (mul_pow (pow z b) z a)))

/-- `z^(k + k) = (z z)^k`. -/
theorem pow_add_self (z : Cpx) (k : Nat) : Cpx.Eqv (pow z (k + k)) (pow (Cpx.mul z z) k) :=
  Cpx.eqv_trans (pow_add z k k) (Cpx.eqv_symm (mul_pow z z k))

/-- `z̄ z = c² + s²`. -/
theorem conj_mul_self (z : Cpx) :
    Cpx.Eqv (Cpx.mul (conj z) z)
      (Cpx.ofReal (Real.add (Real.mul z.re z.re) (Real.mul z.im z.im))) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
      (Ring.v 0 * Ring.v 0 + -(-Ring.v 1 * Ring.v 1)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
      (Ring.v 0 * Ring.v 1 + -Ring.v 1 * Ring.v 0) 0 rfl⟩

/-- On the circle, `z̄ z = 1`. -/
theorem conj_mul_self_eqv_one {z : Cpx} (hz : Quat.OnCircle z) :
    Cpx.Eqv (Cpx.mul (conj z) z) Cpx.one :=
  Cpx.eqv_trans (conj_mul_self z) ((Cpx.ofReal_eqv_iff _ _).2 hz)

/-- The circle is closed under products (the two-square identity). -/
theorem onCircle_mul {z w : Cpx} (hz : Quat.OnCircle z) (hw : Quat.OnCircle w) :
    Quat.OnCircle (Cpx.mul z w) :=
  Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, w.re, w.im])
      ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) * (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) +
        (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) * (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2))
      ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl)
    (Quat.mul_eqv_one hz hw)

theorem onCircle_one : Quat.OnCircle Cpx.one :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + 0 * 0) 1 rfl

theorem onCircle_pow {z : Cpx} (hz : Quat.OnCircle z) : (k : Nat) → Quat.OnCircle (pow z k)
  | 0 => onCircle_one
  | k + 1 => onCircle_mul (onCircle_pow hz k) hz

/-- On the circle, `zᵏ w = zᵏ` gives `w = 1`. -/
theorem eqv_one_of_pow_mul {z w : Cpx} (hz : Quat.OnCircle z) (k : Nat)
    (h : Cpx.Eqv (pow z k) (Cpx.mul (pow z k) w)) : Cpx.Eqv w Cpx.one :=
  -- `z̄ᵏ zᵏ = (z̄ z)ᵏ = 1`
  have hu : Cpx.Eqv (Cpx.mul (pow (conj z) k) (pow z k)) Cpx.one :=
    Cpx.eqv_trans (Cpx.eqv_symm (mul_pow (conj z) z k))
      (Cpx.eqv_trans (pow_congr (conj_mul_self_eqv_one hz) k) (one_pow k))
  Cpx.eqv_trans (Cpx.eqv_symm (Ring.CRing.one_mul Cpx.cring w))
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_symm hu) (Cpx.eqv_refl w))
      (Cpx.eqv_trans (Cpx.mul_assoc _ _ _)
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (Cpx.eqv_symm h)) hu)))

/-! ## Halving an angle -/

/-- `z = c + s i` on the circle, with `c ≥ 0`, `s ≥ 0`, `c ≤ 1`: the closed first quarter. -/
def Quarter (z : Cpx) : Prop :=
  Real.NonNeg z.re ∧ Real.NonNeg z.im ∧ Real.NonNeg (Real.add Real.one (Real.neg z.re)) ∧
    Quat.OnCircle z

/-- `√((1 + c)/2) + √((1 − c)/2) i`. -/
def halfAngle (z : Cpx) : Cpx :=
  ⟨Real.sqrt (Real.mul (Real.add Real.one z.re) halfR),
   Real.sqrt (Real.mul (Real.add Real.one (Real.neg z.re)) halfR)⟩

/-- The algebra of the half angle, over abstract reals: if `a² = (1 + c)/2`, `b² = (1 − c)/2`,
`ab = s/2` and `c² + s² = 1`, then `(a + b i)² = c + s i` and `a² + b² = 1`. -/
theorem half_algebra {c s a b : Real}
    (ha : Real.Eqv (Real.mul a a) (Real.mul (Real.add Real.one c) halfR))
    (hb : Real.Eqv (Real.mul b b) (Real.mul (Real.add Real.one (Real.neg c)) halfR))
    (hab : Real.Eqv (Real.mul a b) (Real.mul s halfR)) :
    Real.Eqv (Real.add (Real.mul a a) (Real.neg (Real.mul b b))) c ∧
    Real.Eqv (Real.add (Real.mul a b) (Real.mul b a)) s ∧
    Real.Eqv (Real.add (Real.mul a a) (Real.mul b b)) Real.one := by
  have two := Real.two_mul_half
  refine ⟨?_, ?_, ?_⟩
  · exact Real.eqv_trans (Real.add_congr ha (Real.neg_congr hb))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, halfR])
        ((1 + Ring.v 0) * Ring.v 1 + -((1 + -Ring.v 0) * Ring.v 1)) (Ring.v 0 * ((1 + 1) * Ring.v 1)) rfl)
        (Real.eqv_trans (Real.mul_congr (Real.eqv_refl c) two) (Real.mul_one c)))
  · exact Real.eqv_trans (Real.add_congr hab (Real.eqv_trans (Real.mul_comm b a) hab))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, halfR])
        (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) (Ring.v 0 * ((1 + 1) * Ring.v 1)) rfl)
        (Real.eqv_trans (Real.mul_congr (Real.eqv_refl s) two) (Real.mul_one s)))
  · exact Real.eqv_trans (Real.add_congr ha hb)
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, halfR])
        ((1 + Ring.v 0) * Ring.v 1 + (1 + -Ring.v 0) * Ring.v 1) ((1 + 1) * Ring.v 1) rfl) two)

/-- `((1 + c)/2)((1 − c)/2) = (s/2)²` when `c² + s² = 1`. -/
theorem half_product {c s : Real}
    (hcs : Real.Eqv (Real.add (Real.mul c c) (Real.mul s s)) Real.one) :
    Real.Eqv (Real.mul (Real.mul (Real.add Real.one c) halfR)
        (Real.mul (Real.add Real.one (Real.neg c)) halfR))
      (Real.mul (Real.mul s halfR) (Real.mul s halfR)) :=
  Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, halfR])
      ((1 + Ring.v 0) * Ring.v 2 * ((1 + -Ring.v 0) * Ring.v 2))
      (Ring.v 1 * Ring.v 2 * (Ring.v 1 * Ring.v 2) +
        Ring.v 2 * Ring.v 2 * (1 + -(Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1))) rfl)
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
        (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr hcs))
          (Real.add_neg Real.one)))
        (Ring.CRing.mul_zero Real.cring _))) (Real.add_zero _))

theorem halfAngle_algebra {z : Cpx} (hz : Quarter z) :
    Real.Eqv (Real.add (Real.mul (halfAngle z).re (halfAngle z).re)
        (Real.neg (Real.mul (halfAngle z).im (halfAngle z).im))) z.re ∧
    Real.Eqv (Real.add (Real.mul (halfAngle z).re (halfAngle z).im)
        (Real.mul (halfAngle z).im (halfAngle z).re)) z.im ∧
    Real.Eqv (Real.add (Real.mul (halfAngle z).re (halfAngle z).re)
        (Real.mul (halfAngle z).im (halfAngle z).im)) Real.one := by
  have ⟨hc, hs, hc1, hcs⟩ := hz
  have hA : Real.NonNeg (Real.mul (Real.add Real.one z.re) halfR) :=
    Real.nonNeg_mul (Real.nonNeg_add Real.nonNeg_one hc) nonNeg_halfR
  have hB : Real.NonNeg (Real.mul (Real.add Real.one (Real.neg z.re)) halfR) :=
    Real.nonNeg_mul hc1 nonNeg_halfR
  have hab : Real.Eqv (Real.mul (halfAngle z).re (halfAngle z).im) (Real.mul z.im halfR) :=
    Real.eqv_trans (Real.eqv_symm (Real.sqrt_mul hA hB))
      (Real.eqv_trans (Real.sqrt_congr (half_product hcs))
        (Real.sqrt_mul_self_eqv (Real.nonNeg_mul hs nonNeg_halfR)))
  exact half_algebra (Real.sqrt_mul_self hA) (Real.sqrt_mul_self hB) hab

/-- The half angle squares to the angle. -/
theorem halfAngle_mul_self {z : Cpx} (hz : Quarter z) :
    Cpx.Eqv (Cpx.mul (halfAngle z) (halfAngle z)) z :=
  ⟨(halfAngle_algebra hz).1, (halfAngle_algebra hz).2.1⟩

/-- The half angle of a point of the closed first quarter is again in it. -/
theorem halfAngle_quarter {z : Cpx} (hz : Quarter z) : Quarter (halfAngle z) := by
  have ⟨hc, _, hc1, _⟩ := hz
  have hA : Real.NonNeg (Real.mul (Real.add Real.one z.re) halfR) :=
    Real.nonNeg_mul (Real.nonNeg_add Real.nonNeg_one hc) nonNeg_halfR
  -- `1 − (1 + c)/2 = (1 − c)/2`
  have hle : Real.Le (Real.mul (Real.add Real.one z.re) halfR) Real.one :=
    Real.nonNeg_congr
      (Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
          (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
            (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr Real.two_mul_half))
              (Real.add_neg Real.one))) (Ring.CRing.mul_zero Real.cring _))) (Real.add_zero _)))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, halfR])
          ((1 + -Ring.v 0) * Ring.v 1 + 1 * (1 + -((1 + 1) * Ring.v 1)))
          (1 + -((1 + Ring.v 0) * Ring.v 1)) rfl))
      (Real.nonNeg_mul hc1 nonNeg_halfR)
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    Real.le_congr' (Real.eqv_refl _) Real.sqrt_one (Real.sqrt_le_sqrt hA hle),
    (halfAngle_algebra hz).2.2⟩

/-! ## The tower of rotations -/

/-- `i, √i, …`: the quarter turn halved `n` times. -/
def rotUp : Nat → Cpx
  | 0 => Cpx.i
  | n + 1 => halfAngle (rotUp n)

/-- The rotation by `1/2ⁿ` of a turn: `1, −1, i, √i, …`. -/
def rot : Nat → Cpx
  | 0 => Cpx.one
  | 1 => Cpx.ofReal (Real.neg Real.one)
  | n + 2 => rotUp n

theorem quarter_i : Quarter Cpx.i :=
  ⟨Real.nonNeg_zero, Real.nonNeg_one,
   Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 1 (1 + -0) rfl)
     Real.nonNeg_one,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 1 * 1) 1 rfl⟩

theorem rotUp_quarter : (n : Nat) → Quarter (rotUp n)
  | 0 => quarter_i
  | n + 1 => halfAngle_quarter (rotUp_quarter n)

/-- Every level of the tower squares to the level below. -/
theorem rot_succ_mul_self : (n : Nat) → Cpx.Eqv (Cpx.mul (rot (n + 1)) (rot (n + 1))) (rot n)
  | 0 =>
    ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 * -1 + -(0 * 0)) 1 rfl,
     Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 * 0 + 0 * -1) 0 rfl⟩
  | 1 => Cpx.i_mul_i
  | n + 2 => halfAngle_mul_self (rotUp_quarter n)

theorem rot_onCircle : (n : Nat) → Quat.OnCircle (rot n)
  | 0 => onCircle_one
  | 1 => Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 * -1 + 0 * 0) 1 rfl
  | n + 2 => (rotUp_quarter n).2.2.2

/-- `t_{n+1}^{2k} = tₙᵏ`. -/
theorem rot_succ_pow_add_self (n k : Nat) :
    Cpx.Eqv (pow (rot (n + 1)) (k + k)) (pow (rot n) k) :=
  Cpx.eqv_trans (pow_add_self _ k) (pow_congr (rot_succ_mul_self n) k)

/-- `tₙ^(2ⁿ) = 1`: a full turn. -/
theorem rot_pow_two_pow : (n : Nat) → Cpx.Eqv (pow (rot n) (2 ^ n)) Cpx.one
  | 0 => Cpx.mul_one _
  | n + 1 =>
    Cpx.eqv_trans (pow_mul (rot (n + 1)) (2 ^ n) 2)
      (Cpx.eqv_trans (pow_congr (Cpx.eqv_trans
        (Cpx.mul_congr (Ring.CRing.one_mul Cpx.cring _) (Cpx.eqv_refl _)) (rot_succ_mul_self n)) _)
        (rot_pow_two_pow n))

/-- `−1 ≠ 1` in the complex register. -/
theorem neg_one_not_eqv_one : ¬ Cpx.Eqv (Cpx.ofReal (Real.neg Real.one)) Cpx.one := fun h =>
  Real.one_not_eqv_neg_one (Real.eqv_symm h.1)

/-- No odd power of `t_{n+1}` is `1`. -/
theorem rot_succ_pow_odd : (n j : Nat) → ¬ Cpx.Eqv (pow (rot (n + 1)) (j + j + 1)) Cpx.one
  | 0, j, h =>
    -- `(−1)^(2j+1) = −1`
    have e : Cpx.Eqv (pow (rot 1) (j + j)) Cpx.one :=
      Cpx.eqv_trans (rot_succ_pow_add_self 0 j) (one_pow j)
    neg_one_not_eqv_one (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.eqv_trans
      (Cpx.mul_congr e (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _))) h)
  | n + 1, j, h =>
    -- squaring: `tₙ₊₁^odd = (tₙ₊₂²)^odd = (tₙ₊₂^odd)² = 1`
    rot_succ_pow_odd n j (Cpx.eqv_trans (pow_congr (Cpx.eqv_symm (rot_succ_mul_self (n + 1))) _)
      (Cpx.eqv_trans (mul_pow _ _ _) (Cpx.eqv_trans (Cpx.mul_congr h h) (Cpx.mul_one _))))

/-- Every natural is even or odd. -/
theorem even_or_odd : (k : Nat) → ∃ j, k = j + j ∨ k = j + j + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | k + 1 =>
    match even_or_odd k with
    | ⟨j, Or.inl e⟩ => ⟨j, Or.inr (by rw [e])⟩
    | ⟨j, Or.inr e⟩ => ⟨j + 1, Or.inl (by rw [e]; exact congrArg Nat.succ (Nat.succ_add j j).symm)⟩

theorem two_pow_succ_mul (n m : Nat) : 2 ^ n * m + 2 ^ n * m = 2 ^ (n + 1) * m := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_comm (2 ^ n + 2 ^ n) m, Nat.mul_add, Nat.mul_comm m (2 ^ n)]

/-- **The kernel**: `tₙᵏ = 1` exactly when `2ⁿ` divides `k`. -/
theorem rot_pow_eqv_one_iff : (n k : Nat) →
    (Cpx.Eqv (pow (rot n) k) Cpx.one ↔ ∃ m, k = 2 ^ n * m)
  | n, k => ⟨fun h => kernel n k h, fun ⟨m, e⟩ => by
      rw [e, Nat.mul_comm]
      exact Cpx.eqv_trans (pow_mul (rot n) m (2 ^ n))
        (Cpx.eqv_trans (pow_congr (rot_pow_two_pow n) m) (one_pow m))⟩
where
  kernel : (n k : Nat) → Cpx.Eqv (pow (rot n) k) Cpx.one → ∃ m, k = 2 ^ n * m
    | 0, k, _ => ⟨k, (Nat.one_mul k).symm⟩
    | n + 1, k, h =>
      match even_or_odd k with
      | ⟨j, Or.inl e⟩ =>
        have hj : Cpx.Eqv (pow (rot n) j) Cpx.one := by
          rw [e] at h
          exact Cpx.eqv_trans (Cpx.eqv_symm (rot_succ_pow_add_self n j)) h
        let ⟨m, em⟩ := kernel n j hj
        ⟨m, by rw [e, em, two_pow_succ_mul]⟩
      | ⟨j, Or.inr e⟩ => absurd (by rw [e] at h; exact h) (rot_succ_pow_odd n j)

/-! ## The dyadic angles -/

/-- The point of the circle at the dyadic angle `k/2ⁿ` of a turn: `tₙᵏ`. -/
def cexpD (k n : Nat) : Cpx := pow (rot n) k

theorem cexpD_def (k n : Nat) : cexpD k n = pow (rot n) k := rfl

theorem cexpD_onCircle (k n : Nat) : Quat.OnCircle (cexpD k n) := onCircle_pow (rot_onCircle n) k

/-- `(2k)/2ⁿ⁺¹` and `k/2ⁿ` are the same angle. -/
theorem cexpD_refine (k n : Nat) : Cpx.Eqv (cexpD (k + k) (n + 1)) (cexpD k n) :=
  rot_succ_pow_add_self n k

/-- Sums of angles go to products. -/
theorem cexpD_add (k l n : Nat) : Cpx.Eqv (cexpD (k + l) n) (Cpx.mul (cexpD k n) (cexpD l n)) :=
  pow_add _ k l

/-- One full turn changes nothing. -/
theorem cexpD_period (k n : Nat) : Cpx.Eqv (cexpD (k + 2 ^ n) n) (cexpD k n) :=
  Cpx.eqv_trans (pow_add _ k _)
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (rot_pow_two_pow n)) (Cpx.mul_one _))

/-- **The dyadic line modulo its integers is carried faithfully into the circle**: two dyadic
angles at level `n` give the same point exactly when they differ by whole turns. -/
theorem cexpD_eqv_iff (k l n : Nat) :
    Cpx.Eqv (cexpD k n) (cexpD l n) ↔ ∃ m, k = l + 2 ^ n * m ∨ l = k + 2 ^ n * m := by
  constructor
  · intro h
    cases Nat.le_total k l with
    | inl hkl =>
      obtain ⟨d, hd⟩ := Nat.le.dest hkl
      have e : Cpx.Eqv (pow (rot n) k) (Cpx.mul (pow (rot n) k) (pow (rot n) d)) := by
        rw [← hd] at h
        exact Cpx.eqv_trans h (pow_add _ k d)
      obtain ⟨m, hm⟩ := (rot_pow_eqv_one_iff n d).1 (eqv_one_of_pow_mul (rot_onCircle n) k e)
      exact ⟨m, Or.inr (by rw [← hd, hm])⟩
    | inr hlk =>
      obtain ⟨d, hd⟩ := Nat.le.dest hlk
      have e : Cpx.Eqv (pow (rot n) l) (Cpx.mul (pow (rot n) l) (pow (rot n) d)) := by
        rw [← hd] at h
        exact Cpx.eqv_trans (Cpx.eqv_symm h) (pow_add _ l d)
      obtain ⟨m, hm⟩ := (rot_pow_eqv_one_iff n d).1 (eqv_one_of_pow_mul (rot_onCircle n) l e)
      exact ⟨m, Or.inl (by rw [← hd, hm])⟩
  · intro ⟨m, h⟩
    have full : ∀ a, Cpx.Eqv (pow (rot n) (a + 2 ^ n * m)) (pow (rot n) a) := fun a =>
      Cpx.eqv_trans (pow_add _ a _)
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) ((rot_pow_eqv_one_iff n _).2 ⟨m, rfl⟩))
          (Cpx.mul_one _))
    cases h with
    | inl e => rw [e]; exact full l
    | inr e => rw [e]; exact Cpx.eqv_symm (full k)

/-- The half turn is `−1`, the quarter turn `i`. -/
theorem cexpD_half_quarter :
    Cpx.Eqv (cexpD 1 1) (Cpx.ofReal (Real.neg Real.one)) ∧ Cpx.Eqv (cexpD 1 2) Cpx.i :=
  ⟨Ring.CRing.one_mul Cpx.cring _, Ring.CRing.one_mul Cpx.cring _⟩

end Circle

end Geometry
