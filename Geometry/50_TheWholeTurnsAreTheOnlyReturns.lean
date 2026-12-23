import Geometry.«49_TheLimitsOfTheTurnAreThePhaseCircle»

/-!
# 50 — The whole turns are the only returns

(Title approved by the author 2026-12-23. Stage 2 of "A self-relating line is the phase
circle", part 3: the kernel.)

`e(θ) = 1` exactly when `θ` is an integer (`Circle.cexpR_eqv_one_iff`), so two angles give the
same point exactly when they differ by whole turns (`Circle.cexpR_eqv_iff`). No axioms.

* **The first quarter stays in the first quadrant** (`Circle.quarter_all`): the points
  `t_{m+2}ᵏ`, `k ≤ 2ᵐ`, have real and imaginary parts `≥ 0`. By induction on the level and then on
  `k`: a point leaving the quadrant would square to `1` at the level below, which the exact
  kernel of module 47 forbids. Hence the upper half (`Circle.upper_of_quarter`), and points between
  a quarter and three quarters of a turn are at distance `≥ 1` from `1`
  (`Circle.one_le_absC_far`).
* **No return between `5/16` and `5/8` of a turn** (`Circle.not_cexpR_eqv_one`), by the
  Lipschitz estimate of module 49 at an approximant of level 7.
* **Doubling** (`Circle.small_of_cexpR_eqv_one`): if `e(δ) = 1` and `δ ≤ 5/8`, then
  `δ ≤ (5/16)/2ʲ` for every `j` (apply the previous point to `2ʲδ`).
* **The kernel**: round `θ` to an integer `K` with `|θ − K| ≤ 9/16` (approximate splitting decides
  between three candidates), and the doubling bound on `±(θ − K)` gives `θ = K`.
* **`2π` is the arc length** (`Circle.polyLen_le`): a polygon inscribed at increasing angles is at most `2π` times the angle it
  spans, so over one turn at most `2π`, the limit of the regular ones (48).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Circle

/-! ## Natural-number facts -/

theorem two_pow_succ (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- `0 < k + 1 ≤ 2ᵐ⁺¹` is not a multiple of `2ᵐ⁺²`. -/
theorem not_dvd_small {m k : Nat} (hk : k + 1 ≤ 2 ^ (m + 1)) : (q : Nat) → k + 1 = 2 ^ (m + 2) * q → False
  | 0, h => Nat.noConfusion h
  | q + 1, h =>
    have h1 : 2 ^ (m + 2) ≤ k + 1 := by rw [h]; exact Nat.le_add_left _ _
    have h2 : 2 ^ (m + 1) < 2 ^ (m + 2) := by
      rw [two_pow_succ (m + 1)]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 hk))

/-! ## The first quarter -/

theorem quarter_congr {z w : Cpx} (h : Cpx.Eqv z w) (hz : Quarter z) : Quarter w :=
  ⟨Real.nonNeg_congr h.1 hz.1, Real.nonNeg_congr h.2 hz.2.1,
   Real.nonNeg_congr (Real.add_congr (Real.eqv_refl _) (Real.neg_congr h.1)) hz.2.2.1,
   Real.eqv_trans (Real.eqv_symm (nsqC_congr h)) hz.2.2.2⟩

theorem quarter_one : Quarter Cpx.one :=
  ⟨Real.nonNeg_one, Real.nonNeg_zero,
   Real.nonNeg_congr (Real.eqv_symm (Real.add_neg Real.one)) Real.nonNeg_zero, onCircle_one⟩

/-- `t_{m+2}^(2ᵐ) = i`: a quarter turn. -/
theorem rot_pow_quarter : (m : Nat) → Cpx.Eqv (pow (rot (m + 2)) (2 ^ m)) Cpx.i
  | 0 => Ring.CRing.one_mul Cpx.cring _
  | m + 1 => Cpx.eqv_trans (pow_mul (rot (m + 1 + 2)) (2 ^ m) 2)
      (Cpx.eqv_trans (pow_congr (Cpx.eqv_trans (Cpx.mul_congr (Ring.CRing.one_mul Cpx.cring _)
        (Cpx.eqv_refl _)) (rot_succ_mul_self (m + 2))) _) (rot_pow_quarter m))

theorem i_mul_re (w : Cpx) : Real.Eqv (Cpx.mul Cpx.i w).re (Real.neg w.im) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im])
    (0 * Ring.v 0 + -(1 * Ring.v 1)) (-Ring.v 1) rfl

theorem i_mul_im (w : Cpx) : Real.Eqv (Cpx.mul Cpx.i w).im w.re :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im])
    (0 * Ring.v 1 + 1 * Ring.v 0) (Ring.v 0) rfl

/-- `t^(2ᵐ + k') = i · t^(k')` at level `m + 2`. -/
theorem pow_quarter_add (m k' : Nat) :
    Cpx.Eqv (pow (rot (m + 2)) (2 ^ m + k')) (Cpx.mul Cpx.i (pow (rot (m + 2)) k')) :=
  Cpx.eqv_trans (pow_add _ (2 ^ m) k') (Cpx.mul_congr (rot_pow_quarter m) (Cpx.eqv_refl _))

/-- The first half: if the first quarter is in the first quadrant, the first half is in the
upper half-plane. -/
theorem upper_of_quarter {m : Nat} (hQ : ∀ k, k ≤ 2 ^ m → Quarter (pow (rot (m + 2)) k))
    (k : Nat) (hk : k ≤ 2 ^ (m + 1)) : Real.NonNeg (pow (rot (m + 2)) k).im :=
  (Nat.le_total k (2 ^ m)).elim (fun h => (hQ k h).2.1) fun h => by
    obtain ⟨k', hk'⟩ := Nat.le.dest h
    have hk'' : k' ≤ 2 ^ m := le_of_add_le_add_left' (2 ^ m) (by rw [hk', ← two_pow_succ]; exact hk)
    rw [← hk']
    exact Real.nonNeg_congr (Real.eqv_symm (Real.eqv_trans (pow_quarter_add m k').2 (i_mul_im _)))
      (hQ k' hk'').1

/-- The algebra of a point leaving the quadrant: on the circle, with `y ≥ 0`, `2xy ≥ 0` and
`x < 0`, the square is `1`. -/
theorem square_one_aux {x y : Real}
    (hcirc : Real.Eqv (Real.add (Real.mul x x) (Real.mul y y)) Real.one) (hy : Real.NonNeg y)
    (h2 : Real.NonNeg (Real.add (Real.mul x y) (Real.mul y x))) (hneg : Real.Pos (Real.neg x)) :
    Real.Eqv (Real.add (Real.mul x x) (Real.neg (Real.mul y y))) Real.one ∧
    Real.Eqv (Real.add (Real.mul x y) (Real.mul y x)) Real.zero := by
  have hxy : Real.NonNeg (Real.mul x y) :=
    Real.nonNeg_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, halfR])
        ((Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0) * Ring.v 2) (Ring.v 0 * Ring.v 1 * ((1 + 1) * Ring.v 2)) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) Real.two_mul_half) (Real.mul_one _)))
      (Real.nonNeg_mul h2 nonNeg_halfR)
  have hnxy : Real.NonNeg (Real.neg (Real.mul x y)) :=
    Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y])
      (-Ring.v 0 * Ring.v 1) (-(Ring.v 0 * Ring.v 1)) rfl) (Real.nonNeg_mul (Real.nonNeg_of_pos hneg) hy)
  have h0 : Real.Eqv (Real.mul x y) Real.zero := Real.eqv_zero_of_nonNeg_of_nonNeg_neg hxy hnxy
  have hap : Real.Apart x Real.zero :=
    Or.inl (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x])
      (-Ring.v 0) (0 + -Ring.v 0) rfl) hneg)
  obtain ⟨u, hu⟩ := Real.exists_inv_of_apart_zero hap
  have hy0 : Real.Eqv y Real.zero := Quat.eqv_zero_of_mul_eqv_zero (Real.eqv_trans (Real.mul_comm y x) h0) hu
  have hyy : Real.Eqv (Real.mul y y) Real.zero :=
    Real.eqv_trans (Real.mul_congr hy0 hy0) (Ring.CRing.mul_zero Real.cring _)
  have hxx : Real.Eqv (Real.mul x x) Real.one :=
    Real.eqv_trans (Real.eqv_symm (Real.add_zero _)) (Real.eqv_trans
      (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm hyy)) hcirc)
  exact ⟨Real.eqv_trans (Real.add_congr hxx (Real.eqv_trans (Real.neg_congr hyy)
      (Ring.CRing.neg_zero Real.cring))) (Real.add_zero _),
    Real.eqv_trans (Real.add_congr h0 (Real.eqv_trans (Real.mul_comm y x) h0)) (Real.add_zero _)⟩

/-- The induction step: the first quarter at level `m + 3` from the first quarter at `m + 2`. -/
theorem quarter_step {m : Nat} (hQ : ∀ k, k ≤ 2 ^ m → Quarter (pow (rot (m + 2)) k)) :
    (k : Nat) → k ≤ 2 ^ (m + 1) → Quarter (pow (rot (m + 1 + 2)) k)
  | 0, _ => quarter_one
  | k + 1, hk => by
    have hp := quarter_step hQ k (Nat.le_of_succ_le hk)
    have ht : Quarter (rot (m + 1 + 2)) := rotUp_quarter (m + 1)
    have hcirc : Quat.OnCircle (pow (rot (m + 1 + 2)) (k + 1)) := onCircle_mul hp.2.2.2 ht.2.2.2
    have hy : Real.NonNeg (pow (rot (m + 1 + 2)) (k + 1)).im :=
      Real.nonNeg_add (Real.nonNeg_mul hp.1 ht.2.1) (Real.nonNeg_mul hp.2.1 ht.1)
    have hx1 : Real.NonNeg (Real.add Real.one (Real.neg (pow (rot (m + 1 + 2)) (k + 1)).re)) :=
      Real.le_congr' (Real.eqv_refl _) (absC_of_onCircle hcirc) (re_le_absC _)
    refine ⟨(Real.nonNeg_iff_not_pos_neg _).2 fun hneg => ?_, hy, hx1, hcirc⟩
    -- the square is level `m + 2`'s point `k + 1`
    have hsq : Cpx.Eqv (Cpx.mul (pow (rot (m + 1 + 2)) (k + 1)) (pow (rot (m + 1 + 2)) (k + 1)))
        (pow (rot (m + 2)) (k + 1)) :=
      Cpx.eqv_trans (Cpx.eqv_symm (mul_pow _ _ (k + 1))) (pow_congr (rot_succ_mul_self (m + 2)) (k + 1))
    have hU := upper_of_quarter hQ (k + 1) hk
    have h1 := square_one_aux hcirc hy (Real.nonNeg_congr (Real.eqv_symm hsq.2) hU) hneg
    obtain ⟨q, hq⟩ := (rot_pow_eqv_one_iff (m + 2) (k + 1)).1 (Cpx.eqv_trans (Cpx.eqv_symm hsq) h1)
    exact not_dvd_small hk q hq

/-- **The first quarter of every level lies in the closed first quadrant.** -/
theorem quarter_all : (m : Nat) → ∀ k, k ≤ 2 ^ m → Quarter (pow (rot (m + 2)) k)
  | 0, 0, _ => quarter_one
  | 0, 1, _ => quarter_congr (Cpx.eqv_symm (Ring.CRing.one_mul Cpx.cring Cpx.i)) quarter_i
  | 0, k + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)
  | m + 1, k, hk => quarter_step (quarter_all m) k hk

/-- Between a quarter and three quarters of a turn, the point is at distance `≥ 1` from `1`. -/
theorem one_le_absC_far {m k : Nat} (h1 : 2 ^ m ≤ k) (h2 : k ≤ 2 ^ m + 2 ^ (m + 1)) :
    Real.Le Real.one (absC (sub1 (pow (rot (m + 2)) k))) := by
  obtain ⟨k', hk'⟩ := Nat.le.dest h1
  have hk'' : k' ≤ 2 ^ (m + 1) := le_of_add_le_add_left' (2 ^ m) (by rw [hk']; exact h2)
  -- `Re t^k = −Im t^{k'} ≤ 0`
  have hre : Real.NonNeg (Real.neg (pow (rot (m + 2)) k).re) := by
    rw [← hk']
    exact Real.nonNeg_congr (Real.eqv_symm (Real.neg_congr (Real.eqv_trans (pow_quarter_add m k').1
      (i_mul_re _)) |> fun h => Real.eqv_trans h (Ring.CRing.neg_neg Real.cring _)))
      (upper_of_quarter (quarter_all m) k' hk'')
  let w := pow (rot (m + 2)) k
  exact Real.le_trans' (Real.le_congr' (Real.eqv_refl _)
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re]) (1 + -Ring.v 0) (-(Ring.v 0 + -1)) rfl)
      (le_add_of_nonNeg hre))
    (neg_re_le_absC (sub1 w))

/-! ## No return between 5/16 and 5/8 of a turn -/

/-- `n/2⁷`. -/
def c7 (n : Nat) : SFrac := SFrac.dyad (zofNat n) 7

theorem ofRat_neg (p : SFrac) : Real.Eqv (Real.neg (Real.ofRat p)) (Real.ofRat (SFrac.neg p)) :=
  Real.eqv_of_pointwise fun _ => SFrac.eqv_refl _

/-- Equal-level dyadic comparison is integer comparison. -/
theorem zle_of_dyad_le {A B : Weight} {N : Nat} (h : SFrac.le (SFrac.dyad A N) (SFrac.dyad B N)) :
    zle A B := by
  have h' : A false * 2 ^ N + B true * 2 ^ N ≤ B false * 2 ^ N + A true * 2 ^ N := h
  rw [← add_mul', ← add_mul'] at h'
  exact Nat.le_of_mul_le_mul_right h' (two_pow_pos N)

/-- From a real bound `a ≥ x − e` with `x ≥ p` to the rational bound `a ≥ p − e`. -/
theorem lower_of_close {x : Real} {a p e : SFrac} (hc : Real.Le (Real.add x (Real.neg (Real.ofRat a))) (Real.ofRat e))
    (hp : Real.Le (Real.ofRat p) x) : SFrac.le (SFrac.add p (SFrac.neg e)) a :=
  (Real.le_ofRat_iff _ _).1 (Real.le_trans' (Real.le_congr'
      (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (ofRat_neg e)) (Real.eqv_symm (Real.ofRat_add _ _)))
      (Real.eqv_refl _) (Real.add_le_add_right' _ hp))
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, Real.ofRat a, Real.ofRat e])
      (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) (Ring.v 1 + -(Ring.v 0 + -Ring.v 2)) rfl) hc))

/-- From `x − a ≥ −e`... the rational bound `a ≤ p + e` from `x ≤ p` and `a − x ≤ e`. -/
theorem upper_of_close {x : Real} {a p e : SFrac} (hc : Real.Le (Real.add (Real.ofRat a) (Real.neg x)) (Real.ofRat e))
    (hp : Real.Le x (Real.ofRat p)) : SFrac.le a (SFrac.add p e) :=
  (Real.le_ofRat_iff _ _).1 (Real.le_trans'
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, Real.ofRat a, Real.ofRat e])
      (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) (Ring.v 0 + Ring.v 2 + -Ring.v 1) rfl) hc)
    (Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm (Real.ofRat_add _ _)) (Real.add_le_add_right' _ hp)))

/-- A real is within `1/2ᵐ` of its `m`-th approximant. -/
theorem close_apx (x : Real) (m : Nat) : Real.Close x (Real.ofRat (Real.apx x m)) (SFrac.dyadic m) :=
  Real.close_of_distLe fun k =>
    SFrac.le_trans (dist_seq_apx_le x m k) (SFrac.add_le_add_left _
      (SFrac.le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
        (SFrac.add_le_add_left _ (SFrac.dyadic_nonneg k))))

/-- **No return strictly above `5/16` and at most `5/8` of a turn.** -/
theorem not_cexpR_eqv_one {y : Real} (h1 : Real.Lt (Real.ofRat (c7 40)) y)
    (h2 : Real.Le y (Real.ofRat (c7 80))) : ¬ Cpx.Eqv (cexpR y) Cpx.one := fun he => by
  let K := Real.apxW y 5
  have hc := close_apx y 5
  -- `32/128 ≤ a ≤ 96/128` for the approximant `a = K/2⁷`
  have hlo : SFrac.le (c7 32) (Real.apx y 5) :=
    SFrac.le_trans (Nat.le_of_ble_eq_true rfl) (lower_of_close hc.1 (Real.le_of_lt' h1))
  have hhi : SFrac.le (Real.apx y 5) (c7 96) :=
    SFrac.le_trans (upper_of_close hc.2 h2) (Nat.le_of_ble_eq_true rfl)
  obtain ⟨j, hj⟩ := Real.exists_nat_of_zle (zle_of_dyad_le hlo)
  have hK : Isometric K (zofNat (32 + j)) := hj
  have hj' : 32 + j ≤ 32 + 64 := by
    have h3 : zle K (zofNat 96) := zle_of_dyad_le hhi
    have h4 : K false = K true + (32 + j) := (hK : K false + 0 = K true + (32 + j))
    have h5 : K false + 0 ≤ 96 + K true := h3
    rw [h4] at h5
    exact le_of_add_le_add_left' (K true) (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _).symm)
      (Nat.le_trans h5 (Nat.le_of_eq (Nat.add_comm 96 (K true)))))
  -- the point at the approximant is at distance `≥ 1` from `1`
  have hfar : Real.Le Real.one (absC (sub1 (cexpW K (5 + 2)))) :=
    Real.le_congr' (Real.eqv_refl _) (absC_congr (Cpx.add_congr (Cpx.eqv_symm (Cpx.eqv_trans
      (cexpW_congr hK _) (cexpW_ofNat _ _))) (Cpx.eqv_refl _)))
      (one_le_absC_far (m := 5) (k := 32 + j) (Nat.le_add_right 32 j) hj')
  -- but `e(y) = 1` is within `16/2⁵ = 1/2` of it
  have hnear := absC_le_of_cclose (cclose_cexpR_apx y 5)
    (SFrac.mul_nonneg (SFrac.ofNat_nonneg 8) (SFrac.dyadic_nonneg 5))
  have hnear' : Real.Le (absC (sub1 (cexpW K (5 + 2))))
      (Real.ofRat (SFrac.add (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic 5))
        (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic 5)))) :=
    Real.le_congr' (Real.eqv_trans (absC_congr (Cpx.add_congr he (Cpx.eqv_refl _)))
      (absC_sub_comm _ _)) (Real.eqv_refl _) hnear
  have hbad : SFrac.le SFrac.one (SFrac.add (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic 5))
      (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic 5))) :=
    (Real.le_ofRat_iff _ _).1 (Real.le_trans' hfar hnear')
  exact Bool.noConfusion (Nat.ble_eq_true_of_le hbad)

/-! ## Doubling -/

/-- `(5/16)/2ʲ`. -/
def sj (j : Nat) : SFrac := SFrac.mul (c7 40) (SFrac.dyadic j)

/-- `2δ ≤ 2s` gives `δ ≤ s`. -/
theorem le_of_add_self_le {δ s : Real} (h : Real.Le (Real.add δ δ) (Real.add s s)) : Real.Le δ s :=
  Real.nonNeg_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [δ, s, halfR])
      ((Ring.v 1 + Ring.v 1 + -(Ring.v 0 + Ring.v 0)) * Ring.v 2) ((Ring.v 1 + -Ring.v 0) * ((1 + 1) * Ring.v 2)) rfl)
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) Real.two_mul_half) (Real.mul_one _)))
    (Real.nonNeg_mul h nonNeg_halfR)

/-- The first step: `e(δ) = 1` and `δ ≤ 5/8` give `δ ≤ 5/16`. -/
theorem small_base (δ : Real) (he : Cpx.Eqv (cexpR δ) Cpx.one)
    (hle : Real.Le δ (Real.ofRat (c7 80))) : Real.Le δ (Real.ofRat (sj 0)) :=
  Real.le_of_not_lt fun hlt => not_cexpR_eqv_one
    (Real.lt_of_le_of_lt' (Real.le_of_eqv ((Real.ofRat_eqv_iff (c7 40) (sj 0)).2 rfl)) hlt) hle he

/-- **Doubling**: `e(δ) = 1` and `δ ≤ 5/8` give `δ ≤ (5/16)/2ʲ`. -/
theorem small_of_cexpR_eqv_one : (j : Nat) → (δ : Real) → Cpx.Eqv (cexpR δ) Cpx.one →
    Real.Le δ (Real.ofRat (c7 80)) → Real.Le δ (Real.ofRat (sj j))
  | 0, δ, he, hle => small_base δ he hle
  | j + 1, δ, he, hle =>
    have h0 := small_base δ he hle
    have he2 : Cpx.Eqv (cexpR (Real.add δ δ)) Cpx.one :=
      Cpx.eqv_trans (cexpR_add δ δ) (Cpx.eqv_trans (Cpx.mul_congr he he) (Cpx.mul_one _))
    have hle2 : Real.Le (Real.add δ δ) (Real.ofRat (c7 80)) :=
      Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add (sj 0) (sj 0)))
        ((Real.ofRat_eqv_iff (SFrac.add (sj 0) (sj 0)) (c7 80)).2 rfl)) (Real.add_le_add' h0 h0)
    have h := small_of_cexpR_eqv_one j (Real.add δ δ) he2 hle2
    le_of_add_self_le (Real.le_congr' (Real.eqv_refl _)
      (Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _)
          (SFrac.eqv_symm (SFrac.dyadic_add_dyadic j)))
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [c7 40, SFrac.dyadic (j + 1)])
          (Ring.v 0 * (Ring.v 1 + Ring.v 1)) (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) rfl)))
        (Real.ofRat_add _ _)) h)

/-! ## The kernel -/

/-- The integer `K` as a real. -/
def intR (K : Weight) : Real := Real.ofRat (SFrac.dyad K 0)

theorem intR_def (K : Weight) : intR K = Real.ofRat (SFrac.dyad K 0) := rfl

/-- Integers return: `e(K) = 1`. -/
theorem cexpR_intR (K : Weight) : Cpx.Eqv (cexpR (intR K)) Cpx.one :=
  have hc1 : Cpx.Eqv (conj Cpx.one) Cpx.one := ⟨Real.eqv_refl _, Ring.CRing.neg_zero Real.cring⟩
  Cpx.eqv_trans (cexpR_congr ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (Real.dyad_refineW K 0 2))))
    (Cpx.eqv_trans (cexpR_dyad (Real.refineW K 2) 0)
      (Cpx.eqv_trans (cexpW_refineW K 0 2)
        (Cpx.eqv_trans (Cpx.mul_congr (one_pow _) (Cpx.eqv_trans (pow_congr hc1 _) (one_pow _)))
          (Cpx.mul_one _))))

/-- `e(−x) = 1` when `e(x) = 1`. -/
theorem cexpR_neg_eqv_one {x : Real} (h : Cpx.Eqv (cexpR x) Cpx.one) :
    Cpx.Eqv (cexpR (Real.neg x)) Cpx.one :=
  Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _))
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (Cpx.eqv_symm h))
      (Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _))
        (Cpx.eqv_trans (cexpR_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x])
          (-Ring.v 0 + Ring.v 0) 0 rfl)) cexpR_zero)))

/-- `e(θ − K) = e(θ)`. -/
theorem cexpR_sub_intR (θ : Real) (K : Weight) :
    Cpx.Eqv (cexpR (Real.add θ (Real.neg (intR K)))) (cexpR θ) :=
  Cpx.eqv_trans (cexpR_add _ _)
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (cexpR_neg_eqv_one (cexpR_intR K))) (Cpx.mul_one _))

/-- A real `θ` with `e(θ) = 1` and `θ − K` within `5/8` on both sides is `K`. -/
theorem eqv_intR_of {θ : Real} {K : Weight} (he : Cpx.Eqv (cexpR θ) Cpx.one)
    (h1 : Real.Le (Real.add θ (Real.neg (intR K))) (Real.ofRat (c7 80)))
    (h2 : Real.Le (Real.neg (Real.add θ (Real.neg (intR K)))) (Real.ofRat (c7 80))) :
    Real.Eqv θ (intR K) :=
  have hd : Cpx.Eqv (cexpR (Real.add θ (Real.neg (intR K)))) Cpx.one :=
    Cpx.eqv_trans (cexpR_sub_intR θ K) he
  Real.eqv_of_close_mul 1 fun j =>
    have hs : SFrac.le (sj j) (SFrac.mul (SFrac.ofNat 1) (SFrac.dyadic j)) :=
      SFrac.mul_le_mul_of_nonneg_right (Nat.le_of_ble_eq_true rfl) (SFrac.dyadic_nonneg j)
    Real.close_mono ⟨small_of_cexpR_eqv_one j _ hd h1,
      Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, intR K])
        (-(Ring.v 0 + -Ring.v 1)) (Ring.v 1 + -Ring.v 0) rfl) (Real.eqv_refl _)
        (small_of_cexpR_eqv_one j _ (cexpR_neg_eqv_one hd) h2)⟩ hs

/-- `x ≤ y` gives `−y ≤ −x`. -/
theorem neg_le_neg' {x y : Real} (h : Real.Le x y) : Real.Le (Real.neg y) (Real.neg x) :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y])
    (Ring.v 1 + -Ring.v 0) (-Ring.v 0 + -(-Ring.v 1)) rfl) h

/-- `−x ≤ a` gives `−a ≤ x`. -/
theorem le_of_neg_le {x : Real} {a : SFrac} (h : Real.Le (Real.neg x) (Real.ofRat a)) :
    Real.Le (Real.ofRat (SFrac.neg a)) x :=
  Real.le_congr' (ofRat_neg a) (Ring.CRing.neg_neg Real.cring x) (neg_le_neg' h)

/-- `a < −x` gives `x ≤ −a`. -/
theorem le_neg_of_lt {x : Real} {a : SFrac} (h : Real.Lt (Real.ofRat a) (Real.neg x)) :
    Real.Le x (Real.ofRat (SFrac.neg a)) :=
  Real.le_congr' (Ring.CRing.neg_neg Real.cring x) (ofRat_neg a) (neg_le_neg' (Real.le_of_lt' h))

/-- Rational bounds on `δ₀` give `|δ₀ − s| ≤ 5/8`. -/
theorem shift_bounds {d0 : Real} {lo hi : SFrac} (s : Weight)
    (hlo : Real.Le (Real.ofRat lo) d0) (hhi : Real.Le d0 (Real.ofRat hi))
    (h1 : SFrac.le (SFrac.add hi (SFrac.neg (SFrac.dyad s 0))) (c7 80))
    (h2 : SFrac.le (SFrac.add (SFrac.dyad s 0) (SFrac.neg lo)) (c7 80)) :
    Real.Le (Real.add d0 (Real.neg (intR s))) (Real.ofRat (c7 80)) ∧
    Real.Le (Real.neg (Real.add d0 (Real.neg (intR s)))) (Real.ofRat (c7 80)) :=
  ⟨Real.le_trans' (Real.le_congr' (Real.eqv_refl _)
      (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (ofRat_neg _)) (Real.eqv_symm (Real.ofRat_add _ _)))
      (Real.add_le_add_right' _ hhi)) ((Real.le_ofRat_iff _ _).2 h1),
   Real.le_trans' (Real.le_congr'
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [d0, intR s]) (Ring.v 1 + -Ring.v 0) (-(Ring.v 0 + -Ring.v 1)) rfl)
      (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (ofRat_neg _)) (Real.eqv_symm (Real.ofRat_add _ _)))
      (Real.add_le_add' (Real.le_refl' (intR s)) (neg_le_neg' hlo))) ((Real.le_ofRat_iff _ _).2 h2)⟩

/-- `θ − (K₀ + s) = (θ − K₀) − s`. -/
theorem sub_intR_zadd (θ : Real) (K s : Weight) :
    Real.Eqv (Real.add θ (Real.neg (intR (zadd K s))))
      (Real.add (Real.add θ (Real.neg (intR K))) (Real.neg (intR s))) :=
  Real.eqv_trans (Real.add_congr (Real.eqv_refl θ) (Real.neg_congr (Real.eqv_trans
      ((Real.ofRat_eqv_iff _ _).2 (Real.dyad_zadd K s 0)) (Real.ofRat_add _ _))))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, intR K, intR s])
      (Ring.v 0 + -(Ring.v 1 + Ring.v 2)) (Ring.v 0 + -Ring.v 1 + -Ring.v 2) rfl)

set_option maxRecDepth 20000 in
/-- **The kernel is the integers**: `e(θ) = 1` exactly when `θ` is an integer. -/
theorem cexpR_eqv_one_iff (θ : Real) :
    Cpx.Eqv (cexpR θ) Cpx.one ↔ ∃ K : Weight, Real.Eqv θ (intR K) := by
  refine ⟨fun he => ?_, fun ⟨K, hK⟩ => Cpx.eqv_trans (cexpR_congr hK) (cexpR_intR K)⟩
  -- an integer `K₀` within `1 + 1/2⁴` of `θ`
  let K0 := SFrac.nearDyad (θ.seq 4) 0
  let e := SFrac.add (SFrac.dyadic 0) (SFrac.dyadic 4)
  have hc : Real.Close θ (intR K0) e :=
    Real.close_of_distLe fun k =>
      SFrac.le_trans (SFrac.dist_triangle _ (θ.seq 4) _)
        (SFrac.le_trans (SFrac.add_le_add (θ.reg k 4) (SFrac.dist_nearDyad_le (θ.seq 4) 0))
          (SFrac.le_congr (Ring.eqv_of_check SFrac.cring
              (Ring.env SFrac.cring [SFrac.dyadic k, SFrac.dyadic 4, SFrac.dyadic 0])
              (Ring.v 2 + Ring.v 1 + Ring.v 0) (Ring.v 0 + Ring.v 1 + Ring.v 2) rfl)
            (SFrac.eqv_refl _)
            (SFrac.add_le_add_left _ (SFrac.le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
              (SFrac.add_le_add_left _ (SFrac.dyadic_nonneg k))))))
  let d0 := Real.add θ (Real.neg (intR K0))
  have hhi0 : Real.Le d0 (Real.ofRat e) := hc.1
  have hlo0 : Real.Le (Real.ofRat (SFrac.neg e)) d0 :=
    le_of_neg_le (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, intR K0])
      (Ring.v 1 + -Ring.v 0) (-(Ring.v 0 + -Ring.v 1)) rfl) (Real.eqv_refl _) hc.2)
  have finish : ∀ (s : Weight) {lo hi : SFrac}, Real.Le (Real.ofRat lo) d0 → Real.Le d0 (Real.ofRat hi) →
      SFrac.le (SFrac.add hi (SFrac.neg (SFrac.dyad s 0))) (c7 80) →
      SFrac.le (SFrac.add (SFrac.dyad s 0) (SFrac.neg lo)) (c7 80) →
      ∃ K : Weight, Real.Eqv θ (intR K) := fun s _ _ hlo hhi h1 h2 =>
    have hb := shift_bounds s hlo hhi h1 h2
    have hδ := sub_intR_zadd θ K0 s
    ⟨zadd K0 s, eqv_intR_of he (Real.le_congr' (Real.eqv_symm hδ) (Real.eqv_refl _) hb.1)
      (Real.le_congr' (Real.neg_congr (Real.eqv_symm hδ)) (Real.eqv_refl _) hb.2)⟩
  have hlt : Real.Lt (Real.ofRat (c7 56)) (Real.ofRat (c7 72)) :=
    (Real.lt_ofRat_iff _ _).2 fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)
  cases Real.lt_or_lt_of_lt hlt d0 with
  | inl hA =>
    -- `δ₀ > 7/16`: take `K₀ + 1`
    exact finish (zofNat 1) (Real.le_of_lt' hA) hhi0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  | inr hB =>
    cases Real.lt_or_lt_of_lt hlt (Real.neg d0) with
    | inl hB1 =>
      -- `δ₀ < −7/16`: take `K₀ − 1`
      exact finish (zneg (zofNat 1)) hlo0 (le_neg_of_lt hB1)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    | inr hB2 =>
      -- `|δ₀| < 9/16`: take `K₀`
      exact finish (zofNat 0) (le_of_neg_le (Real.le_of_lt' hB2)) (Real.le_of_lt' hB)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

/-- **The line modulo its integers embeds in the circle** (onto: module 53, `phase_circle`): two angles give the same point exactly when
they differ by an integer. -/
theorem cexpR_eqv_iff (θ φ : Real) :
    Cpx.Eqv (cexpR θ) (cexpR φ) ↔ ∃ K : Weight, Real.Eqv (Real.add θ (Real.neg φ)) (intR K) := by
  have e0 : Real.Eqv (Real.add (Real.neg φ) φ) Real.zero :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [φ]) (-Ring.v 0 + Ring.v 0) 0 rfl
  have eθ : Real.Eqv θ (Real.add (Real.add θ (Real.neg φ)) φ) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, φ]) (Ring.v 0) (Ring.v 0 + -Ring.v 1 + Ring.v 1) rfl
  -- `e(−φ) e(φ) = 1`
  have hinv : Cpx.Eqv (Cpx.mul (cexpR (Real.neg φ)) (cexpR φ)) Cpx.one :=
    Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add (Real.neg φ) φ)) (Cpx.eqv_trans (cexpR_congr e0) cexpR_zero)
  have hsplit : Cpx.Eqv (cexpR (Real.add θ (Real.neg φ))) (Cpx.mul (cexpR θ) (cexpR (Real.neg φ))) :=
    cexpR_add θ (Real.neg φ)
  have hθ : Cpx.Eqv (cexpR θ) (Cpx.mul (cexpR (Real.add θ (Real.neg φ))) (cexpR φ)) :=
    Cpx.eqv_trans (cexpR_congr eθ) (cexpR_add (Real.add θ (Real.neg φ)) φ)
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (cexpR_eqv_one_iff (Real.add θ (Real.neg φ)))
  · exact Cpx.eqv_trans hsplit (Cpx.eqv_trans (Cpx.mul_congr h (Cpx.eqv_refl _))
      (Cpx.eqv_trans (Cpx.mul_comm _ _) hinv))
  · exact Cpx.eqv_trans hθ (Cpx.eqv_trans (Cpx.mul_congr h (Cpx.eqv_refl _))
      (Ring.CRing.one_mul Cpx.cring _))

/-! ## `2π` is the arc length: no inscribed polygon is longer -/

theorem algA (P x d : Real) : Real.Eqv (Real.mul P (Real.add x (Real.add d d)))
    (Real.add (Real.mul P x) (Real.mul (Real.add P P) d)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [P, x, d])
      (Ring.v 0 * (Ring.v 1 + (Ring.v 2 + Ring.v 2))) (Ring.v 0 * Ring.v 1 + (Ring.v 0 + Ring.v 0) * Ring.v 2) rfl
theorem algB (P a : Real) : Real.Eqv Real.zero (Real.mul P (Real.add a (Real.neg a))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [P, a]) 0 (Ring.v 0 * (Ring.v 1 + -Ring.v 1)) rfl
theorem algC (P a b c : Real) : Real.Eqv (Real.add (Real.mul P (Real.add b (Real.neg a))) (Real.mul P (Real.add c (Real.neg b))))
    (Real.mul P (Real.add c (Real.neg a))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [P, a, b, c])
    (Ring.v 0 * (Ring.v 2 + -Ring.v 1) + Ring.v 0 * (Ring.v 3 + -Ring.v 2)) (Ring.v 0 * (Ring.v 3 + -Ring.v 1)) rfl

/-- Lipschitz with a real increment. -/
theorem lip_real {θ φ : Real} (h : Real.Le θ φ) :
    Real.Le (absC (Cpx.add (cexpR θ) (Cpx.neg (cexpR φ)))) (Real.mul twoPi (Real.add φ (Real.neg θ))) := by
  let x := Real.add φ (Real.neg θ)
  have hx : Real.NonNeg x := h
  refine le_of_forall_le_add_mul (C := Real.add twoPi twoPi) 16
    (Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _))
      ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (SFrac.ofNat_add 8 8))))
      (Real.add_le_add' twoPi_le_natR twoPi_le_natR)) fun n => ?_
  let q := Real.apx x n
  let D := SFrac.dyadic n
  have hc := close_apx x n
  have e1 : Real.Le x (Real.ofRat (SFrac.add q D)) :=
    Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm (Real.ofRat_add _ _))
      (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, Real.ofRat q, Real.ofRat D])
        (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) (Ring.v 1 + Ring.v 2 + -Ring.v 0) rfl) hc.1)
  have e2 : Real.Le (Real.ofRat (SFrac.add q D)) (Real.add x (Real.add (Real.ofRat D) (Real.ofRat D))) :=
    Real.le_congr' (Real.eqv_symm (Real.ofRat_add _ _)) (Real.eqv_refl _)
      (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, Real.ofRat q, Real.ofRat D])
        (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) (Ring.v 0 + (Ring.v 2 + Ring.v 2) + -(Ring.v 1 + Ring.v 2)) rfl) hc.2)
  have hE : Real.Le (Real.neg x) (Real.ofRat (SFrac.add q D)) :=
    Real.le_trans' (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x])
      (Ring.v 0 + Ring.v 0) (Ring.v 0 + -(-Ring.v 0)) rfl) (Real.nonNeg_add hx hx)) e1
  have hcl : Real.Close θ φ (SFrac.add q D) :=
    ⟨Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, φ])
      (-(Ring.v 1 + -Ring.v 0)) (Ring.v 0 + -Ring.v 1) rfl) (Real.eqv_refl _) hE, e1⟩
  exact Real.le_trans' (absC_cexpR_sub_le (Real.distLe_of_close hcl))
    (Real.le_congr' (Real.eqv_refl _) (algA twoPi x (Real.ofRat D))
      (Real.mul_le_mul_of_nonNeg_left e2 nonNeg_twoPi))

/-- Length of the polygon through `e(p 0), …, e(p n)`. -/
def polyLen (p : Nat → Real) : Nat → Real
  | 0 => Real.zero
  | n + 1 => Real.add (polyLen p n) (absC (Cpx.add (cexpR (p n)) (Cpx.neg (cexpR (p (n + 1))))))

/-- Every inscribed polygon with increasing angles has length at most `2π` times the angle. -/
theorem polyLen_le (p : Nat → Real) (hp : ∀ n, Real.Le (p n) (p (n + 1))) : (n : Nat) →
    Real.Le (polyLen p n) (Real.mul twoPi (Real.add (p n) (Real.neg (p 0))))
  | 0 => Real.le_of_eqv (algB twoPi (p 0))
  | n + 1 => Real.le_congr' (Real.eqv_refl _) (algC twoPi (p 0) (p n) (p (n + 1)))
      (Real.add_le_add' (polyLen_le p hp n) (lip_real (hp n)))

end Circle

end Geometry
