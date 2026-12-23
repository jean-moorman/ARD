import Geometry.«51_GluingTheCarriesOfSelfRelationIsALine»

/-!
# 52 — The half turn passes once from unity to the exchange

(Title approved by the author 2026-12-22; formerly the working title "The shadow of the turn decreases on
the half turn". Stage 2 of "A self-relating line is the phase
circle", part 4: the order on the half turn, needed for onto.)

The real part of `e` (its shadow on the axis of `1`) strictly decreases on the first half turn
(stated at rational angles). No axioms.

* **Far from `1`** on `(9/32, 5/8]` (`Circle.half_le_absC_far`): `|e(y) − 1| ≥ 1/2`.
* **Doubling** (`Circle.absC_sub1_add_self`): `|e(2x) − 1| ≤ 2|e(x) − 1|`; hence the **chord lower
  bound** `|e(x) − 1| ≥ 1/2ʲ⁺¹` on `((9/32)/2ʲ, 5/8]` (`Circle.chord_lower`), and the chord is
  positive at every rational in `(0, 5/8]` (`Circle.chord_pos_of`).
* **The sine is positive on the open half turn**: `|e(2x) − 1|² = 4 (Im e(x))²`
  (`Circle.nsqC_sub1_mul_self`); `Im e(x) ≥ 0` for every real `x ∈ [0, 1/2]`
  (`Circle.im_nonneg`, by dyadic points inside `[0, 1/2]` and module 50's upper half); so
  `Im e(t) > 0` for rationals `t ∈ (0, 1/2)` (`Circle.im_pos`).
* **Strict decrease** (`Circle.re_lt_re`): for rationals `0 ≤ q < r ≤ 1/2`,
  `Re e(r) < Re e(q)`, since `Re e(q) − Re e(r) = 2 Im e((q+r)/2) Im e((r−q)/2)`.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Circle

/-! ## Far from `1` -/

/-- `1/2` as a dyadic. -/
def halfQ : SFrac := SFrac.dyad (zofNat 1) 1

/-- **On `(9/32, 5/8]` the point is at distance `≥ 1/2` from `1`.** -/
theorem half_le_absC_far {y : Real} (h1 : Real.Lt (Real.ofRat (c7 36)) y)
    (h2 : Real.Le y (Real.ofRat (c7 80))) :
    Real.Le (Real.ofRat (SFrac.dyadic 1)) (absC (sub1 (cexpR y))) := by
  let K := Real.apxW y 5
  have hc := close_apx y 5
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
  let W := cexpW K (5 + 2)
  have hfar : Real.Le Real.one (absC (sub1 W)) :=
    Real.le_congr' (Real.eqv_refl _) (absC_congr (Cpx.add_congr (Cpx.eqv_symm (Cpx.eqv_trans
      (cexpW_congr hK _) (cexpW_ofNat _ _))) (Cpx.eqv_refl _)))
      (one_le_absC_far (m := 5) (k := 32 + j) (Nat.le_add_right 32 j) hj')
  let H := Real.ofRat (SFrac.add (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic 5))
    (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic 5)))
  have hnear : Real.Le (absC (Cpx.add W (Cpx.neg (cexpR y)))) H :=
    Real.le_congr' (absC_sub_comm _ _) (Real.eqv_refl _) (absC_le_of_cclose (cclose_cexpR_apx y 5)
      (SFrac.mul_nonneg (SFrac.ofNat_nonneg 8) (SFrac.dyadic_nonneg 5)))
  -- `|W − 1| ≤ |W − e(y)| + |e(y) − 1|`
  have hsplit : Cpx.Eqv (sub1 W) (Cpx.add (Cpx.add W (Cpx.neg (cexpR y))) (sub1 (cexpR y))) :=
    Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [W, cexpR y])
      (Ring.v 0 + -1) (Ring.v 0 + -Ring.v 1 + (Ring.v 1 + -1)) rfl
  have htri : Real.Le Real.one (Real.add H (absC (sub1 (cexpR y)))) :=
    Real.le_trans' hfar (Real.le_congr' (Real.eqv_symm (absC_congr hsplit)) (Real.eqv_refl _)
      (Real.le_trans' (absC_add_le _ _) (Real.add_le_add' hnear (Real.le_refl' _))))
  have hval : Real.Eqv (Real.add Real.one (Real.neg H)) (Real.ofRat (SFrac.dyadic 1)) :=
    Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (ofRat_neg _))
      (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 rfl))
  exact Real.le_congr' hval (Real.eqv_refl _)
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [H, absC (sub1 (cexpR y))])
      (Ring.v 0 + Ring.v 1 + -1) (Ring.v 1 + -(1 + -Ring.v 0)) rfl) htri)

/-! ## Doubling and the chord lower bound -/

/-- `|e(2x) − 1| ≤ 2 |e(x) − 1|`. -/
theorem absC_sub1_add_self (x : Real) :
    Real.Le (absC (sub1 (cexpR (Real.add x x))))
      (Real.add (absC (sub1 (cexpR x))) (absC (sub1 (cexpR x)))) :=
  have hw := cexpR_onCircle x
  have e1 : Real.Eqv (absC (sub1 (cexpR (Real.add x x))))
      (Real.mul (absC (sub1 (cexpR x))) (absC (add1 (cexpR x)))) :=
    Real.eqv_trans (absC_congr (Cpx.add_congr (cexpR_add x x) (Cpx.eqv_refl _)))
      (Real.eqv_trans (absC_congr (sub1_mul_self _)) (absC_mul _ _))
  have h2 : Real.Le (absC (add1 (cexpR x))) (Real.add Real.one Real.one) :=
    Real.le_trans' (absC_add_le (cexpR x) Cpx.one) (Real.add_le_add' (Real.le_of_eqv (absC_of_onCircle hw))
      (Real.le_of_eqv (absC_of_onCircle onCircle_one)))
  Real.le_congr' (Real.eqv_symm e1)
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [absC (sub1 (cexpR x))])
      (Ring.v 0 * (1 + 1)) (Ring.v 0 + Ring.v 0) rfl)
    (Real.mul_le_mul_of_nonNeg_left h2 (absC_nonneg _))

/-- `(9/32)/2ʲ`. -/
def tj (j : Nat) : SFrac := SFrac.mul (c7 36) (SFrac.dyadic j)

/-- `a < x` twice gives `a + a < x + x`. -/
theorem lt_add_self {a x : Real} (h : Real.Lt a x) : Real.Lt (Real.add a a) (Real.add x x) :=
  Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, x])
    (Ring.v 1 + -Ring.v 0 + (Ring.v 1 + -Ring.v 0)) (Ring.v 1 + Ring.v 1 + -(Ring.v 0 + Ring.v 0)) rfl)
    (Real.pos_add h h)

/-- **The chord lower bound**: on `((9/32)/2ʲ, 5/8]`, `|e(x) − 1| ≥ 1/2ʲ⁺¹`. -/
theorem chord_lower : (j : Nat) → (x : Real) → Real.Lt (Real.ofRat (tj j)) x →
    Real.Le x (Real.ofRat (c7 80)) → Real.Le (Real.ofRat (SFrac.dyadic (j + 1))) (absC (sub1 (cexpR x)))
  | 0, _, h1, h2 => half_le_absC_far
      (Real.lt_of_le_of_lt' (Real.le_of_eqv ((Real.ofRat_eqv_iff (c7 36) (tj 0)).2 rfl)) h1) h2
  | j + 1, x, h1, h2 =>
    have hs : Real.Lt (Real.ofRat (c7 36)) (Real.ofRat (c7 40)) :=
      (Real.lt_ofRat_iff _ _).2 fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)
    match Real.lt_or_lt_of_lt hs x with
    | Or.inl hA => Real.le_trans' ((Real.le_ofRat_iff _ _).2 (SFrac.dyadic_anti (Nat.le_add_left 1 (j + 1))))
        (half_le_absC_far hA h2)
    | Or.inr hB =>
      have hxx : Real.Le (Real.add x x) (Real.ofRat (c7 80)) :=
        Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _))
          ((Real.ofRat_eqv_iff (SFrac.add (c7 40) (c7 40)) (c7 80)).2 rfl))
          (Real.add_le_add' (Real.le_of_lt' hB) (Real.le_of_lt' hB))
      have hrel : Real.Eqv (Real.add (Real.ofRat (tj (j + 1))) (Real.ofRat (tj (j + 1)))) (Real.ofRat (tj j)) :=
        Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2
          (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [c7 36, SFrac.dyadic (j + 1)])
            (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) (Ring.v 0 * (Ring.v 1 + Ring.v 1)) rfl)
            (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.dyadic_add_dyadic j))))
      have hlt : Real.Lt (Real.ofRat (tj j)) (Real.add x x) :=
        Real.lt_of_le_of_lt' (Real.le_of_eqv (Real.eqv_symm hrel)) (lt_add_self h1)
      have hIH := chord_lower j (Real.add x x) hlt hxx
      le_of_add_self_le (Real.le_congr' (Real.eqv_symm (ofRat_dyadic_add (j + 1))) (Real.eqv_refl _)
        (Real.le_trans' hIH (absC_sub1_add_self x)))

theorem pos_ofRat_dyadic (n : Nat) : Real.Pos (Real.ofRat (SFrac.dyadic n)) :=
  (Real.pos_iff_lt _).2 ((Real.lt_ofRat_iff _ _).2 (SFrac.dyadic_pos n))

/-- **The chord is positive at every rational in `(0, 5/8]`.** -/
theorem chord_pos_of {t : SFrac} (h0 : SFrac.lt SFrac.zero t) (h1 : SFrac.le t (c7 80)) :
    Real.Pos (absC (sub1 (cexpR (Real.ofRat t)))) :=
  let J := t.den
  let D := Real.ofRat (SFrac.dyadic J)
  have hc : Real.Pos (Real.ofRat (SFrac.add SFrac.one (SFrac.neg (c7 36)))) :=
    (Real.pos_iff_lt _).2 ((Real.lt_ofRat_iff _ _).2 fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h))
  -- `(9/32) d < d`
  have hlt1 : Real.Lt (Real.ofRat (tj J)) D :=
    Real.pos_congr (Real.eqv_trans (Real.mul_congr (Real.eqv_trans (Real.ofRat_add _ _)
        (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm (ofRat_neg _)))) (Real.eqv_refl D))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat (c7 36), D])
          ((1 + -Ring.v 0) * Ring.v 1) (Ring.v 1 + -(Ring.v 0 * Ring.v 1)) rfl)
        (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (Real.eqv_symm (Real.ofRat_mul _ _))))))
      (Real.pos_mul hc (pos_ofRat_dyadic J))
  have hlt : Real.Lt (Real.ofRat (tj J)) (Real.ofRat t) :=
    Real.lt_of_lt_of_le' hlt1 ((Real.le_ofRat_iff _ _).2 (SFrac.dyadic_le h0))
  Real.pos_of_pos_of_le (pos_ofRat_dyadic (J + 1)) (chord_lower J _ hlt ((Real.le_ofRat_iff _ _).2 h1))

/-! ## The sine -/

/-- On the circle, `|w² − 1|² = 4 (Im w)²`. -/
theorem nsqC_sub1_mul_self {w : Cpx} (hw : Quat.OnCircle w) :
    Real.Eqv (nsqC (sub1 (Cpx.mul w w))) (Real.mul fourR (Real.mul w.im w.im)) :=
  have e1 : Real.Eqv (nsqC (sub1 (Cpx.mul w w)))
      (Real.add (Real.mul fourR (Real.mul w.im w.im))
        (Real.mul (Real.add (nsqC w) (Real.neg Real.one)) (Real.add (nsqC w) (Real.neg Real.one)))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im])
      ((Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1) + -1) * (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1) + -1) +
        (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0 + -0) * (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0 + -0))
      ((1 + 1 + (1 + 1)) * (Ring.v 1 * Ring.v 1) +
        (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + -1) * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + -1)) rfl
  have h0 : Real.Eqv (Real.add (nsqC w) (Real.neg Real.one)) Real.zero :=
    Real.eqv_trans (Real.add_congr hw (Real.eqv_refl _)) (Real.add_neg Real.one)
  Real.eqv_trans e1 (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
    (Real.eqv_trans (Real.mul_congr h0 (Real.eqv_refl _)) (Ring.CRing.zero_mul Real.cring _))) (Real.add_zero _))

theorem pos_fourR : Real.Pos fourR :=
  Real.pos_add (Real.pos_add Real.pos_one Real.pos_one) (Real.pos_add Real.pos_one Real.pos_one)

/-- A positive chord at `2x` gives a positive square of the sine at `x`. -/
theorem pos_im_sq_of {x : Real} (h : Real.Pos (absC (sub1 (cexpR (Real.add x x))))) :
    Real.Pos (Real.mul (cexpR x).im (cexpR x).im) :=
  have hn : Real.Pos (nsqC (sub1 (Cpx.mul (cexpR x) (cexpR x)))) :=
    Real.pos_congr (Real.eqv_trans (absC_mul_self _) (nsqC_congr (Cpx.add_congr (cexpR_add x x)
      (Cpx.eqv_refl _)))) (Real.pos_mul h h)
  Real.pos_of_mul_pos_of_pos (Real.pos_congr (Real.eqv_trans (nsqC_sub1_mul_self (cexpR_onCircle x))
    (Real.mul_comm _ _)) hn) pos_fourR

/-- `s² > 0` and `s ≥ 0` give `s > 0`. -/
theorem pos_of_mul_self_pos {s : Real} (h : Real.Pos (Real.mul s s)) (hs : Real.NonNeg s) : Real.Pos s :=
  let ⟨u, hu⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 h))
  (Real.apart_zero_of_mul_eqv_one (y := Real.mul s u) (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _)) hu)).elim
    (fun hl => absurd (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s])
      (0 + -Ring.v 0) (-Ring.v 0) rfl) hl) ((Real.nonNeg_iff_not_pos_neg s).1 hs))
    (fun hr => (Real.pos_iff_lt s).2 hr)

/-- `zle A B` gives `A/2ᴺ ≤ B/2ᴺ`. -/
theorem dyad_le_of_zle {A B : Weight} {N : Nat} (h : zle A B) : SFrac.le (SFrac.dyad A N) (SFrac.dyad B N) := by
  show A false * 2 ^ N + B true * 2 ^ N ≤ B false * 2 ^ N + A true * 2 ^ N
  rw [← add_mul', ← add_mul']
  exact Nat.mul_le_mul_right _ h

/-- `2ⁿ⁺¹/2ⁿ⁺² = 1/2`. -/
theorem dyad_half (n : Nat) : SFrac.Eqv (SFrac.dyad (zofNat (2 ^ (n + 1))) (n + 2)) halfQ := by
  show 2 ^ (n + 1) * 2 + 0 * 2 ^ (n + 2) = 0 * 2 + 1 * 2 ^ (n + 2)
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  rfl

theorem dyad_zero (N : Nat) : SFrac.Eqv (SFrac.dyad (zofNat 0) N) SFrac.zero := by
  show 0 * 1 + 0 * 2 ^ N = 0 * 1 + 0 * 2 ^ N
  rfl

/-- `p ≤ x` and `0 ≤ e` give `p − x ≤ e`. -/
theorem sub_le_of_le_of_nonneg {p x e : Real} (hpx : Real.Le p x) (he : Real.Le Real.zero e) :
    Real.Le (Real.add p (Real.neg x)) e :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [p, x, e])
    (Ring.v 2 + -0 + (Ring.v 1 + -Ring.v 0)) (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) rfl) (Real.nonNeg_add he hpx)

/-- A real in `[0, 1/2]` is within `1/2ⁿ` of a point `k/2ⁿ⁺²` with `k ≤ 2ⁿ⁺¹`. -/
theorem exists_dyad_half {x : Real} (h0 : Real.Le Real.zero x) (h1 : Real.Le x (Real.ofRat halfQ))
    (n : Nat) : ∃ k, k ≤ 2 ^ (n + 1) ∧ Real.Close x (Real.ofRat (SFrac.dyad (zofNat k) (n + 2))) (SFrac.dyadic n) := by
  let K := Real.apxW x n
  have hc := close_apx x n
  have hd0 : Real.Le Real.zero (Real.ofRat (SFrac.dyadic n)) :=
    (Real.le_ofRat_iff _ _).2 (SFrac.dyadic_nonneg n)
  cases zle_total K (zofNat 0) with
  | inl hK =>
    -- `K ≤ 0`: take `0`
    have ha : Real.Le (Real.ofRat (Real.apx x n)) (Real.ofRat (SFrac.dyad (zofNat 0) (n + 2))) :=
      (Real.le_ofRat_iff _ _).2 (dyad_le_of_zle hK)
    have hz : Real.Eqv (Real.ofRat (SFrac.dyad (zofNat 0) (n + 2))) Real.zero :=
      (Real.ofRat_eqv_iff _ _).2 (dyad_zero _)
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · exact Real.le_trans' (Real.add_le_add' (Real.le_refl' x) (neg_le_neg' ha)) hc.1
    · exact sub_le_of_le_of_nonneg (Real.le_congr' (Real.eqv_symm hz) (Real.eqv_refl _) h0) hd0
  | inr hK =>
    obtain ⟨k, hk⟩ := Real.exists_nat_of_zle hK
    have hKk : Isometric K (zofNat k) := by
      have h' : K false + (0 + 0) = K true + (0 + k) := hk
      rw [Nat.zero_add, Nat.zero_add] at h'
      exact h'
    have ha : Real.Eqv (Real.ofRat (Real.apx x n)) (Real.ofRat (SFrac.dyad (zofNat k) (n + 2))) :=
      (Real.ofRat_eqv_iff _ _).2 (SFrac.dyad_congr hKk _)
    cases Nat.le_total k (2 ^ (n + 1)) with
    | inl hk1 => exact ⟨k, hk1, Real.close_congr (Real.eqv_refl _) ha hc⟩
    | inr hk2 =>
      -- `a ≥ 1/2 ≥ x`: take `2ⁿ⁺¹`
      have hp : Real.Eqv (Real.ofRat (SFrac.dyad (zofNat (2 ^ (n + 1))) (n + 2))) (Real.ofRat halfQ) :=
        (Real.ofRat_eqv_iff _ _).2 (dyad_half n)
      have hpa : Real.Le (Real.ofRat (SFrac.dyad (zofNat (2 ^ (n + 1))) (n + 2))) (Real.ofRat (Real.apx x n)) :=
        Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm ha) ((Real.le_ofRat_iff _ _).2
          (dyad_le_of_zle (show 2 ^ (n + 1) + 0 ≤ k + 0 from hk2)))
      refine ⟨2 ^ (n + 1), Nat.le_refl _, ?_, ?_⟩
      · exact sub_le_of_le_of_nonneg (Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm hp) h1) hd0
      · exact Real.le_trans' (Real.add_le_add' hpa (Real.le_refl' _)) hc.2

/-- **The sine is nonnegative on the half turn**: `Im e(x) ≥ 0` for `x ∈ [0, 1/2]`. -/
theorem im_nonneg {x : Real} (h0 : Real.Le Real.zero x) (h1 : Real.Le x (Real.ofRat halfQ)) :
    Real.NonNeg (cexpR x).im :=
  (Real.le_zero_iff_nonNeg _).1 (le_of_forall_le_add_mul 8 (Real.le_refl' _) fun n =>
    let ⟨k, hk, hc⟩ := exists_dyad_half h0 h1 n
    let d := Real.ofRat (SFrac.dyad (zofNat k) (n + 2))
    -- `Im e(d) ≥ 0` (module 50)
    have hd : Real.NonNeg (cexpR d).im :=
      Real.nonNeg_congr (Real.eqv_symm (Cpx.eqv_trans (cexpR_dyad (zofNat k) n) (cexpW_ofNat k (n + 2))).2)
        (upper_of_quarter (quarter_all n) k hk)
    -- `|e(x) − e(d)| ≤ 2π/2ⁿ ≤ 8/2ⁿ`
    have hl : Real.Le (absC (Cpx.add (cexpR x) (Cpx.neg (cexpR d))))
        (Real.mul (Real.natR 8) (Real.ofRat (SFrac.dyadic n))) :=
      Real.le_trans' (absC_cexpR_sub_le (Real.distLe_of_close hc))
        (Real.le_congr' (Real.mul_comm _ _) (Real.mul_comm _ _)
          (Real.mul_le_mul_of_nonNeg_left twoPi_le_natR (Real.nonNeg_ofRat (SFrac.dyadic_nonneg n))))
    have hi := Real.le_trans' (neg_im_le_absC (Cpx.add (cexpR x) (Cpx.neg (cexpR d)))) hl
    Real.nonNeg_congr (Ring.eqv_of_check Real.cring
        (Ring.env Real.cring [(cexpR x).im, (cexpR d).im, Real.mul (Real.natR 8) (Real.ofRat (SFrac.dyadic n))])
        (Ring.v 2 + -(-(Ring.v 0 + -Ring.v 1)) + Ring.v 1) (Ring.v 0 + Ring.v 2 + -0) rfl)
      (Real.nonNeg_add hi hd))


/-! ## Strict decrease -/

/-- `e(−h)` is the conjugate of `e(h)`. -/
theorem cexpR_neg_conj (h : Real) : Cpx.Eqv (cexpR (Real.neg h)) (conj (cexpR h)) :=
  let u := cexpR h
  let v := cexpR (Real.neg h)
  have hvu : Cpx.Eqv (Cpx.mul v u) Cpx.one :=
    Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _)) (Cpx.eqv_trans (cexpR_congr
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h]) (-Ring.v 0 + Ring.v 0) 0 rfl)) cexpR_zero)
  have huc : Cpx.Eqv (Cpx.mul u (conj u)) Cpx.one :=
    Cpx.eqv_trans (Cpx.mul_comm _ _) (conj_mul_self_eqv_one (cexpR_onCircle h))
  Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one v)) (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl v)
    (Cpx.eqv_symm huc)) (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc _ _ _))
      (Cpx.eqv_trans (Cpx.mul_congr hvu (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _))))

/-- `|e(1 − x) − 1| = |e(x) − 1|`. -/
theorem chord_symm (x : Real) :
    Real.Eqv (absC (sub1 (cexpR (Real.add Real.one (Real.neg x))))) (absC (sub1 (cexpR x))) :=
  have e1 : Cpx.Eqv (cexpR (Real.add Real.one (Real.neg x))) (conj (cexpR x)) :=
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr cexpR_one (cexpR_neg_conj x))
      (Ring.CRing.one_mul Cpx.cring _))
  let w := cexpR x
  have e2 : Cpx.Eqv (sub1 (conj w)) (conj (sub1 w)) :=
    ⟨Real.eqv_refl _, Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.im])
      (-Ring.v 0 + -0) (-(Ring.v 0 + -0)) rfl⟩
  Real.eqv_trans (absC_congr (Cpx.add_congr e1 (Cpx.eqv_refl _)))
    (Real.eqv_trans (absC_congr e2) (absC_conj _))

theorem pos_ofRat_of_lt {t : SFrac} (h : SFrac.lt SFrac.zero t) : Real.Pos (Real.ofRat t) :=
  (Real.pos_iff_lt _).2 ((Real.lt_ofRat_iff _ _).2 h)

/-- **The sine is positive on the open half turn** (at rationals). -/
theorem im_pos {t : SFrac} (h0 : SFrac.lt SFrac.zero t) (h1 : SFrac.lt t halfQ) :
    Real.Pos (cexpR (Real.ofRat t)).im := by
  have hnn : Real.NonNeg (cexpR (Real.ofRat t)).im :=
    im_nonneg ((Real.le_ofRat_iff _ _).2 (SFrac.le_of_lt h0)) ((Real.le_ofRat_iff _ _).2 (SFrac.le_of_lt h1))
  have e2 : Real.Eqv (Real.ofRat (SFrac.add t t)) (Real.add (Real.ofRat t) (Real.ofRat t)) := Real.ofRat_add t t
  have hchord : Real.Pos (absC (sub1 (cexpR (Real.ofRat (SFrac.add t t))))) := by
    cases SFrac.decLe (SFrac.add t t) (c7 80) with
    | isTrue h => exact chord_pos_of (SFrac.lt_of_lt_of_le h0 (SFrac.le_of_lt (SFrac.lt_add_of_pos t h0))) h
    | isFalse h =>
      -- `2t > 5/8`: use `1 − 2t ∈ (0, 3/8)`
      have htt : SFrac.lt (SFrac.add t t) SFrac.one :=
        SFrac.lt_congr (SFrac.eqv_refl _) (rfl : SFrac.Eqv (SFrac.add halfQ halfQ) SFrac.one)
          (SFrac.lt_of_lt_of_le (SFrac.add_lt_add_right t h1) (SFrac.le_of_lt (SFrac.add_lt_add_left halfQ h1)))
      have hu0 : SFrac.lt SFrac.zero (SFrac.add SFrac.one (SFrac.neg (SFrac.add t t))) := SFrac.sub_pos_of_lt htt
      have hu1 : SFrac.le (SFrac.add SFrac.one (SFrac.neg (SFrac.add t t))) (c7 80) :=
        (Real.le_ofRat_iff _ _).1 (Real.le_trans' (Real.le_congr'
          (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (ofRat_neg _)) (Real.eqv_symm (Real.ofRat_add _ _)))
          (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (ofRat_neg _)) (Real.eqv_symm (Real.ofRat_add _ _)))
          (Real.add_le_add' (Real.le_refl' (Real.ofRat SFrac.one))
            (neg_le_neg' ((Real.le_ofRat_iff _ _).2 (SFrac.le_of_lt h)))))
          ((Real.le_ofRat_iff _ _).2 (Nat.le_of_ble_eq_true rfl)))
      have hp := chord_pos_of hu0 hu1
      exact Real.pos_congr (Real.eqv_trans (absC_congr (Cpx.add_congr (cexpR_congr
          (Real.eqv_trans (Real.ofRat_add _ _) (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm (ofRat_neg _)))))
          (Cpx.eqv_refl _))) (chord_symm _)) hp
  exact pos_of_mul_self_pos (pos_im_sq_of (Real.pos_congr (absC_congr (Cpx.add_congr (cexpR_congr e2)
    (Cpx.eqv_refl _))) hchord)) hnn

/-- The algebra of the difference, over abstract complex numbers. -/
theorem re_diff_aux (M H : Cpx) :
    Real.Eqv (Real.add (Cpx.mul M (conj H)).re (Real.neg (Cpx.mul M H).re))
      (Real.add (Real.mul M.im H.im) (Real.mul M.im H.im)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [M.re, M.im, H.re, H.im])
    (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * -Ring.v 3) + -(Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)))
    (Ring.v 1 * Ring.v 3 + Ring.v 1 * Ring.v 3) rfl

/-- The midpoint facts over abstract reals: with `F + F = 1`, `0 ≤ Q < R ≤ F`, both `(Q + R)F` and
`(R − Q)F` lie strictly between `0` and `F`. -/
theorem half_facts {Q R F : Real} (hF : Real.Eqv (Real.add F F) Real.one) (hFp : Real.Pos F)
    (hq0 : Real.NonNeg Q) (hR : Real.Pos (Real.add R (Real.neg Q))) (hr0 : Real.NonNeg (Real.add F (Real.neg R))) :
    Real.Pos (Real.mul (Real.add Q R) F) ∧
    Real.Pos (Real.add F (Real.neg (Real.mul (Real.add Q R) F))) ∧
    Real.Pos (Real.mul (Real.add R (Real.neg Q)) F) ∧
    Real.Pos (Real.add F (Real.neg (Real.mul (Real.add R (Real.neg Q)) F))) := by
  have hF1 : Real.Eqv F (Real.mul F (Real.add F F)) :=
    Real.eqv_symm (Real.eqv_trans (Real.mul_congr (Real.eqv_refl F) hF) (Real.mul_one F))
  have e1 : Real.Eqv (Real.add (Real.add R (Real.neg Q)) (Real.add Q Q)) (Real.add Q R) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q, R])
      (Ring.v 1 + -Ring.v 0 + (Ring.v 0 + Ring.v 0)) (Ring.v 0 + Ring.v 1) rfl
  have e2 : Real.Eqv (Real.mul F (Real.add (Real.add R (Real.neg Q)) (Real.add (Real.add F (Real.neg R)) (Real.add F (Real.neg R)))))
      (Real.add (Real.mul F (Real.add F F)) (Real.neg (Real.mul (Real.add Q R) F))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q, R, F])
      (Ring.v 2 * (Ring.v 1 + -Ring.v 0 + (Ring.v 2 + -Ring.v 1 + (Ring.v 2 + -Ring.v 1))))
      (Ring.v 2 * (Ring.v 2 + Ring.v 2) + -((Ring.v 0 + Ring.v 1) * Ring.v 2)) rfl
  have e3 : Real.Eqv (Real.mul F (Real.add F (Real.add (Real.add F (Real.neg R)) Q)))
      (Real.add (Real.mul F (Real.add F F)) (Real.neg (Real.mul (Real.add R (Real.neg Q)) F))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q, R, F])
      (Ring.v 2 * (Ring.v 2 + (Ring.v 2 + -Ring.v 1 + Ring.v 0)))
      (Ring.v 2 * (Ring.v 2 + Ring.v 2) + -((Ring.v 1 + -Ring.v 0) * Ring.v 2)) rfl
  refine ⟨Real.pos_mul (Real.pos_congr e1 (Real.pos_add_nonneg hR (Real.nonNeg_add hq0 hq0))) hFp,
    Real.pos_congr (Real.eqv_trans e2 (Real.add_congr (Real.eqv_symm hF1) (Real.eqv_refl _)))
      (Real.pos_mul hFp (Real.pos_add_nonneg hR (Real.nonNeg_add hr0 hr0))),
    Real.pos_mul hR hFp,
    Real.pos_congr (Real.eqv_trans e3 (Real.add_congr (Real.eqv_symm hF1) (Real.eqv_refl _)))
      (Real.pos_mul hFp (Real.pos_add_nonneg hFp (Real.nonNeg_add hr0 hq0)))⟩

/-- **The shadow strictly decreases on the half turn**: for rationals `0 ≤ q < r ≤ 1/2`,
`Re e(r) < Re e(q)`. -/
theorem re_lt_re {q r : SFrac} (hq : SFrac.le SFrac.zero q) (hqr : SFrac.lt q r) (hr : SFrac.le r halfQ) :
    Real.Lt (cexpR (Real.ofRat r)).re (cexpR (Real.ofRat q)).re := by
  let m := SFrac.mul (SFrac.add q r) halfQ
  let h := SFrac.mul (SFrac.add r (SFrac.neg q)) halfQ
  have hh : SFrac.Eqv (SFrac.add halfQ halfQ) SFrac.one := rfl
  have eq_q : SFrac.Eqv q (SFrac.add m (SFrac.neg h)) :=
    SFrac.eqv_symm (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, r, halfQ])
        ((Ring.v 0 + Ring.v 1) * Ring.v 2 + -((Ring.v 1 + -Ring.v 0) * Ring.v 2)) (Ring.v 0 * (Ring.v 2 + Ring.v 2)) rfl)
      (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl q) hh) (SFrac.mul_one q)))
  have eq_r : SFrac.Eqv r (SFrac.add m h) :=
    SFrac.eqv_symm (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, r, halfQ])
        ((Ring.v 0 + Ring.v 1) * Ring.v 2 + (Ring.v 1 + -Ring.v 0) * Ring.v 2) (Ring.v 1 * (Ring.v 2 + Ring.v 2)) rfl)
      (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl r) hh) (SFrac.mul_one r)))
  let M := cexpR (Real.ofRat m)
  let H := cexpR (Real.ofRat h)
  have hq' : Cpx.Eqv (cexpR (Real.ofRat q)) (Cpx.mul M (conj H)) :=
    Cpx.eqv_trans (cexpR_congr (Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 eq_q)
      (Real.eqv_trans (Real.ofRat_add _ _) (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm (ofRat_neg _))))))
      (Cpx.eqv_trans (cexpR_add _ _) (Cpx.mul_congr (Cpx.eqv_refl _) (cexpR_neg_conj _)))
  have hr' : Cpx.Eqv (cexpR (Real.ofRat r)) (Cpx.mul M H) :=
    Cpx.eqv_trans (cexpR_congr (Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 eq_r) (Real.ofRat_add _ _)))
      (cexpR_add _ _)
  -- the rational facts `0 < m < 1/2`, `0 < h < 1/2`, by the reals
  have hhalf : Real.Pos (Real.ofRat halfQ) := pos_ofRat_of_lt (fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h))
  have hR : Real.Pos (Real.add (Real.ofRat r) (Real.neg (Real.ofRat q))) := (Real.lt_ofRat_iff _ _).2 hqr
  have hq0 : Real.NonNeg (Real.ofRat q) := Real.nonNeg_ofRat hq
  have hr0 : Real.NonNeg (Real.add (Real.ofRat halfQ) (Real.neg (Real.ofRat r))) := (Real.le_ofRat_iff _ _).2 hr
  let Q := Real.ofRat q
  let R := Real.ofRat r
  let F := Real.ofRat halfQ
  have mrel : Real.Eqv (Real.ofRat m) (Real.mul (Real.add Q R) F) :=
    Real.eqv_trans (Real.ofRat_mul _ _) (Real.mul_congr (Real.ofRat_add _ _) (Real.eqv_refl _))
  have hrel : Real.Eqv (Real.ofRat h) (Real.mul (Real.add R (Real.neg Q)) F) :=
    Real.eqv_trans (Real.ofRat_mul _ _) (Real.mul_congr (Real.eqv_trans (Real.ofRat_add _ _)
      (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm (ofRat_neg _)))) (Real.eqv_refl _))
  have hf := half_facts (Q := Q) (R := R) (F := F)
    (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 hh)) hhalf hq0 hR hr0
  have hm0 : SFrac.lt SFrac.zero m :=
    (Real.lt_ofRat_iff _ _).1 ((Real.pos_iff_lt _).1 (Real.pos_congr (Real.eqv_symm mrel) hf.1))
  have hm1 : SFrac.lt m halfQ :=
    (Real.lt_ofRat_iff _ _).1 (Real.pos_congr (Real.add_congr (Real.eqv_refl _)
      (Real.neg_congr (Real.eqv_symm mrel))) hf.2.1)
  have hh0 : SFrac.lt SFrac.zero h :=
    (Real.lt_ofRat_iff _ _).1 ((Real.pos_iff_lt _).1 (Real.pos_congr (Real.eqv_symm hrel) hf.2.2.1))
  have hh1 : SFrac.lt h halfQ :=
    (Real.lt_ofRat_iff _ _).1 (Real.pos_congr (Real.add_congr (Real.eqv_refl _)
      (Real.neg_congr (Real.eqv_symm hrel))) hf.2.2.2)
  have hpos : Real.Pos (Real.add (Real.mul M.im H.im) (Real.mul M.im H.im)) :=
    Real.pos_add (Real.pos_mul (im_pos hm0 hm1) (im_pos hh0 hh1)) (Real.pos_mul (im_pos hm0 hm1) (im_pos hh0 hh1))
  exact Real.pos_congr (Real.eqv_symm (Real.eqv_trans (Real.add_congr hq'.1 (Real.neg_congr hr'.1))
    (re_diff_aux M H))) hpos

end Circle

end Geometry
