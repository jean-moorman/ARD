import Geometry.«52_TheHalfTurnPassesOnceFromUnityToTheExchange»

/-!
# 53 — A self-relating line is the phase circle

(Title from the author's outline. Completes stage 2: the line modulo its integers is the
circle.) No axioms.

* **The angle of a point as a decided cut** (`Circle.angleDCut`, `Circle.angle`): for `w` on the
  circle, a rational `q` lies below the angle when `q < 0`, or `0 ≤ q ≤ 1/2` and `Re w < Re e(q)`;
  above when `q > 1/2`, or `0 ≤ q ≤ 1/2` and `Re e(q) < Re w`. Locatedness is decided by rational
  comparison and approximate splitting, using module 52's strict decrease.
* **The angle lies in `[0, 1/2]`**, `e(angle w)` has the real part of `w`
  (`Circle.re_cexpR_angle`), and when `Im w ≥ 0`, `e(angle w) = w` (`Circle.cexpR_angle`).
* **Onto** (`Circle.cexpR_onto`): every point of the circle is `e(θ)`: four overlapping cases
  (approximate splitting on the real and imaginary parts), each rotated into the upper half by
  `e(±1/8)` or `e(±3/8)`.
* **The phase circle** (`Circle.phase_circle`): `e : ℝ → S¹` is a homomorphism onto the circle
  whose fibres are the cosets of the integers: `ℝ/ℤ ≅ S¹`, as a bijective homomorphism (onto as an
  existence; no inverse map is constructed).
* **The phase circle carries the weld to the exchange** (wording approved by the author
  2026-12-22): `½` is the only fixed point of exchanging the two ends of a turn, `θ ↦ 1 − θ`
  (`Circle.oneSub_fixed_iff`); `e(½) = −1` (`Circle.cexpR_halfR`), the half turn, an involution
  (`Circle.halfTurn_halfTurn`) with no fixed point on the circle (`Circle.halfTurn_no_fixed`), whose
  only square roots are the quarter turns `e(±¼) = ±i` (`Circle.mul_self_eqv_cexpR_halfR_iff`,
  `Circle.rotation_sqrt_halfTurn_iff`); together `Circle.weld_to_exchange`.
* **The phase circle is a line with its carries identified** (`RVec.circle_from_line`, `RVec.wrap_iff`): for a line of any real
  affine space whose step is not degenerate (`RVec.Step`), two of its points go to the same point of the circle exactly when whole
  carries of module 51 lead from one to the other.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Circle

/-! ## Helpers -/

/-- The shadow `Re e(q)` at a rational. -/
def eR (q : SFrac) : Real := (cexpR (Real.ofRat q)).re

theorem eR_def (q : SFrac) : eR q = (cexpR (Real.ofRat q)).re := rfl

theorem eR_congr {p q : SFrac} (h : SFrac.Eqv p q) : Real.Eqv (eR p) (eR q) :=
  (cexpR_congr ((Real.ofRat_eqv_iff _ _).2 h)).1

theorem re_le_one {w : Cpx} (hw : Quat.OnCircle w) : Real.Le w.re Real.one :=
  Real.le_congr' (Real.eqv_refl _) (absC_of_onCircle hw) (re_le_absC w)

theorem neg_one_le_re {w : Cpx} (hw : Quat.OnCircle w) : Real.Le (Real.neg Real.one) w.re :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re])
    (1 + -(-Ring.v 0)) (Ring.v 0 + -(-1)) rfl)
    (Real.le_congr' (Real.eqv_refl _) (absC_of_onCircle hw) (neg_re_le_absC w))

theorem eR_zero : Real.Eqv (eR SFrac.zero) Real.one := cexpR_zero.1

theorem eR_half : Real.Eqv (eR halfQ) (Real.neg Real.one) :=
  (Cpx.eqv_trans (cexpR_congr ((Real.ofRat_eqv_iff _ _).2 (rfl : SFrac.Eqv halfQ (SFrac.dyad (zofNat 2) (0 + 2)))))
    (Cpx.eqv_trans (cexpR_dyad (zofNat 2) 0) (Cpx.eqv_trans (cexpW_ofNat 2 2)
      (Cpx.eqv_trans (Cpx.mul_congr (Ring.CRing.one_mul Cpx.cring _) (Cpx.eqv_refl _)) (rot_succ_mul_self 1))))).1

/-- The shadow moves by at most `8e` when the angle moves by `e`. -/
theorem re_lip {x y : Real} {e : SFrac} (he : SFrac.le SFrac.zero e) (h : Real.Close x y e) :
    Real.Le (Real.add (cexpR x).re (Real.neg (cexpR y).re)) (Real.mul (Real.natR 8) (Real.ofRat e)) :=
  Real.le_trans' (re_le_absC (Cpx.add (cexpR x) (Cpx.neg (cexpR y))))
    (Real.le_trans' (absC_cexpR_sub_le (Real.distLe_of_close h))
      (Real.le_congr' (Real.mul_comm _ _) (Real.mul_comm _ _)
        (Real.mul_le_mul_of_nonNeg_left twoPi_le_natR (Real.nonNeg_ofRat he))))

/-- `8/2^{K}` is at most `1/2^{k₁}` when `k₁ + 3 ≤ K`. -/
theorem eight_dyadic_le {k1 K : Nat} (h : k1 + 3 ≤ K) :
    Real.Le (Real.mul (Real.natR 8) (Real.ofRat (SFrac.dyadic K))) (Real.ofRat (SFrac.dyadic k1)) :=
  Real.le_trans' (Real.mul_le_mul_of_nonNeg_left ((Real.le_ofRat_iff _ _).2 (SFrac.dyadic_anti h))
      (Real.natR_nonneg 8))
    (Real.le_of_eqv (Real.eqv_trans (Real.mul_congr natR_eight (Real.eqv_refl _)) (eight_dyadic_three' k1)))

/-- Midpoints, over abstract reals with `F + F = 1`. -/
theorem mid_facts {A B F : Real} (hF : Real.Eqv (Real.add F F) Real.one) (hFp : Real.Pos F)
    (h : Real.Pos (Real.add B (Real.neg A))) :
    Real.Pos (Real.add (Real.mul (Real.add A B) F) (Real.neg A)) ∧
    Real.Pos (Real.add B (Real.neg (Real.mul (Real.add A B) F))) :=
  have e1 : Real.Eqv (Real.mul (Real.add B (Real.neg A)) F)
      (Real.add (Real.mul (Real.add A B) F) (Real.neg (Real.mul A (Real.add F F)))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, B, F])
      ((Ring.v 1 + -Ring.v 0) * Ring.v 2) ((Ring.v 0 + Ring.v 1) * Ring.v 2 + -(Ring.v 0 * (Ring.v 2 + Ring.v 2))) rfl
  have e2 : Real.Eqv (Real.mul (Real.add B (Real.neg A)) F)
      (Real.add (Real.mul B (Real.add F F)) (Real.neg (Real.mul (Real.add A B) F))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, B, F])
      ((Ring.v 1 + -Ring.v 0) * Ring.v 2) (Ring.v 1 * (Ring.v 2 + Ring.v 2) + -((Ring.v 0 + Ring.v 1) * Ring.v 2)) rfl
  have hA : Real.Eqv (Real.mul A (Real.add F F)) A := Real.eqv_trans (Real.mul_congr (Real.eqv_refl A) hF) (Real.mul_one A)
  have hB : Real.Eqv (Real.mul B (Real.add F F)) B := Real.eqv_trans (Real.mul_congr (Real.eqv_refl B) hF) (Real.mul_one B)
  ⟨Real.pos_congr (Real.eqv_trans e1 (Real.add_congr (Real.eqv_refl _) (Real.neg_congr hA))) (Real.pos_mul h hFp),
   Real.pos_congr (Real.eqv_trans e2 (Real.add_congr hB (Real.eqv_refl _))) (Real.pos_mul h hFp)⟩

theorem halfQ_add : Real.Eqv (Real.add (Real.ofRat halfQ) (Real.ofRat halfQ)) Real.one :=
  Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 rfl)

theorem halfQ_pos : Real.Pos (Real.ofRat halfQ) :=
  pos_ofRat_of_lt fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)

/-- The rational midpoint `(a + b)/2` lies strictly between `a < b`. -/
theorem mid_lt {a b : SFrac} (h : SFrac.lt a b) :
    SFrac.lt a (SFrac.mul (SFrac.add a b) halfQ) ∧ SFrac.lt (SFrac.mul (SFrac.add a b) halfQ) b :=
  have hm : Real.Eqv (Real.ofRat (SFrac.mul (SFrac.add a b) halfQ))
      (Real.mul (Real.add (Real.ofRat a) (Real.ofRat b)) (Real.ofRat halfQ)) :=
    Real.eqv_trans (Real.ofRat_mul _ _) (Real.mul_congr (Real.ofRat_add _ _) (Real.eqv_refl _))
  have hf := mid_facts halfQ_add halfQ_pos ((Real.lt_ofRat_iff _ _).2 h)
  ⟨(Real.lt_ofRat_iff _ _).1 (Real.pos_congr (Real.add_congr (Real.eqv_symm hm) (Real.eqv_refl _)) hf.1),
   (Real.lt_ofRat_iff _ _).1 (Real.pos_congr (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (Real.eqv_symm hm))) hf.2)⟩

/-- `q` and `q + δ` are within `δ`. -/
theorem close_add_dyadic (q δ : SFrac) (hδ : SFrac.le SFrac.zero δ) :
    Real.Close (Real.ofRat q) (Real.ofRat (SFrac.add q δ)) δ :=
  have e : Real.Eqv (Real.ofRat (SFrac.add q δ)) (Real.add (Real.ofRat q) (Real.ofRat δ)) := Real.ofRat_add _ _
  have hD := Real.nonNeg_ofRat hδ
  ⟨Real.nonNeg_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat q, Real.ofRat δ])
      (Ring.v 1 + Ring.v 1) (Ring.v 1 + -(Ring.v 0 + -(Ring.v 0 + Ring.v 1))) rfl)
      (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (Real.add_congr (Real.eqv_refl _)
        (Real.neg_congr (Real.eqv_symm e)))))) (Real.nonNeg_add hD hD),
   Real.nonNeg_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat q, Real.ofRat δ])
      0 (Ring.v 1 + -(Ring.v 0 + Ring.v 1 + -Ring.v 0)) rfl)
      (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (Real.add_congr (Real.eqv_symm e) (Real.eqv_refl _)))))
      Real.nonNeg_zero⟩

/-! ## The angle cut -/

variable (w : Cpx)

/-- `q` lies below the angle of `w`. -/
def angleLower (q : SFrac) : Prop :=
  SFrac.lt q SFrac.zero ∨ (SFrac.le SFrac.zero q ∧ SFrac.le q halfQ ∧ Real.Lt w.re (eR q))

/-- `q` lies above the angle of `w`. -/
def angleUpper (q : SFrac) : Prop :=
  SFrac.lt halfQ q ∨ (SFrac.le SFrac.zero q ∧ SFrac.le q halfQ ∧ Real.Lt (eR q) w.re)

theorem angleLower_def (q : SFrac) : angleLower w q =
    (SFrac.lt q SFrac.zero ∨ (SFrac.le SFrac.zero q ∧ SFrac.le q halfQ ∧ Real.Lt w.re (eR q))) := rfl
theorem angleUpper_def (q : SFrac) : angleUpper w q =
    (SFrac.lt halfQ q ∨ (SFrac.le SFrac.zero q ∧ SFrac.le q halfQ ∧ Real.Lt (eR q) w.re)) := rfl

theorem angleLower_congr {p q : SFrac} (h : SFrac.Eqv p q) (hp : angleLower w p) : angleLower w q :=
  hp.elim (fun h1 => Or.inl (SFrac.lt_congr h (SFrac.eqv_refl _) h1))
    (fun ⟨a, b, c⟩ => Or.inr ⟨SFrac.le_congr (SFrac.eqv_refl _) h a, SFrac.le_congr h (SFrac.eqv_refl _) b,
      Real.lt_congr' (Real.eqv_refl _) (eR_congr h) c⟩)

theorem angleUpper_congr {p q : SFrac} (h : SFrac.Eqv p q) (hp : angleUpper w p) : angleUpper w q :=
  hp.elim (fun h1 => Or.inl (SFrac.lt_congr (SFrac.eqv_refl _) h h1))
    (fun ⟨a, b, c⟩ => Or.inr ⟨SFrac.le_congr (SFrac.eqv_refl _) h a, SFrac.le_congr h (SFrac.eqv_refl _) b,
      Real.lt_congr' (eR_congr h) (Real.eqv_refl _) c⟩)


theorem angle_disjoint (q : SFrac) (hl : angleLower w q) (hu : angleUpper w q) : False :=
  hl.elim
    (fun h1 => hu.elim
      (fun h2 => (SFrac.lt_of_lt_of_le h2 (SFrac.le_of_lt h1)) (Nat.le_of_ble_eq_true rfl))
      (fun ⟨a, _, _⟩ => h1 a))
    (fun ⟨_, b, c⟩ => hu.elim (fun h2 => h2 b) (fun ⟨_, _, d⟩ => Real.lt_irrefl' _ (Real.lt_trans' c d)))

/-- Combining a positive gap with two bounds, over abstract reals. -/
theorem pos_combine {A W D E B : Real} (h1 : Real.Pos (Real.add (Real.add A (Real.neg W)) (Real.neg D)))
    (h2 : Real.NonNeg (Real.add D (Real.neg E))) (h3 : Real.NonNeg (Real.add E (Real.neg (Real.add A (Real.neg B))))) :
    Real.Pos (Real.add B (Real.neg W)) :=
  Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, W, D, E, B])
    (Ring.v 0 + -Ring.v 1 + -Ring.v 2 + (Ring.v 2 + -Ring.v 3) + (Ring.v 3 + -(Ring.v 0 + -Ring.v 4)))
    (Ring.v 4 + -Ring.v 1) rfl) (Real.pos_add_nonneg (Real.pos_add_nonneg h1 h2) h3)

/-- Upward: a lower rational has a larger lower rational. -/
theorem angleLower_up (hw : Quat.OnCircle w) (q : SFrac) (hq : angleLower w q) :
    ∃ r, SFrac.lt q r ∧ angleLower w r := by
  cases hq with
  | inl h1 => exact ⟨_, (mid_lt h1).1, Or.inl (mid_lt h1).2⟩
  | inr h =>
    obtain ⟨h0, hh, hlt⟩ := h
    have hqh : SFrac.lt q halfQ := (SFrac.lt_or_le q halfQ).elim id fun hle =>
      absurd (Real.lt_congr' (Real.eqv_refl _) (Real.eqv_trans (eR_congr (SFrac.le_antisymm hh hle)) eR_half) hlt)
        (Real.not_lt_of_le (neg_one_le_re hw))
    obtain ⟨k1, hk1⟩ := Real.exists_dyadic_lt_of_pos hlt
    have hk2 := SFrac.dyadic_le (SFrac.sub_pos_of_lt hqh)
    let K := k1 + 3 + (SFrac.add halfQ (SFrac.neg q)).den
    have hδ : SFrac.lt q (SFrac.add q (SFrac.dyadic K)) := SFrac.lt_add_of_pos q (SFrac.dyadic_pos K)
    refine ⟨SFrac.add q (SFrac.dyadic K), hδ, Or.inr ⟨SFrac.le_trans h0 (SFrac.le_of_lt hδ), ?_, ?_⟩⟩
    · exact SFrac.le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, halfQ])
        (Ring.v 0 + (Ring.v 1 + -Ring.v 0)) (Ring.v 1) rfl)
        (SFrac.add_le_add_left q (SFrac.le_trans (SFrac.dyadic_anti (Nat.le_add_left _ (k1 + 3))) hk2))
    · exact pos_combine hk1 (eight_dyadic_le (Nat.le_add_right (k1 + 3) _))
        (re_lip (SFrac.dyadic_nonneg K) (close_add_dyadic q _ (SFrac.dyadic_nonneg K)))

/-- Downward: an upper rational has a smaller upper rational. -/
theorem angleUpper_down (hw : Quat.OnCircle w) (q : SFrac) (hq : angleUpper w q) :
    ∃ r, SFrac.lt r q ∧ angleUpper w r := by
  cases hq with
  | inl h1 => exact ⟨_, (mid_lt h1).2, Or.inl (mid_lt h1).1⟩
  | inr h =>
    obtain ⟨h0, hh, hlt⟩ := h
    have hq0 : SFrac.lt SFrac.zero q := (SFrac.lt_or_le SFrac.zero q).elim id fun hle =>
      absurd (Real.lt_congr' (Real.eqv_trans (eR_congr (SFrac.le_antisymm hle h0)) eR_zero) (Real.eqv_refl _) hlt)
        (Real.not_lt_of_le (re_le_one hw))
    obtain ⟨k1, hk1⟩ := Real.exists_dyadic_lt_of_pos hlt
    have hk2 := SFrac.dyadic_le hq0
    let K := k1 + 3 + q.den
    let δ := SFrac.dyadic K
    have hdq : SFrac.le δ q := SFrac.le_trans (SFrac.dyadic_anti (Nat.le_add_left _ (k1 + 3))) hk2
    have hsc : SFrac.Eqv (SFrac.add (SFrac.add q (SFrac.neg δ)) δ) q := SFrac.sub_add_cancel q δ
    have hlt' : SFrac.lt (SFrac.add q (SFrac.neg δ)) q :=
      SFrac.lt_congr (SFrac.eqv_refl _) hsc (SFrac.lt_add_of_pos _ (SFrac.dyadic_pos K))
    refine ⟨SFrac.add q (SFrac.neg δ), hlt', Or.inr ⟨?_, SFrac.le_trans (SFrac.le_of_lt hlt') hh, ?_⟩⟩
    · exact SFrac.le_congr (SFrac.add_neg δ) (SFrac.eqv_refl _) (SFrac.add_le_add_right (SFrac.neg δ) hdq)
    · have hc := Real.close_congr (Real.eqv_refl _) ((Real.ofRat_eqv_iff _ _).2 hsc)
        (close_add_dyadic (SFrac.add q (SFrac.neg δ)) δ (SFrac.dyadic_nonneg K))
      exact pos_combine (A := Real.neg (eR q)) (B := Real.neg (eR (SFrac.add q (SFrac.neg δ))))
        (W := Real.neg w.re)
        (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [eR q, w.re, Real.ofRat (SFrac.dyadic k1)])
          (Ring.v 1 + -Ring.v 0 + -Ring.v 2) (-Ring.v 0 + -(-Ring.v 1) + -Ring.v 2) rfl) hk1)
        (eight_dyadic_le (Nat.le_add_right (k1 + 3) _))
        (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
          (Ring.env Real.cring [eR q, eR (SFrac.add q (SFrac.neg δ)), Real.mul (Real.natR 8) (Real.ofRat δ)])
          (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) (Ring.v 2 + -(-Ring.v 0 + -(-Ring.v 1))) rfl)
          (re_lip (SFrac.dyadic_nonneg K) hc))
        |> fun h => Real.pos_congr (Ring.eqv_of_check Real.cring
          (Ring.env Real.cring [eR (SFrac.add q (SFrac.neg δ)), w.re])
          (-Ring.v 0 + -(-Ring.v 1)) (Ring.v 1 + -Ring.v 0) rfl) h

theorem angleLower_of_lt {q r : SFrac} (hqr : SFrac.lt q r) (hr : angleLower w r) : angleLower w q :=
  hr.elim (fun h => Or.inl (SFrac.lt_of_lt_of_le hqr (SFrac.le_of_lt h)))
    (fun ⟨_, hrh, hwr⟩ => (SFrac.lt_or_le q SFrac.zero).elim Or.inl fun hq0 =>
      Or.inr ⟨hq0, SFrac.le_trans (SFrac.le_of_lt hqr) hrh, Real.lt_trans' hwr (re_lt_re hq0 hqr hrh)⟩)

theorem angleUpper_of_lt {q r : SFrac} (hrq : SFrac.lt r q) (hr : angleUpper w r) : angleUpper w q :=
  hr.elim (fun h => Or.inl (SFrac.lt_of_le_of_lt (SFrac.le_of_lt h) hrq))
    (fun ⟨h0r, _, hrw⟩ => (SFrac.lt_or_le halfQ q).elim Or.inl fun hqh =>
      Or.inr ⟨SFrac.le_trans h0r (SFrac.le_of_lt hrq), hqh, Real.lt_trans' (re_lt_re h0r hrq hqh) hrw⟩)

/-- Locatedness, decided as data. -/
def angleLocate (q r : SFrac) (h : SFrac.lt q r) : PSum (angleLower w q) (angleUpper w r) :=
  match SFrac.decLt q SFrac.zero with
  | isTrue h1 => PSum.inl (Or.inl h1)
  | isFalse h1 =>
    match SFrac.decLt halfQ r with
    | isTrue h2 => PSum.inr (Or.inl h2)
    | isFalse h2 =>
      have hq0 : SFrac.le SFrac.zero q := (SFrac.lt_or_le q SFrac.zero).resolve_left h1
      have hrh : SFrac.le r halfQ := (SFrac.lt_or_le halfQ r).resolve_left h2
      match Real.split (re_lt_re hq0 h hrh) w.re with
      | PSum.inl a => PSum.inr (Or.inr ⟨SFrac.le_trans hq0 (SFrac.le_of_lt h), hrh, a⟩)
      | PSum.inr c => PSum.inl (Or.inr ⟨hq0, SFrac.le_trans (SFrac.le_of_lt h) hrh, c⟩)

/-- **The angle of a point of the circle, as a decided cut.** -/
def angleDCut (hw : Quat.OnCircle w) : DecidedCut where
  lower := angleLower w
  upper := angleUpper w
  lower_congr := angleLower_congr w
  upper_congr := angleUpper_congr w
  lower_inhabited := ⟨SFrac.neg SFrac.one, Or.inl fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)⟩
  upper_inhabited := ⟨SFrac.one, Or.inl fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)⟩
  lower_rounded q := ⟨angleLower_up w hw q, fun ⟨_, hqr, hr⟩ => angleLower_of_lt w hqr hr⟩
  upper_rounded q := ⟨angleUpper_down w hw q, fun ⟨_, hrq, hr⟩ => angleUpper_of_lt w hrq hr⟩
  disjoint q := angle_disjoint w q
  located q r h :=
    match angleLocate w q r h with
    | PSum.inl a => Or.inl a
    | PSum.inr c => Or.inr c
  lo := SFrac.neg SFrac.one
  hi := SFrac.one
  lo_lower := Or.inl fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)
  hi_upper := Or.inl fun h => Bool.noConfusion (Nat.ble_eq_true_of_le h)
  locate := angleLocate w

/-- **The angle of `w`**, in turns: the angle in `[0, 1/2]` with the real part of `w`. It is an angle of `w`
itself when `Im w ≥ 0` (`cexpR_angle`). -/
def angle (hw : Quat.OnCircle w) : Real := (angleDCut w hw).toReal

theorem angle_def (hw : Quat.OnCircle w) : angle w hw = (angleDCut w hw).toReal := rfl

theorem lt_angle_iff (hw : Quat.OnCircle w) (q : SFrac) :
    Real.Lt (Real.ofRat q) (angle w hw) ↔ angleLower w q :=
  (Real.below_iff_lt _ q).symm.trans (DecidedCut.below_toReal_iff (c := angleDCut w hw) q)

theorem angle_lt_iff (hw : Quat.OnCircle w) (q : SFrac) :
    Real.Lt (angle w hw) (Real.ofRat q) ↔ angleUpper w q :=
  (Real.above_iff_lt _ q).symm.trans (DecidedCut.above_toReal_iff (c := angleDCut w hw) q)

theorem angle_nonneg (hw : Quat.OnCircle w) : Real.Le Real.zero (angle w hw) :=
  Real.le_of_not_lt fun h => ((angle_lt_iff w hw SFrac.zero).1 h).elim
    (fun h2 => h2 (Nat.le_of_ble_eq_true rfl))
    (fun ⟨_, _, c⟩ => Real.not_lt_of_le (re_le_one hw) (Real.lt_congr' eR_zero (Real.eqv_refl _) c))

theorem angle_le_half (hw : Quat.OnCircle w) : Real.Le (angle w hw) (Real.ofRat halfQ) :=
  Real.le_of_not_lt fun h => ((lt_angle_iff w hw halfQ).1 h).elim
    (fun h2 => h2 (Nat.le_of_ble_eq_true rfl))
    (fun ⟨_, _, c⟩ => Real.not_lt_of_le (neg_one_le_re hw) (Real.lt_congr' (Real.eqv_refl _) eR_half c))


/-! ## `e(angle w) = w` -/

theorem sub_le_of_le_add' {a b e : Real} (h : Real.Le a (Real.add b e)) : Real.Le (Real.add a (Real.neg b)) e :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, e])
    (Ring.v 1 + Ring.v 2 + -Ring.v 0) (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) rfl) h

theorem sub_le_of_sub_le' {a b e : Real} (h : Real.Le (Real.add a (Real.neg e)) b) :
    Real.Le (Real.add a (Real.neg b)) e :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, e])
    (Ring.v 1 + -(Ring.v 0 + -Ring.v 2)) (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) rfl) h

theorem sub_le_trans {a c d E : Real} (h1 : Real.Le (Real.add a (Real.neg c)) E) (h2 : Real.Le c d) :
    Real.Le (Real.add a (Real.neg d)) E :=
  Real.le_trans' (Real.add_le_add' (Real.le_refl' a) (neg_le_neg' h2)) h1

theorem sub_le_of_le_left {a b c E : Real} (h1 : Real.Le (Real.add b (Real.neg c)) E) (h2 : Real.Le a b) :
    Real.Le (Real.add a (Real.neg c)) E :=
  Real.le_trans' (Real.add_le_add' h2 (Real.le_refl' _)) h1

/-- **`e(angle w)` has the real part of `w`.** -/
theorem re_cexpR_angle (hw : Quat.OnCircle w) : Real.Eqv (cexpR (angle w hw)).re w.re :=
  Real.eqv_of_close_mul 8 fun k => by
    let θ := angle w hw
    let dk := SFrac.dyadic k
    have hd0 : Real.Le Real.zero (Real.ofRat dk) := (Real.le_ofRat_iff _ _).2 (SFrac.dyadic_nonneg k)
    have hE : Real.Eqv (Real.mul (Real.natR 8) (Real.ofRat dk)) (Real.ofRat (SFrac.mul (SFrac.ofNat 8) dk)) :=
      Real.eqv_symm (Real.ofRat_mul _ _)
    have hup := Real.lt_ofRat_up θ k
    have hdn := Real.ofRat_down_lt θ k
    have hU := (angle_lt_iff w hw _).1 hup.1
    have hL := (lt_angle_iff w hw _).1 hdn.1
    refine ⟨Real.le_congr' (Real.eqv_refl _) hE ?_, Real.le_congr' (Real.eqv_refl _) hE ?_⟩
    · cases hU with
      | inl h =>
        have hc : Real.Close θ (Real.ofRat halfQ) dk :=
          ⟨sub_le_of_le_of_nonneg (angle_le_half w hw) hd0,
           Real.le_trans' (Real.add_le_add' (Real.le_of_lt' ((Real.lt_ofRat_iff _ _).2 h)) (Real.le_refl' _))
             (sub_le_of_le_add' hup.2)⟩
        exact sub_le_trans (re_lip (SFrac.dyadic_nonneg k) hc)
          (Real.le_congr' (Real.eqv_symm eR_half) (Real.eqv_refl _) (neg_one_le_re hw))
      | inr h =>
        obtain ⟨_, _, c⟩ := h
        have hc : Real.Close θ (Real.ofRat _) dk :=
          ⟨sub_le_of_le_of_nonneg (Real.le_of_lt' hup.1) hd0, sub_le_of_le_add' hup.2⟩
        exact sub_le_trans (re_lip (SFrac.dyadic_nonneg k) hc) (Real.le_of_lt' c)
    · cases hL with
      | inl h =>
        have hc : Real.Close (Real.ofRat SFrac.zero) θ dk :=
          ⟨sub_le_of_le_of_nonneg (angle_nonneg w hw) hd0,
           sub_le_of_sub_le' (Real.le_trans' hdn.2 (Real.le_of_lt' ((Real.lt_ofRat_iff _ _).2 h)))⟩
        exact sub_le_of_le_left (re_lip (SFrac.dyadic_nonneg k) hc)
          (Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm eR_zero) (re_le_one hw))
      | inr h =>
        obtain ⟨_, _, c⟩ := h
        have hc : Real.Close (Real.ofRat _) θ dk :=
          ⟨sub_le_of_le_of_nonneg (Real.le_of_lt' hdn.1) hd0, sub_le_of_sub_le' hdn.2⟩
        exact sub_le_of_le_left (re_lip (SFrac.dyadic_nonneg k) hc) (Real.le_of_lt' c)

/-- On the circle, equal real parts give equal squares of the imaginary parts. -/
theorem sq_eq_of_circle {u s v t : Real} (h1 : Real.Eqv (Real.add (Real.mul u u) (Real.mul s s)) Real.one)
    (h2 : Real.Eqv (Real.add (Real.mul v v) (Real.mul t t)) Real.one) (huv : Real.Eqv u v) :
    Real.Eqv (Real.mul s s) (Real.mul t t) :=
  have e1 : Real.Eqv (Real.mul s s) (Real.add (Real.add (Real.mul u u) (Real.mul s s)) (Real.neg (Real.mul u u))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [u, s]) (Ring.v 1 * Ring.v 1)
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + -(Ring.v 0 * Ring.v 0)) rfl
  have e2 : Real.Eqv (Real.add (Real.add (Real.mul v v) (Real.mul t t)) (Real.neg (Real.mul v v))) (Real.mul t t) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [v, t])
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + -(Ring.v 0 * Ring.v 0)) (Ring.v 1 * Ring.v 1) rfl
  Real.eqv_trans e1 (Real.eqv_trans (Real.add_congr (Real.eqv_trans h1 (Real.eqv_symm h2))
    (Real.neg_congr (Real.mul_congr huv huv))) e2)

/-- **The angle returns the point**: for `w` on the circle with `Im w ≥ 0`, `e(angle w) = w`. -/
theorem cexpR_angle (hw : Quat.OnCircle w) (him : Real.NonNeg w.im) : Cpx.Eqv (cexpR (angle w hw)) w :=
  have hre := re_cexpR_angle w hw
  ⟨hre, Real.eqv_of_mul_self_eqv (im_nonneg (angle_nonneg w hw) (angle_le_half w hw)) him
    (sq_eq_of_circle (cexpR_onCircle _) hw hre)⟩

/-! ## Onto -/

/-- Two coordinates above `−1/2` of a point of the circle have a nonnegative sum. -/
theorem sum_nonneg_of {x y : Real} (hc : Real.Eqv (Real.add (Real.mul x x) (Real.mul y y)) Real.one)
    (hx : Real.Lt (Real.neg (Real.ofRat halfQ)) x) (hy : Real.Lt (Real.neg (Real.ofRat halfQ)) y) :
    Real.NonNeg (Real.add x y) :=
  (Real.nonNeg_iff_not_pos_neg _).2 fun hneg => by
    let F := Real.ofRat halfQ
    have hx' : Real.Pos (Real.add x F) := Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, F])
      (Ring.v 0 + -(-Ring.v 1)) (Ring.v 0 + Ring.v 1) rfl) hx
    have hy' : Real.Pos (Real.add y F) := Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [y, F])
      (Ring.v 0 + -(-Ring.v 1)) (Ring.v 0 + Ring.v 1) rfl) hy
    have hA : Real.Pos (Real.add F (Real.neg x)) := Real.pos_congr (Ring.eqv_of_check Real.cring
      (Ring.env Real.cring [x, y, F]) (-(Ring.v 0 + Ring.v 1) + (Ring.v 1 + Ring.v 2)) (Ring.v 2 + -Ring.v 0) rfl)
      (Real.pos_add hneg hy')
    have hB : Real.Pos (Real.add F (Real.neg y)) := Real.pos_congr (Ring.eqv_of_check Real.cring
      (Ring.env Real.cring [x, y, F]) (-(Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 2)) (Ring.v 2 + -Ring.v 1) rfl)
      (Real.pos_add hneg hx')
    have hsum : Real.Pos (Real.add (Real.mul (Real.add F (Real.neg x)) (Real.add x F))
        (Real.mul (Real.add F (Real.neg y)) (Real.add y F))) :=
      Real.pos_add (Real.pos_mul hA hx') (Real.pos_mul hB hy')
    -- the sum is `F(F + F) − (x² + y²) = F − 1 = −F`
    have e1 : Real.Eqv (Real.add (Real.mul (Real.add F (Real.neg x)) (Real.add x F))
        (Real.mul (Real.add F (Real.neg y)) (Real.add y F)))
        (Real.add (Real.mul F (Real.add F F)) (Real.neg (Real.add (Real.mul x x) (Real.mul y y)))) :=
      Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, F])
        ((Ring.v 2 + -Ring.v 0) * (Ring.v 0 + Ring.v 2) + (Ring.v 2 + -Ring.v 1) * (Ring.v 1 + Ring.v 2))
        (Ring.v 2 * (Ring.v 2 + Ring.v 2) + -(Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)) rfl
    have e2 : Real.Eqv (Real.add (Real.mul F (Real.add F F)) (Real.neg (Real.add (Real.mul x x) (Real.mul y y))))
        (Real.add F (Real.neg (Real.add F F))) :=
      Real.add_congr (Real.eqv_trans (Real.mul_congr (Real.eqv_refl F) halfQ_add) (Real.mul_one F))
        (Real.neg_congr (Real.eqv_trans hc (Real.eqv_symm halfQ_add)))
    have hnegF : Real.Pos (Real.add F (Real.neg (Real.add F F))) := Real.pos_congr (Real.eqv_trans e1 e2) hsum
    exact Real.not_pos_zero (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [F])
      (Ring.v 0 + -(Ring.v 0 + Ring.v 0) + Ring.v 0) 0 rfl) (Real.pos_add hnegF halfQ_pos))

/-- From a rotation into the upper half to a preimage. -/
theorem onto_of_rot {z R : Cpx} {β : Real} (hz : Quat.OnCircle z) (hR : Cpx.Eqv (cexpR β) R)
    (him : Real.NonNeg (Cpx.mul z R).im) : ∃ θ, Cpx.Eqv (cexpR θ) z :=
  have hRc : Quat.OnCircle R := Real.eqv_trans (Real.eqv_symm (nsqC_congr hR)) (cexpR_onCircle β)
  have hwc : Quat.OnCircle (Cpx.mul z R) := onCircle_mul hz hRc
  -- `R e(−β) = e(β) e(−β) = 1`
  have hinv : Cpx.Eqv (Cpx.mul R (cexpR (Real.neg β))) Cpx.one :=
    Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_symm hR) (Cpx.eqv_refl _)) (Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _))
      (Cpx.eqv_trans (cexpR_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [β])
        (Ring.v 0 + -Ring.v 0) 0 rfl)) cexpR_zero))
  ⟨Real.add (angle _ hwc) (Real.neg β),
   Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr (cexpR_angle _ hwc him) (Cpx.eqv_refl _))
     (Cpx.eqv_trans (Cpx.mul_assoc _ _ _) (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl z) hinv) (Cpx.mul_one z))))⟩

/-- The rotation by `1/8` of a turn: `e(1/8) = t₃`. -/
theorem cexpR_eighth : Cpx.Eqv (cexpR (Real.ofRat (SFrac.dyad (zofNat 1) (1 + 2)))) (rot 3) :=
  Cpx.eqv_trans (cexpR_dyad (zofNat 1) 1) (Cpx.eqv_trans (cexpW_ofNat 1 3) (Ring.CRing.one_mul Cpx.cring _))

/-- The rotation by `1/4` of a turn: `e(1/4) = i`. -/
theorem cexpR_quarter : Cpx.Eqv (cexpR (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2)))) Cpx.i :=
  Cpx.eqv_trans (cexpR_dyad (zofNat 2) 1) (Cpx.eqv_trans (cexpW_ofNat 2 3)
    (Cpx.eqv_trans (Cpx.mul_congr (Ring.CRing.one_mul Cpx.cring _) (Cpx.eqv_refl _)) (rot_succ_mul_self 2)))

theorem rot3_re_im : Real.Eqv (rot 3).re (rot 3).im :=
  Real.sqrt_congr (Real.mul_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + 0) (1 + -0) rfl)
    (Real.eqv_refl _))

/-- `Im(z · R) = c (s₁ x + s₂ y)` for the four rotations, with `c = Im t₃ ≥ 0`. -/
theorem im_rot_aux {x y a b P : Real} (hab : Real.Eqv a b)
    (h : Real.Eqv P (Real.add (Real.mul x b) (Real.mul y a))) :
    Real.Eqv P (Real.mul b (Real.add x y)) :=
  Real.eqv_trans h (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl y) hab))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, b]) (Ring.v 0 * Ring.v 2 + Ring.v 1 * Ring.v 2)
      (Ring.v 2 * (Ring.v 0 + Ring.v 1)) rfl))

/-- **Onto**: every point of the circle is `e(θ)` for some angle `θ`. -/
theorem cexpR_onto {z : Cpx} (hz : Quat.OnCircle z) : ∃ θ, Cpx.Eqv (cexpR θ) z := by
  let F := Real.ofRat halfQ
  let x := z.re
  let y := z.im
  let a := (rot 3).re
  let b := (rot 3).im
  have hb : Real.NonNeg b := Real.sqrt_nonneg _
  have hab : Real.Eqv a b := rot3_re_im
  have hFF : Real.Lt (Real.neg F) F := Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [F])
    (Ring.v 0 + Ring.v 0) (Ring.v 0 + -(-Ring.v 0)) rfl) (Real.pos_add halfQ_pos halfQ_pos)
  have flip : ∀ {u : Real}, Real.Lt u F → Real.Lt (Real.neg F) (Real.neg u) := fun h =>
    Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [_, F]) (Ring.v 1 + -Ring.v 0)
      (-Ring.v 0 + -(-Ring.v 1)) rfl) h
  have hcirc : ∀ {u v : Real}, Real.Eqv (Real.add (Real.mul u u) (Real.mul v v)) Real.one →
      Real.Eqv (Real.add (Real.mul (Real.neg u) (Real.neg u)) (Real.mul v v)) Real.one ∧
      Real.Eqv (Real.add (Real.mul u u) (Real.mul (Real.neg v) (Real.neg v))) Real.one :=
    fun h => ⟨Real.eqv_trans (Real.add_congr (Ring.CRing.neg_mul_neg Real.cring _ _) (Real.eqv_refl _)) h,
      Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Ring.CRing.neg_mul_neg Real.cring _ _)) h⟩
  let b1 := Real.ofRat (SFrac.dyad (zofNat 1) (1 + 2))
  let b2 := Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))
  have hR3 : Cpx.Eqv (cexpR (Real.add b1 b2)) (Cpx.mul (rot 3) Cpx.i) :=
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.mul_congr cexpR_eighth cexpR_quarter)
  cases Real.lt_or_lt_of_lt hFF x with
  | inl hx =>
    cases Real.lt_or_lt_of_lt hFF y with
    | inl hy =>
      -- rotate by `+1/8`
      exact onto_of_rot hz cexpR_eighth (Real.nonNeg_congr (Real.eqv_symm (im_rot_aux hab
        (Real.eqv_refl _))) (Real.nonNeg_mul hb (sum_nonneg_of hz hx hy)))
    | inr hy =>
      -- rotate by `+3/8`: `Im = x a − y b = b (x − y)`
      have e : Real.Eqv (Cpx.mul z (Cpx.mul (rot 3) Cpx.i)).im (Real.add (Real.mul x a) (Real.mul (Real.neg y) b)) :=
        Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, a, b])
          (Ring.v 0 * (Ring.v 2 * 1 + Ring.v 3 * 0) + Ring.v 1 * (Ring.v 2 * 0 + -(Ring.v 3 * 1)))
          (Ring.v 0 * Ring.v 2 + -Ring.v 1 * Ring.v 3) rfl
      exact onto_of_rot hz hR3 (Real.nonNeg_congr (Real.eqv_symm (im_rot_aux (P := (Cpx.mul z (Cpx.mul (rot 3) Cpx.i)).im)
        (Real.eqv_symm hab) (Real.eqv_trans e (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hab)
          (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm hab)))) |> fun h => Real.eqv_trans h
            (Real.mul_congr hab (Real.eqv_refl _))))
        (Real.nonNeg_mul hb (sum_nonneg_of (hcirc hz).2 hx (flip hy))))
  | inr hx =>
    cases Real.lt_or_lt_of_lt hFF y with
    | inl hy =>
      -- rotate by `−1/8`: `Im = −x b + y a = b(−x + y)`
      have e : Real.Eqv (Cpx.mul z (conj (rot 3))).im (Real.add (Real.mul (Real.neg x) b) (Real.mul y a)) :=
        Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, a, b])
          (Ring.v 0 * -Ring.v 3 + Ring.v 1 * Ring.v 2) (-Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) rfl
      exact onto_of_rot hz (Cpx.eqv_trans (cexpR_neg_conj _) (conj_congr cexpR_eighth))
        (Real.nonNeg_congr (Real.eqv_symm (im_rot_aux hab e)) (Real.nonNeg_mul hb (sum_nonneg_of (hcirc hz).1 (flip hx) hy)))
    | inr hy =>
      -- rotate by `−3/8`: `Im = −x a − y b = b(−x − y)`
      have e : Real.Eqv (Cpx.mul z (conj (Cpx.mul (rot 3) Cpx.i))).im
          (Real.add (Real.mul (Real.neg x) a) (Real.mul (Real.neg y) b)) :=
        Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, a, b])
          (Ring.v 0 * -(Ring.v 2 * 1 + Ring.v 3 * 0) + Ring.v 1 * (Ring.v 2 * 0 + -(Ring.v 3 * 1)))
          (-Ring.v 0 * Ring.v 2 + -Ring.v 1 * Ring.v 3) rfl
      have e' : Real.Eqv (Cpx.mul z (conj (Cpx.mul (rot 3) Cpx.i))).im
          (Real.mul b (Real.add (Real.neg x) (Real.neg y))) :=
        Real.eqv_trans e (Real.eqv_trans (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hab) (Real.eqv_refl _))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, b])
            (-Ring.v 0 * Ring.v 2 + -Ring.v 1 * Ring.v 2) (Ring.v 2 * (-Ring.v 0 + -Ring.v 1)) rfl))
      exact onto_of_rot hz (Cpx.eqv_trans (cexpR_neg_conj _) (conj_congr hR3))
        (Real.nonNeg_congr (Real.eqv_symm e')
          (Real.nonNeg_mul hb (sum_nonneg_of ((hcirc (hcirc hz).1).2) (flip hx) (flip hy))))

/-- **A self-relating line is the phase circle.** The map `e : ℝ → S¹` (angles in turns) lands on
the circle, turns sums into products, identifies two angles exactly when they differ by an
integer, and reaches every point: `ℝ/ℤ ≅ S¹`. -/
theorem phase_circle :
    (∀ θ, Quat.OnCircle (cexpR θ)) ∧
    (∀ θ φ, Cpx.Eqv (cexpR (Real.add θ φ)) (Cpx.mul (cexpR θ) (cexpR φ))) ∧
    (∀ θ φ, Cpx.Eqv (cexpR θ) (cexpR φ) ↔ ∃ K : Weight, Real.Eqv (Real.add θ (Real.neg φ)) (intR K)) ∧
    (∀ z, Quat.OnCircle z → ∃ θ, Cpx.Eqv (cexpR θ) z) :=
  ⟨cexpR_onCircle, cexpR_add, cexpR_eqv_iff, fun _ hz => cexpR_onto hz⟩

/-! ## The phase circle carries the weld to the exchange

The weld of module 19 is the fixed point of the exchange of the two ends: share `½`. On a turn
`[0, 1]` the exchange of the two ends is `θ ↦ 1 − θ`; its only fixed point is `½`
(`oneSub_fixed_iff`). The phase circle sends it to `e(½) = −1` (`cexpR_halfR`), the half turn:
multiplying by it is an involution (`halfTurn_halfTurn`) with no fixed point on the circle
(`halfTurn_no_fixed`), the exchange of the circle; and its only square roots are the quarter
turns `e(±¼) = ±i` (`mul_self_eqv_cexpR_halfR_iff`, `rotation_sqrt_halfTurn_iff`), the mediators
(`Cpx.mul_self_eqv_neg_one_iff`, module 38). -/

/-- The exchange of the two ends of a turn: `θ ↦ 1 − θ`. -/
def oneSub (θ : Real) : Real := Real.add Real.one (Real.neg θ)

theorem oneSub_def (θ : Real) : oneSub θ = Real.add Real.one (Real.neg θ) := rfl

theorem oneSub_congr {θ φ : Real} (h : Real.Eqv θ φ) : Real.Eqv (oneSub θ) (oneSub φ) :=
  Real.add_congr (Real.eqv_refl _) (Real.neg_congr h)

/-- It exchanges the two ends `0` and `1`… -/
theorem oneSub_zero : Real.Eqv (oneSub Real.zero) Real.one :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + -0) 1 rfl

theorem oneSub_one : Real.Eqv (oneSub Real.one) Real.zero :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + -1) 0 rfl

/-- …and is an involution. -/
theorem oneSub_oneSub (θ : Real) : Real.Eqv (oneSub (oneSub θ)) θ :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ]) (1 + -(1 + -Ring.v 0)) (Ring.v 0) rfl

/-- `½ + ½ = 1` in the reals. -/
theorem halfR_add_halfR : Real.Eqv (Real.add halfR halfR) Real.one :=
  Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 SFrac.add_half_half)

/-- **The weld is the only fixed point of exchanging the ends of a turn**: `1 − θ = θ` iff
`θ = ½`. -/
theorem oneSub_fixed_iff (θ : Real) : Real.Eqv (oneSub θ) θ ↔ Real.Eqv θ halfR :=
  have hh := halfR_add_halfR
  ⟨fun h =>
    have h2 : Real.Eqv (Real.add θ θ) Real.one :=
      Real.eqv_trans (Real.add_congr (Real.eqv_symm h) (Real.eqv_refl θ))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ]) (1 + -Ring.v 0 + Ring.v 0) 1 rfl)
    Real.eqv_trans (Real.eqv_symm (Real.mul_one θ))
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl θ) (Real.eqv_symm hh))
        (Real.eqv_trans
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, halfR])
            (Ring.v 0 * (Ring.v 1 + Ring.v 1)) (Ring.v 1 * (Ring.v 0 + Ring.v 0)) rfl)
          (Real.eqv_trans (Real.mul_congr (Real.eqv_refl halfR) h2) (Real.mul_one halfR)))),
   fun h =>
    Real.eqv_trans (oneSub_congr h)
      (Real.eqv_trans (Real.add_congr (Real.eqv_symm hh) (Real.eqv_refl _))
        (Real.eqv_trans
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR]) (Ring.v 0 + Ring.v 0 + -Ring.v 0) (Ring.v 0) rfl)
          (Real.eqv_symm h)))⟩

/-- `½` is the dyadic `2/4`. -/
theorem halfR_eqv_dyad : Real.Eqv halfR (Real.ofRat (SFrac.dyad (zofNat 2) (0 + 2))) :=
  (Real.ofRat_eqv_iff _ _).2 rfl

/-- **The phase circle sends the weld to the exchange**: `e(½) = −1`. -/
theorem cexpR_halfR : Cpx.Eqv (cexpR halfR) (Cpx.ofReal (Real.neg Real.one)) :=
  Cpx.eqv_trans (cexpR_congr halfR_eqv_dyad) (Cpx.eqv_trans (cexpR_dyad (zofNat 2) 0)
    (Cpx.eqv_trans (cexpW_ofNat 2 2)
      (Cpx.eqv_trans (Cpx.mul_congr (Ring.CRing.one_mul Cpx.cring _) (Cpx.eqv_refl _)) (rot_succ_mul_self 1))))

/-- Multiplying by `−1` is negation. -/
theorem neg_one_mul (z : Cpx) : Cpx.Eqv (Cpx.mul (Cpx.ofReal (Real.neg Real.one)) z) (Cpx.neg z) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
     (-1 * Ring.v 0 + -(0 * Ring.v 1)) (-Ring.v 0) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
     (-1 * Ring.v 1 + 0 * Ring.v 0) (-Ring.v 1) rfl⟩

/-- The half turn is negation. -/
theorem halfTurn_eqv_neg (z : Cpx) : Cpx.Eqv (Cpx.mul (cexpR halfR) z) (Cpx.neg z) :=
  Cpx.eqv_trans (Cpx.mul_congr cexpR_halfR (Cpx.eqv_refl z)) (neg_one_mul z)

/-- **The half turn is an involution.** -/
theorem halfTurn_halfTurn (z : Cpx) :
    Cpx.Eqv (Cpx.mul (cexpR halfR) (Cpx.mul (cexpR halfR) z)) z :=
  Cpx.eqv_trans (halfTurn_eqv_neg _) (Cpx.eqv_trans (Cpx.neg_congr (halfTurn_eqv_neg z))
    ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re]) (-(-Ring.v 0)) (Ring.v 0) rfl,
     Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.im]) (-(-Ring.v 0)) (Ring.v 0) rfl⟩)

/-- A real with `−x = x` is `0`. -/
theorem eqv_zero_of_neg_eqv {x : Real} (h : Real.Eqv (Real.neg x) x) : Real.Eqv x Real.zero :=
  have h2 : Real.Eqv (Real.add x x) Real.zero :=
    Real.eqv_trans (Real.add_congr (Real.eqv_refl x) (Real.eqv_symm h))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (Ring.v 0 + -Ring.v 0) 0 rfl)
  Real.eqv_trans (Real.eqv_symm (Real.mul_one x))
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl x) (Real.eqv_symm halfR_add_halfR))
      (Real.eqv_trans
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, halfR])
          (Ring.v 0 * (Ring.v 1 + Ring.v 1)) (Ring.v 1 * (Ring.v 0 + Ring.v 0)) rfl)
        (Real.eqv_trans (Real.mul_congr (Real.eqv_refl halfR) h2)
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR]) (Ring.v 0 * 0) 0 rfl))))

/-- **The half turn fixes no point of the circle.** -/
theorem halfTurn_no_fixed {z : Cpx} (hz : Quat.OnCircle z) :
    ¬ Cpx.Eqv (Cpx.mul (cexpR halfR) z) z := fun h =>
  have hn : Cpx.Eqv (Cpx.neg z) z := Cpx.eqv_trans (Cpx.eqv_symm (halfTurn_eqv_neg z)) h
  have hr := eqv_zero_of_neg_eqv hn.1
  have hi := eqv_zero_of_neg_eqv hn.2
  Real.zero_ne_one (Real.eqv_trans
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 0 (0 * 0 + 0 * 0) rfl)
      (Real.add_congr (Real.mul_congr (Real.eqv_symm hr) (Real.eqv_symm hr))
        (Real.mul_congr (Real.eqv_symm hi) (Real.eqv_symm hi))))
    hz)

/-- The quarter turn back: `e(−¼) = −i`. -/
theorem cexpR_neg_quarter :
    Cpx.Eqv (cexpR (Real.neg (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))))) (Cpx.neg Cpx.i) :=
  Cpx.eqv_trans (cexpR_neg_conj _) (Cpx.eqv_trans (conj_congr cexpR_quarter)
    ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 0 (-0) rfl, Real.eqv_refl _⟩)

/-- **The square roots of the half turn are the quarter turns**: `w² = e(½)` iff
`w = e(¼) = i` or `w = e(−¼) = −i`. -/
theorem mul_self_eqv_cexpR_halfR_iff (w : Cpx) :
    Cpx.Eqv (Cpx.mul w w) (cexpR halfR) ↔
      Cpx.Eqv w (cexpR (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2)))) ∨
        Cpx.Eqv w (cexpR (Real.neg (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))))) :=
  ⟨fun h => ((Cpx.mul_self_eqv_neg_one_iff w).1 (Cpx.eqv_trans h cexpR_halfR)).elim
      (fun h => Or.inl (Cpx.eqv_trans h (Cpx.eqv_symm cexpR_quarter)))
      (fun h => Or.inr (Cpx.eqv_trans h (Cpx.eqv_symm cexpR_neg_quarter))),
   fun h => Cpx.eqv_trans ((Cpx.mul_self_eqv_neg_one_iff w).2 (h.elim
      (fun h => Or.inl (Cpx.eqv_trans h cexpR_quarter))
      (fun h => Or.inr (Cpx.eqv_trans h cexpR_neg_quarter)))) (Cpx.eqv_symm cexpR_halfR)⟩

/-- **As rotations**: turning twice by `w` is the half turn iff `w` is a quarter turn. -/
theorem rotation_sqrt_halfTurn_iff (w : Cpx) :
    (∀ z, Cpx.Eqv (Cpx.mul w (Cpx.mul w z)) (Cpx.mul (cexpR halfR) z)) ↔
      Cpx.Eqv w (cexpR (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2)))) ∨
        Cpx.Eqv w (cexpR (Real.neg (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))))) :=
  ⟨fun h => (mul_self_eqv_cexpR_halfR_iff w).1
      (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _)) (Cpx.eqv_trans (Cpx.mul_assoc w w Cpx.one)
        (Cpx.eqv_trans (h Cpx.one) (Cpx.mul_one _)))),
   fun h z => Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc w w z))
      (Cpx.mul_congr ((mul_self_eqv_cexpR_halfR_iff w).2 h) (Cpx.eqv_refl z))⟩

/-- **The phase circle carries the weld to the exchange** (the author's wording, 2026-12-22):
`½`, the only fixed point of exchanging the two ends of a turn, goes to `e(½) = −1`, the half
turn, which is an involution fixing no point of the circle and whose only square roots are the
quarter turns `e(±¼) = ±i`. -/
theorem weld_to_exchange :
    (∀ θ, Real.Eqv (oneSub θ) θ ↔ Real.Eqv θ halfR) ∧
    Cpx.Eqv (cexpR halfR) (Cpx.ofReal (Real.neg Real.one)) ∧
    (∀ z, Cpx.Eqv (Cpx.mul (cexpR halfR) (Cpx.mul (cexpR halfR) z)) z) ∧
    (∀ z, Quat.OnCircle z → ¬ Cpx.Eqv (Cpx.mul (cexpR halfR) z) z) ∧
    (∀ w, Cpx.Eqv (Cpx.mul w w) (cexpR halfR) ↔
      Cpx.Eqv w (cexpR (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2)))) ∨
        Cpx.Eqv w (cexpR (Real.neg (Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2)))))) :=
  ⟨oneSub_fixed_iff, cexpR_halfR, halfTurn_halfTurn, fun _ hz => halfTurn_no_fixed hz,
   mul_self_eqv_cexpR_halfR_iff⟩

/-! ## The shadow decreases at all real angles (52 has it at rational ones) -/

/-- With `F + F = 1` and `0 ≤ Q ≤ R ≤ F`, half the sum and half the difference lie in `[0, F]`. -/
theorem half_facts_le {Q R F : Real} (hF : Real.Eqv (Real.add F F) Real.one) (hF0 : Real.NonNeg F)
    (hQ : Real.NonNeg Q) (hR : Real.NonNeg (Real.add R (Real.neg Q))) (hr : Real.NonNeg (Real.add F (Real.neg R))) :
    Real.NonNeg (Real.mul (Real.add Q R) F) ∧ Real.NonNeg (Real.add F (Real.neg (Real.mul (Real.add Q R) F))) ∧
    Real.NonNeg (Real.mul (Real.add R (Real.neg Q)) F) ∧
    Real.NonNeg (Real.add F (Real.neg (Real.mul (Real.add R (Real.neg Q)) F))) := by
  have hF1 : Real.Eqv (Real.mul F (Real.add F F)) F := Real.eqv_trans (Real.mul_congr (Real.eqv_refl F) hF) (Real.mul_one F)
  have e1 : Real.Eqv (Real.add (Real.add R (Real.neg Q)) (Real.add Q Q)) (Real.add Q R) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [Q, R]) (Ring.v 1 + -Ring.v 0 + (Ring.v 0 + Ring.v 0)) (Ring.v 0 + Ring.v 1) rfl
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
  exact ⟨Real.nonNeg_mul (Real.nonNeg_congr e1 (Real.nonNeg_add hR (Real.nonNeg_add hQ hQ))) hF0,
    Real.nonNeg_congr (Real.eqv_trans e2 (Real.add_congr hF1 (Real.eqv_refl _))) (Real.nonNeg_mul hF0 (Real.nonNeg_add hR (Real.nonNeg_add hr hr))),
    Real.nonNeg_mul hR hF0,
    Real.nonNeg_congr (Real.eqv_trans e3 (Real.add_congr hF1 (Real.eqv_refl _))) (Real.nonNeg_mul hF0 (Real.nonNeg_add hF0 (Real.nonNeg_add hr hQ)))⟩

/-- The shadow does not increase on the half turn, at all real angles. -/
theorem re_le_re_real {x y : Real} (h0 : Real.Le Real.zero x) (hxy : Real.Le x y) (h1 : Real.Le y (Real.ofRat halfQ)) :
    Real.Le (cexpR y).re (cexpR x).re := by
  let F := Real.ofRat halfQ
  let m := Real.mul (Real.add x y) F
  let h := Real.mul (Real.add y (Real.neg x)) F
  have hF : Real.Eqv (Real.add F F) Real.one := halfQ_add
  have hf := half_facts_le (Q := x) (R := y) (F := F) hF (Real.nonNeg_of_pos halfQ_pos) ((Real.le_zero_iff_nonNeg _).1 h0) hxy h1
  have ex : Real.Eqv x (Real.add m (Real.neg h)) :=
    Real.eqv_symm (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, F])
      ((Ring.v 0 + Ring.v 1) * Ring.v 2 + -((Ring.v 1 + -Ring.v 0) * Ring.v 2)) (Ring.v 0 * (Ring.v 2 + Ring.v 2)) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl x) hF) (Real.mul_one x)))
  have ey : Real.Eqv y (Real.add m h) :=
    Real.eqv_symm (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, F])
      ((Ring.v 0 + Ring.v 1) * Ring.v 2 + (Ring.v 1 + -Ring.v 0) * Ring.v 2) (Ring.v 1 * (Ring.v 2 + Ring.v 2)) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl y) hF) (Real.mul_one y)))
  have hx' : Cpx.Eqv (cexpR x) (Cpx.mul (cexpR m) (conj (cexpR h))) :=
    Cpx.eqv_trans (cexpR_congr ex) (Cpx.eqv_trans (cexpR_add _ _) (Cpx.mul_congr (Cpx.eqv_refl _) (cexpR_neg_conj _)))
  have hy' : Cpx.Eqv (cexpR y) (Cpx.mul (cexpR m) (cexpR h)) := Cpx.eqv_trans (cexpR_congr ey) (cexpR_add _ _)
  have im : ∀ {t : Real}, Real.NonNeg t → Real.NonNeg (Real.add F (Real.neg t)) → Real.NonNeg (cexpR t).im :=
    fun a b => im_nonneg ((Real.le_zero_iff_nonNeg _).2 a) b
  have p := Real.nonNeg_mul (im hf.1 hf.2.1) (im hf.2.2.1 hf.2.2.2)
  exact Real.nonNeg_congr (Real.eqv_symm (Real.eqv_trans (Real.add_congr hx'.1 (Real.neg_congr hy'.1))
    (re_diff_aux (cexpR m) (cexpR h)))) (Real.nonNeg_add p p)

/-- **The shadow strictly decreases on the half turn, at all real angles.** -/
theorem re_lt_re_real {x y : Real} (h0 : Real.Le Real.zero x) (hxy : Real.Lt x y) (h1 : Real.Le y (Real.ofRat halfQ)) :
    Real.Lt (cexpR y).re (cexpR x).re :=
  let ⟨q, a, b⟩ := Real.exists_ofRat_between hxy
  let ⟨r, c, d⟩ := Real.exists_ofRat_between b
  have hq : Real.Le Real.zero (Real.ofRat q) := Real.le_trans' h0 (Real.le_of_lt' a)
  have hr : Real.Le (Real.ofRat r) (Real.ofRat halfQ) := Real.le_trans' (Real.le_of_lt' d) h1
  have s := re_lt_re ((Real.le_ofRat_iff _ _).1 hq) ((Real.lt_ofRat_iff _ _).1 c) ((Real.le_ofRat_iff _ _).1 hr)
  Real.lt_of_le_of_lt' (re_le_re_real (Real.le_trans' hq (Real.le_of_lt' c)) (Real.le_of_lt' d) h1)
    (Real.lt_of_lt_of_le' s (re_le_re_real h0 (Real.le_of_lt' a) (Real.le_trans' (Real.le_of_lt' c) hr)))

/-! ## An angle as data -/

/-- An angle of `z`, from an angle in the upper half after a turn by `R`. -/
def angleOfRot {z R : Cpx} {β : Real} (hz : Quat.OnCircle z) (hR : Cpx.Eqv (cexpR β) R)
    (him : Real.NonNeg (Cpx.mul z R).im) : { θ : Real // Cpx.Eqv (cexpR θ) z } :=
  have hRc : Quat.OnCircle R := Real.eqv_trans (Real.eqv_symm (nsqC_congr hR)) (cexpR_onCircle β)
  have hwc : Quat.OnCircle (Cpx.mul z R) := onCircle_mul hz hRc
  -- `R e(−β) = e(β) e(−β) = 1`
  have hinv : Cpx.Eqv (Cpx.mul R (cexpR (Real.neg β))) Cpx.one :=
    Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_symm hR) (Cpx.eqv_refl _)) (Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _))
      (Cpx.eqv_trans (cexpR_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [β])
        (Ring.v 0 + -Ring.v 0) 0 rfl)) cexpR_zero))
  ⟨Real.add (angle _ hwc) (Real.neg β),
   Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr (cexpR_angle _ hwc him) (Cpx.eqv_refl _))
     (Cpx.eqv_trans (Cpx.mul_assoc _ _ _) (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl z) hinv) (Cpx.mul_one z))))⟩

/-- **An angle of every point of the circle, computed.** The choice among the four arcs is made by approximate splitting and may depend on the
sequences that represent the point, so equal points need not get equal angles. -/
def angleData {z : Cpx} (hz : Quat.OnCircle z) : { θ : Real // Cpx.Eqv (cexpR θ) z } := by
  let F := Real.ofRat halfQ
  let x := z.re
  let y := z.im
  let a := (rot 3).re
  let b := (rot 3).im
  have hb : Real.NonNeg b := Real.sqrt_nonneg _
  have hab : Real.Eqv a b := rot3_re_im
  have hFF : Real.Lt (Real.neg F) F := Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [F])
    (Ring.v 0 + Ring.v 0) (Ring.v 0 + -(-Ring.v 0)) rfl) (Real.pos_add halfQ_pos halfQ_pos)
  have flip : ∀ {u : Real}, Real.Lt u F → Real.Lt (Real.neg F) (Real.neg u) := fun h =>
    Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [_, F]) (Ring.v 1 + -Ring.v 0)
      (-Ring.v 0 + -(-Ring.v 1)) rfl) h
  have hcirc : ∀ {u v : Real}, Real.Eqv (Real.add (Real.mul u u) (Real.mul v v)) Real.one →
      Real.Eqv (Real.add (Real.mul (Real.neg u) (Real.neg u)) (Real.mul v v)) Real.one ∧
      Real.Eqv (Real.add (Real.mul u u) (Real.mul (Real.neg v) (Real.neg v))) Real.one :=
    fun h => ⟨Real.eqv_trans (Real.add_congr (Ring.CRing.neg_mul_neg Real.cring _ _) (Real.eqv_refl _)) h,
      Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Ring.CRing.neg_mul_neg Real.cring _ _)) h⟩
  let b1 := Real.ofRat (SFrac.dyad (zofNat 1) (1 + 2))
  let b2 := Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))
  have hR3 : Cpx.Eqv (cexpR (Real.add b1 b2)) (Cpx.mul (rot 3) Cpx.i) :=
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.mul_congr cexpR_eighth cexpR_quarter)
  cases Real.split hFF x with
  | inl hx =>
    cases Real.split hFF y with
    | inl hy =>
      -- rotate by `+1/8`
      exact angleOfRot hz cexpR_eighth (Real.nonNeg_congr (Real.eqv_symm (im_rot_aux hab
        (Real.eqv_refl _))) (Real.nonNeg_mul hb (sum_nonneg_of hz hx hy)))
    | inr hy =>
      -- rotate by `+3/8`: `Im = x a − y b = b (x − y)`
      have e : Real.Eqv (Cpx.mul z (Cpx.mul (rot 3) Cpx.i)).im (Real.add (Real.mul x a) (Real.mul (Real.neg y) b)) :=
        Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, a, b])
          (Ring.v 0 * (Ring.v 2 * 1 + Ring.v 3 * 0) + Ring.v 1 * (Ring.v 2 * 0 + -(Ring.v 3 * 1)))
          (Ring.v 0 * Ring.v 2 + -Ring.v 1 * Ring.v 3) rfl
      exact angleOfRot hz hR3 (Real.nonNeg_congr (Real.eqv_symm (im_rot_aux (P := (Cpx.mul z (Cpx.mul (rot 3) Cpx.i)).im)
        (Real.eqv_symm hab) (Real.eqv_trans e (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hab)
          (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm hab)))) |> fun h => Real.eqv_trans h
            (Real.mul_congr hab (Real.eqv_refl _))))
        (Real.nonNeg_mul hb (sum_nonneg_of (hcirc hz).2 hx (flip hy))))
  | inr hx =>
    cases Real.split hFF y with
    | inl hy =>
      -- rotate by `−1/8`: `Im = −x b + y a = b(−x + y)`
      have e : Real.Eqv (Cpx.mul z (conj (rot 3))).im (Real.add (Real.mul (Real.neg x) b) (Real.mul y a)) :=
        Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, a, b])
          (Ring.v 0 * -Ring.v 3 + Ring.v 1 * Ring.v 2) (-Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) rfl
      exact angleOfRot hz (Cpx.eqv_trans (cexpR_neg_conj _) (conj_congr cexpR_eighth))
        (Real.nonNeg_congr (Real.eqv_symm (im_rot_aux hab e)) (Real.nonNeg_mul hb (sum_nonneg_of (hcirc hz).1 (flip hx) hy)))
    | inr hy =>
      -- rotate by `−3/8`: `Im = −x a − y b = b(−x − y)`
      have e : Real.Eqv (Cpx.mul z (conj (Cpx.mul (rot 3) Cpx.i))).im
          (Real.add (Real.mul (Real.neg x) a) (Real.mul (Real.neg y) b)) :=
        Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, a, b])
          (Ring.v 0 * -(Ring.v 2 * 1 + Ring.v 3 * 0) + Ring.v 1 * (Ring.v 2 * 0 + -(Ring.v 3 * 1)))
          (-Ring.v 0 * Ring.v 2 + -Ring.v 1 * Ring.v 3) rfl
      have e' : Real.Eqv (Cpx.mul z (conj (Cpx.mul (rot 3) Cpx.i))).im
          (Real.mul b (Real.add (Real.neg x) (Real.neg y))) :=
        Real.eqv_trans e (Real.eqv_trans (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hab) (Real.eqv_refl _))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, b])
            (-Ring.v 0 * Ring.v 2 + -Ring.v 1 * Ring.v 2) (Ring.v 2 * (-Ring.v 0 + -Ring.v 1)) rfl))
      exact angleOfRot hz (Cpx.eqv_trans (cexpR_neg_conj _) (conj_congr hR3))
        (Real.nonNeg_congr (Real.eqv_symm e')
          (Real.nonNeg_mul hb (sum_nonneg_of ((hcirc (hcirc hz).1).2) (flip hx) (flip hy))))

/-! ## `2π` is the least upper bound of the inscribed lengths -/

theorem regular_one (n : Nat) : SFrac.Eqv (SFrac.dyad (zofNat (2 ^ n)) n) SFrac.one := by
  show 2 ^ n * 1 + 0 * 2 ^ n = 0 * 1 + 1 * 2 ^ n
  rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]

/-- `polyLen_le` for finitely many corners. -/
theorem polyLen_le_fin (p : Nat → Real) : (n : Nat) → (∀ k, k < n → Real.Le (p k) (p (k + 1))) →
    Real.Le (polyLen p n) (Real.mul twoPi (Real.add (p n) (Real.neg (p 0))))
  | 0, _ => Real.le_of_eqv (algB twoPi (p 0))
  | n + 1, h => Real.le_congr' (Real.eqv_refl _) (algC twoPi (p 0) (p n) (p (n + 1)))
      (Real.add_le_add' (polyLen_le_fin p n fun k hk => h k (Nat.lt_succ_of_lt hk)) (lip_real (h n (Nat.lt_succ_self n))))
/-- The corners of the regular `2^{m+2}`-gon, as angles. -/
def regular (m k : Nat) : Real := Real.ofRat (SFrac.dyad (zofNat k) (m + 2))
theorem regular_e (m k : Nat) : Cpx.Eqv (cexpR (regular m k)) (cexpD k (m+2)) :=
  Cpx.eqv_trans (cexpR_dyad (zofNat k) m) (cexpW_ofNat k (m+2))
theorem polyLen_regular (m : Nat) : (n : Nat) → Real.Eqv (polyLen (regular m) n) (Real.mul (Real.natR n) (chord m))
  | 0 => Real.eqv_symm (Real.eqv_trans (Real.mul_congr Real.natR_zero (Real.eqv_refl _)) (Ring.CRing.zero_mul Real.cring _))
  | n + 1 =>
    have h1 : Real.Eqv (absC (Cpx.add (cexpR (regular m n)) (Cpx.neg (cexpR (regular m (n+1)))))) (chord m) :=
      Real.eqv_trans (absC_congr (Cpx.add_congr (regular_e m n) (Cpx.neg_congr (regular_e m (n+1)))))
        (Real.eqv_trans (absC_sub_comm _ _) (side_eq m n))
    Real.eqv_trans (Real.add_congr (polyLen_regular m n) h1)
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.natR n, chord m])
        (Ring.v 0 * Ring.v 1 + Ring.v 1) ((Ring.v 0 + 1) * Ring.v 1) rfl)
        (Real.mul_congr (Real.eqv_symm (Real.natR_succ n)) (Real.eqv_refl _)))
theorem natR_add_nat (a : Nat) : (b : Nat) → Real.Eqv (Real.natR (a + b)) (Real.add (Real.natR a) (Real.natR b))
  | 0 => Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) Real.natR_zero) (Real.add_zero _))
  | b+1 => Real.eqv_trans (Real.natR_succ (a+b)) (Real.eqv_trans (Real.add_congr (natR_add_nat a b) (Real.eqv_refl _))
      (Real.eqv_trans (Real.add_assoc _ _ _) (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm (Real.natR_succ b)))))
theorem natR_two_pow : (n : Nat) → Real.Eqv (Real.natR (2 ^ n)) (twoPowR n)
  | 0 => Real.eqv_trans (Real.natR_succ 0) (Real.eqv_trans (Real.add_congr Real.natR_zero (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0+1) 1 rfl))
  | n+1 => by rw [two_pow_succ]; exact Real.eqv_trans (natR_add_nat _ _) (Real.add_congr (natR_two_pow n) (natR_two_pow n))
/-- the regular polygon's length is `per m` -/
theorem polyLen_per (m : Nat) : Real.Eqv (polyLen (regular m) (2 ^ (m+2))) (per m) :=
  Real.eqv_trans (polyLen_regular m _) (Real.mul_congr (natR_two_pow _) (Real.eqv_refl _))
theorem regular_mono (m k : Nat) : Real.Le (regular m k) (regular m (k+1)) :=
  (Real.le_ofRat_iff _ _).2 (dyad_le_of_zle (show k + 0 ≤ k + 1 + 0 from Nat.le_succ k))
theorem regular_ends (m : Nat) : Real.Eqv (regular m 0) Real.zero ∧ Real.Eqv (regular m (2^(m+2))) Real.one :=
  ⟨(Real.ofRat_eqv_iff _ _).2 (dyad_zero _), (Real.ofRat_eqv_iff _ _).2 (regular_one _)⟩
/-- `2π` is the LEAST upper bound of the inscribed lengths over one turn. -/
theorem twoPi_sup {L : Real} (h : ∀ (p : Nat → Real) n, (∀ k, k < n → Real.Le (p k) (p (k+1))) →
      Real.Eqv (p 0) Real.zero → Real.Eqv (p n) Real.one → Real.Le (polyLen p n) L) : Real.Le twoPi L :=
  have hper : ∀ m, Real.Le (per m) L := fun m => Real.le_congr' (polyLen_per m) (Real.eqv_refl _)
    (h (regular m) _ (fun k _ => regular_mono m k) (regular_ends m).1 (regular_ends m).2)
  le_of_forall_le_add fun n =>
    Real.le_trans' (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
        (Ring.env Real.cring [arcSeq n, twoPi, Real.ofRat (SFrac.dyadic n)])
        (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) (Ring.v 0 + Ring.v 2 + -Ring.v 1) rfl)
        (close_arcSeq_twoPi n).2)
      (Real.add_le_add' (hper (n + 3)) (Real.le_refl' _))

end Circle

/-! ## The phase circle is a line with its carries identified

(Wording approved by the author 2026-12-23.) Module 51 glues the carries of a step into a line; identifying the same carries gives the
circle. -/

universe u v

namespace RVec
open Circle

variable {V : Type u} {G : AddGrp V} (M : RVec G) {P : Type v} (T : Torsor G P)

/-- The point of the line through `p`, `q` at `t`. -/
def pointAt (p q : P) (t : Real) : P := T.vadd (M.smul t (T.vsub q p)) p

/-- `x` is reached from `y` by whole carries of the step `q − p`, forward or back. -/
def SameUpToCarries (p q x y : P) : Prop := ∃ K : Weight, T.peqv x (T.vadd (M.smul (intR K) (T.vsub q p)) y)

/-- The step is not degenerate: different multiples of it are different. -/
def Step (p q : P) : Prop := ∀ a b : Real, G.eqv (M.smul a (T.vsub q p)) (M.smul b (T.vsub q p)) → Real.Eqv a b

/-- **The circle is the line with its carries identified.** -/
theorem wrap_iff {p q : P} (h : M.Step T p q) (t s : Real) :
    Cpx.Eqv (cexpR t) (cexpR s) ↔ M.SameUpToCarries T p q (M.pointAt T p q t) (M.pointAt T p q s) := by
  refine (cexpR_eqv_iff t s).trans ⟨fun ⟨K, hK⟩ => ⟨K, ?_⟩, fun ⟨K, hK⟩ => ⟨K, ?_⟩⟩
  · have e : Real.Eqv t (Real.add (intR K) s) :=
      Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, s]) (Ring.v 0) ((Ring.v 0 + -Ring.v 1) + Ring.v 1) rfl)
        (Real.add_congr hK (Real.eqv_refl s))
    exact T.ptrans (T.vadd_congr (G.trans (M.smul_congr e (G.refl _)) (M.add_smul _ _ _)) (T.prefl p)) (T.add_vadd _ _ p)
  · have h1 : T.peqv (T.vadd (M.smul t (T.vsub q p)) p) (T.vadd (M.smul (Real.add (intR K) s) (T.vsub q p)) p) :=
      T.ptrans hK (T.ptrans (T.psymm (T.add_vadd _ _ p)) (T.vadd_congr (G.symm (M.add_smul _ _ _)) (T.prefl p)))
    have e := h _ _ (G.trans ((T.vadd_eqv_iff _ _ p).1 h1) (T.vadd_vsub _ p))
    exact Real.eqv_trans (Real.add_congr e (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [intR K, s]) ((Ring.v 0 + Ring.v 1) + -Ring.v 1) (Ring.v 0) rfl)

/-- **The phase circle is a line with its carries identified**: along any line whose step is not degenerate, wrapping reaches
every point of the circle, and two points of the line go to the same point exactly when whole carries lead from one to the other. -/
theorem circle_from_line {p q : P} (h : M.Step T p q) :
    (∀ x, M.line T p q x → ∃ t, T.peqv x (M.pointAt T p q t)) ∧ (∀ z, Quat.OnCircle z → ∃ t, Cpx.Eqv (cexpR t) z) ∧
    ∀ t s, Cpx.Eqv (cexpR t) (cexpR s) ↔ M.SameUpToCarries T p q (M.pointAt T p q t) (M.pointAt T p q s) :=
  ⟨fun _ hx => hx, fun _ hz => cexpR_onto hz, M.wrap_iff T h⟩

end RVec

/-- On the real line the step from `0` to `1` is not degenerate. -/
theorem Real.step_zero_one : Geometry.Real.rvec.Step Geometry.Real.addGrp.selfTorsor Real.zero Real.one := fun a b h =>
  have e : ∀ x : Real, Real.Eqv (Real.mul x (Real.add Real.one (Real.neg Real.zero))) x := fun x =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (Ring.v 0 * (1 + -0)) (Ring.v 0) rfl
  Real.eqv_trans (Real.eqv_symm (e a)) (Real.eqv_trans h (e b))

end Geometry
