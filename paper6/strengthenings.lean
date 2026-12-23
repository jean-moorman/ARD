import Geometry.«53_ASelfRelatingLineIsThePhaseCircle»
open NumberTheory Geometry Geometry.Circle
namespace Geometry.Circle
/-- `4√2 ≤ 2π`: the perimeter of the inscribed square. -/
theorem four_sqrt_two_le_twoPi : Real.Le (Real.mul fourR (Real.sqrt (Real.add Real.one Real.one))) twoPi :=
  have e : Real.Eqv (qC Cpx.i) (Real.add Real.one Real.one) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) ((0 + -1) * (0 + -1) + (1 + -0) * (1 + -0)) (1 + 1) rfl
  have t : Real.Eqv (twoPowR 2) fourR := Real.eqv_refl _
  Real.le_congr' (Real.mul_congr t (Real.sqrt_congr e)) (Real.eqv_refl _) (per_le_twoPi 0)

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
end Geometry.Circle
#print axioms Geometry.Circle.four_sqrt_two_le_twoPi
#print axioms Geometry.Circle.re_lt_re_real
