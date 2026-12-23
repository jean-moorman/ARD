import Geometry
open Potentiality Distinction NumberTheory Geometry Geometry.Circle
theorem dy (n : Nat) : Real.Eqv (Axis.halve Real.one n) (Real.ofRat (SFrac.dyad (zofNat 1) n)) :=
  Real.eqv_trans (Real.mul_one _) ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_refl _))
theorem tn_eq_rot : ∀ n, Cpx.Eqv (cexpR (Axis.halve Real.one n)) (rot n)
  | 0 => Cpx.eqv_trans (cexpR_congr (Real.eqv_trans (dy 0) (Real.eqv_refl _))) (cexpR_intR (zofNat 1))
  | 1 => Cpx.eqv_trans (cexpR_congr (Real.eqv_trans (Real.mul_one _) ((Real.ofRat_eqv_iff _ _).2 (by first | exact SFrac.eqv_refl _ | rfl)))) cexpR_halfR
  | m + 2 => Cpx.eqv_trans (cexpR_congr (dy (m+2))) (Cpx.eqv_trans (cexpR_dyad (zofNat 1) m)
      (Cpx.eqv_trans (cexpW_ofNat 1 (m + 2)) (Ring.CRing.one_mul Cpx.cring _)))
theorem tower_e (n : Nat) : OpMediator Cpx.Eqv (Cpx.mul (cexpR (Axis.halve Real.one n))) (Cpx.mul (cexpR (Axis.halve Real.one (n+1)))) :=
  (Cover.mediators_are_fibre _ _).2 (Axis.stage_compat Real.one n)
#print axioms tower_e
#print axioms tn_eq_rot
