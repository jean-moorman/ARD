import NumberTheory.Ring
import NumberTheory.«26_TheDoubledRegisterHasExactlyTwoScalarMediations»

/-!
# Ring instances for the normalizer

The rationals (`SFrac.cring`) and the Gaussian rationals (`GQ.cring`) are commutative rings up
to their equality relations, so `Ring.eqv_of_check` proves their ring identities by computation.
No axioms.
-/

namespace NumberTheory

/-- The rationals, as a commutative ring up to `SFrac.Eqv`. -/
def SFrac.cring : Ring.CRing SFrac where
  eqv := SFrac.Eqv
  zero := SFrac.zero
  one := SFrac.one
  add := SFrac.add
  mul := SFrac.mul
  neg := SFrac.neg
  refl := SFrac.eqv_refl
  symm := SFrac.eqv_symm
  trans := SFrac.eqv_trans
  add_congr := SFrac.add_congr
  mul_congr := SFrac.mul_congr
  neg_congr := SFrac.neg_congr
  add_assoc := SFrac.add_assoc
  add_comm := SFrac.add_comm
  add_zero := SFrac.add_zero
  add_neg := SFrac.add_neg
  mul_assoc := SFrac.mul_assoc
  mul_comm := SFrac.mul_comm
  mul_one := SFrac.mul_one
  mul_add := SFrac.mul_add

/-- The Gaussian rationals, as a commutative ring up to `GQ.Eqv`. -/
def GQ.cring : Ring.CRing GQ where
  eqv := GQ.Eqv
  zero := GQ.zero
  one := GQ.one
  add := GQ.add
  mul := GQ.mul
  neg := GQ.neg
  refl := GQ.eqv_refl
  symm := GQ.eqv_symm
  trans := GQ.eqv_trans
  add_congr := GQ.add_congr
  mul_congr := GQ.mul_congr
  neg_congr := GQ.neg_congr
  add_assoc := GQ.add_assoc
  add_comm := GQ.add_comm
  add_zero := GQ.add_zero
  add_neg := GQ.add_neg
  mul_assoc := GQ.mul_assoc
  mul_comm := GQ.mul_comm
  mul_one := GQ.mul_one
  mul_add := GQ.mul_add

end NumberTheory
