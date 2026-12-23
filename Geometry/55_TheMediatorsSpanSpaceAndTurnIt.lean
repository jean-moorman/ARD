import Geometry.«54_TheMediatorEnforcesCoherenceAsACoverOnThePhaseCircle»

/-!
# 55 — The mediators span space and turn it

(Title approved by the author 2026-12-22; formerly the working title "The plane and space are affine over
the registers".) The plane and space as affine spaces (modules 09,
51) over `ℝ²` and `ℝ³`, with the three axes `i, j, k` as directions. No axioms.

* **The plane** (`Plane.plane`): the complex register `ℝ²` as a real vector space and an affine
  space over itself, with the directions `1` and `i` (`Plane.coords`, `Plane.indep`).
* **Space** (`Vec3.space`): `ℝ³` as a real vector space and an affine space over itself, with the
  axes `e₁, e₂, e₃` (`Vec3.coords`, `Vec3.indep`), orthonormal for the dot product
  (`Vec3.dot_axes`).
* **Space is the imaginary quaternions** (`Vec3.toQuat`): the axes go to `i, j, k`
  (`Vec3.toQuat_e1`, …); the quaternion product of two vectors of space is
  `−(v · w) + v × w` (`Vec3.toQuat_mul`), so `e₁ e₂ = e₃` is `ij = k`; the unit vectors are
  exactly the mediators (`Vec3.mul_self_iff`, module 45); every quaternion with real part `0` is a vector
  of space (`Vec3.toQuat_onto`).
* **Rotations of space** (`Vec3.rot`): `v ↦ q v q̄` for `|q|² = 1` keeps space (real part `0`,
  `Vec3.rot_real`), preserves sums, real multiples, the dot product and the cross product
  (`Vec3.rot_add`, `Vec3.rot_smul`, `Vec3.rot_dot`, `Vec3.rot_cross`), so it is a linear isometry keeping
  orientation; products of quaternions are composites of rotations (`Vec3.rot_mul`), and `q̄` undoes `q`
  (`Vec3.rot_conj_rot`). It moves the
  axis `e₁ = i` by the Hopf map (`Vec3.rot_e1`).
-/

namespace Geometry

open NumberTheory

/-! ## The plane -/

namespace Plane

/-- The complex register under addition. -/
def addGrp : AddGrp Cpx where
  eqv := Cpx.Eqv
  zero := Cpx.zero
  add := Cpx.add
  neg := Cpx.neg
  refl := Cpx.eqv_refl
  symm := Cpx.eqv_symm
  trans := Cpx.eqv_trans
  add_congr := Cpx.add_congr
  neg_congr := Cpx.neg_congr
  add_assoc := Cpx.add_assoc
  zero_add a := Cpx.eqv_trans (Cpx.add_comm _ _) (Cpx.add_zero a)
  add_zero := Cpx.add_zero
  neg_add a := Cpx.eqv_trans (Cpx.add_comm _ _) (Cpx.add_neg a)
  add_neg := Cpx.add_neg

/-- Real multiples of a point of the plane. -/
def smul (a : Real) (z : Cpx) : Cpx := ⟨Real.mul a z.re, Real.mul a z.im⟩

/-- **The plane `ℝ²` as a real vector space.** -/
def rvec : RVec addGrp where
  smul := smul
  add_comm := Cpx.add_comm
  smul_congr ha hz := ⟨Real.mul_congr ha hz.1, Real.mul_congr ha hz.2⟩
  one_smul _ := ⟨Ring.CRing.one_mul Real.cring _, Ring.CRing.one_mul Real.cring _⟩
  mul_smul _ _ _ := ⟨Real.mul_assoc _ _ _, Real.mul_assoc _ _ _⟩
  smul_add _ _ _ := ⟨Real.mul_add _ _ _, Real.mul_add _ _ _⟩
  add_smul _ _ _ := ⟨Ring.CRing.add_mul Real.cring _ _ _, Ring.CRing.add_mul Real.cring _ _ _⟩

/-- **The plane**: an affine space over `ℝ²`. -/
def plane : Torsor addGrp Cpx := addGrp.selfTorsor

/-- Every point is `x · 1 + y · i`: the directions `1` and `i` span. -/
theorem coords (z : Cpx) : Cpx.Eqv z (Cpx.add (smul z.re Cpx.one) (smul z.im Cpx.i)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (Ring.v 0) (Ring.v 0 * 1 + Ring.v 1 * 0) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (Ring.v 1) (Ring.v 0 * 0 + Ring.v 1 * 1) rfl⟩

/-- The directions `1` and `i` are independent. -/
theorem indep {a b : Real} (h : Cpx.Eqv (Cpx.add (smul a Cpx.one) (smul b Cpx.i)) Cpx.zero) :
    Real.Eqv a Real.zero ∧ Real.Eqv b Real.zero :=
  ⟨Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) (Ring.v 0) (Ring.v 0 * 1 + Ring.v 1 * 0) rfl) h.1,
   Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) (Ring.v 1) (Ring.v 0 * 0 + Ring.v 1 * 1) rfl) h.2⟩

end Plane

/-! ## Space -/

/-- A vector of space `ℝ³`. -/
structure Vec3 where
  x : Real
  y : Real
  z : Real

namespace Vec3

def Eqv (v w : Vec3) : Prop := Real.Eqv v.x w.x ∧ Real.Eqv v.y w.y ∧ Real.Eqv v.z w.z
def zero : Vec3 := ⟨Real.zero, Real.zero, Real.zero⟩
def add (v w : Vec3) : Vec3 := ⟨Real.add v.x w.x, Real.add v.y w.y, Real.add v.z w.z⟩
def neg (v : Vec3) : Vec3 := ⟨Real.neg v.x, Real.neg v.y, Real.neg v.z⟩
def smul (a : Real) (v : Vec3) : Vec3 := ⟨Real.mul a v.x, Real.mul a v.y, Real.mul a v.z⟩
/-- The three axes. -/
def e1 : Vec3 := ⟨Real.one, Real.zero, Real.zero⟩
def e2 : Vec3 := ⟨Real.zero, Real.one, Real.zero⟩
def e3 : Vec3 := ⟨Real.zero, Real.zero, Real.one⟩
/-- The dot product. -/
def dot (v w : Vec3) : Real := Real.add (Real.add (Real.mul v.x w.x) (Real.mul v.y w.y)) (Real.mul v.z w.z)
/-- The cross product. -/
def cross (v w : Vec3) : Vec3 :=
  ⟨Real.add (Real.mul v.y w.z) (Real.neg (Real.mul v.z w.y)),
   Real.add (Real.mul v.z w.x) (Real.neg (Real.mul v.x w.z)),
   Real.add (Real.mul v.x w.y) (Real.neg (Real.mul v.y w.x))⟩

theorem eqv_def (v w : Vec3) : Eqv v w = (Real.Eqv v.x w.x ∧ Real.Eqv v.y w.y ∧ Real.Eqv v.z w.z) := rfl
theorem dot_def (v w : Vec3) :
    dot v w = Real.add (Real.add (Real.mul v.x w.x) (Real.mul v.y w.y)) (Real.mul v.z w.z) := rfl

/-- Space under addition. -/
def addGrp : AddGrp Vec3 where
  eqv := Eqv
  zero := zero
  add := add
  neg := neg
  refl _ := ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
  symm h := ⟨Real.eqv_symm h.1, Real.eqv_symm h.2.1, Real.eqv_symm h.2.2⟩
  trans h₁ h₂ := ⟨Real.eqv_trans h₁.1 h₂.1, Real.eqv_trans h₁.2.1 h₂.2.1, Real.eqv_trans h₁.2.2 h₂.2.2⟩
  add_congr h₁ h₂ := ⟨Real.add_congr h₁.1 h₂.1, Real.add_congr h₁.2.1 h₂.2.1, Real.add_congr h₁.2.2 h₂.2.2⟩
  neg_congr h := ⟨Real.neg_congr h.1, Real.neg_congr h.2.1, Real.neg_congr h.2.2⟩
  add_assoc _ _ _ := ⟨Real.add_assoc _ _ _, Real.add_assoc _ _ _, Real.add_assoc _ _ _⟩
  zero_add _ := ⟨Ring.CRing.zero_add Real.cring _, Ring.CRing.zero_add Real.cring _, Ring.CRing.zero_add Real.cring _⟩
  add_zero _ := ⟨Real.add_zero _, Real.add_zero _, Real.add_zero _⟩
  neg_add _ := ⟨Real.eqv_trans (Real.add_comm _ _) (Real.add_neg _), Real.eqv_trans (Real.add_comm _ _) (Real.add_neg _),
    Real.eqv_trans (Real.add_comm _ _) (Real.add_neg _)⟩
  add_neg _ := ⟨Real.add_neg _, Real.add_neg _, Real.add_neg _⟩

/-- **Space `ℝ³` as a real vector space.** -/
def rvec : RVec addGrp where
  smul := smul
  add_comm _ _ := ⟨Real.add_comm _ _, Real.add_comm _ _, Real.add_comm _ _⟩
  smul_congr ha hv := ⟨Real.mul_congr ha hv.1, Real.mul_congr ha hv.2.1, Real.mul_congr ha hv.2.2⟩
  one_smul _ := ⟨Ring.CRing.one_mul Real.cring _, Ring.CRing.one_mul Real.cring _, Ring.CRing.one_mul Real.cring _⟩
  mul_smul _ _ _ := ⟨Real.mul_assoc _ _ _, Real.mul_assoc _ _ _, Real.mul_assoc _ _ _⟩
  smul_add _ _ _ := ⟨Real.mul_add _ _ _, Real.mul_add _ _ _, Real.mul_add _ _ _⟩
  add_smul _ _ _ := ⟨Ring.CRing.add_mul Real.cring _ _ _, Ring.CRing.add_mul Real.cring _ _ _,
    Ring.CRing.add_mul Real.cring _ _ _⟩

/-- **Space**: an affine space over `ℝ³`. -/
def space : Torsor addGrp Vec3 := addGrp.selfTorsor

/-- Every vector is `x e₁ + y e₂ + z e₃`: the three axes span. -/
theorem coords (v : Vec3) : Eqv v (add (add (smul v.x e1) (smul v.y e2)) (smul v.z e3)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [v.x, v.y, v.z]) (Ring.v 0)
      (Ring.v 0 * 1 + Ring.v 1 * 0 + Ring.v 2 * 0) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [v.x, v.y, v.z]) (Ring.v 1)
      (Ring.v 0 * 0 + Ring.v 1 * 1 + Ring.v 2 * 0) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [v.x, v.y, v.z]) (Ring.v 2)
      (Ring.v 0 * 0 + Ring.v 1 * 0 + Ring.v 2 * 1) rfl⟩

/-- The three axes are independent. -/
theorem indep {a b c : Real} (h : Eqv (add (add (smul a e1) (smul b e2)) (smul c e3)) zero) :
    Real.Eqv a Real.zero ∧ Real.Eqv b Real.zero ∧ Real.Eqv c Real.zero :=
  ⟨Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c]) (Ring.v 0)
      (Ring.v 0 * 1 + Ring.v 1 * 0 + Ring.v 2 * 0) rfl) h.1,
   Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c]) (Ring.v 1)
      (Ring.v 0 * 0 + Ring.v 1 * 1 + Ring.v 2 * 0) rfl) h.2.1,
   Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c]) (Ring.v 2)
      (Ring.v 0 * 0 + Ring.v 1 * 0 + Ring.v 2 * 1) rfl) h.2.2⟩

/-- The axes are orthonormal. -/
theorem dot_axes :
    Real.Eqv (dot e1 e1) Real.one ∧ Real.Eqv (dot e2 e2) Real.one ∧ Real.Eqv (dot e3 e3) Real.one ∧
    Real.Eqv (dot e1 e2) Real.zero ∧ Real.Eqv (dot e1 e3) Real.zero ∧ Real.Eqv (dot e2 e3) Real.zero :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + 0 * 0 + 0 * 0) 1 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 1 * 1 + 0 * 0) 1 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 0 * 0 + 1 * 1) 1 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 0 + 0 * 1 + 0 * 0) 0 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 0 + 0 * 0 + 0 * 1) 0 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 1 * 0 + 0 * 1) 0 rfl⟩

/-! ## Space is the imaginary quaternions -/

/-- `v ↦ x i + y j + z k`. -/
def toQuat (v : Vec3) : Quat := ⟨Real.zero, v.x, v.y, v.z⟩

theorem toQuat_e1 : toQuat e1 = NumberTheory.Quat.i := rfl
theorem toQuat_e2 : toQuat e2 = NumberTheory.Quat.j := rfl
theorem toQuat_e3 : toQuat e3 = NumberTheory.Quat.k := rfl

theorem toQuat_eqv_iff (v w : Vec3) : NumberTheory.Quat.Eqv (toQuat v) (toQuat w) ↔ Eqv v w :=
  ⟨fun h => h.2, fun h => ⟨Real.eqv_refl _, h⟩⟩

theorem toQuat_add (v w : Vec3) :
    NumberTheory.Quat.Eqv (toQuat (add v w)) (NumberTheory.Quat.add (toQuat v) (toQuat w)) :=
  ⟨Real.eqv_symm (Real.add_zero _), Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩

/-- **The quaternion product of two vectors of space is `−(v · w) + v × w`.** -/
theorem toQuat_mul (v w : Vec3) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (toQuat v) (toQuat w))
      ⟨Real.neg (dot v w), (cross v w).x, (cross v w).y, (cross v w).z⟩ :=
  let ρ := Ring.env Real.cring [v.x, v.y, v.z, w.x, w.y, w.z]
  ⟨Ring.eqv_of_check Real.cring ρ
      (0 * 0 + -(Ring.v 0 * Ring.v 3) + -(Ring.v 1 * Ring.v 4) + -(Ring.v 2 * Ring.v 5))
      (-(Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5)) rfl,
   Ring.eqv_of_check Real.cring ρ
      (0 * Ring.v 3 + Ring.v 0 * 0 + Ring.v 1 * Ring.v 5 + -(Ring.v 2 * Ring.v 4))
      (Ring.v 1 * Ring.v 5 + -(Ring.v 2 * Ring.v 4)) rfl,
   Ring.eqv_of_check Real.cring ρ
      (0 * Ring.v 4 + -(Ring.v 0 * Ring.v 5) + Ring.v 1 * 0 + Ring.v 2 * Ring.v 3)
      (Ring.v 2 * Ring.v 3 + -(Ring.v 0 * Ring.v 5)) rfl,
   Ring.eqv_of_check Real.cring ρ
      (0 * Ring.v 5 + Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 3) + Ring.v 2 * 0)
      (Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 3)) rfl⟩

/-- `e₁ × e₂ = e₃` (that is, `ij = k`). -/
theorem cross_e1_e2 : Eqv (cross e1 e2) e3 :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + -(0 * 1)) 0 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + -(1 * 0)) 0 rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + -(0 * 0)) 1 rfl⟩

/-- **The unit vectors of space are exactly the mediators**: `v² = −1` iff `v · v = 1`. -/
theorem mul_self_iff (v : Vec3) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (toQuat v) (toQuat v))
      (NumberTheory.Quat.neg NumberTheory.Quat.one) ↔ Real.Eqv (dot v v) Real.one :=
  Iff.trans (Quat.mul_self_eqv_neg_one_iff (toQuat v)) ⟨fun h => h.2, fun h => ⟨Real.eqv_refl _, h⟩⟩

/-! ## Rotations of space -/

/-- `q v q̄`. -/
def conjAct (q : Quat) (v : Vec3) : Quat :=
  NumberTheory.Quat.mul (NumberTheory.Quat.mul q (toQuat v)) (Quat.conj q)

/-- **The rotation of space by `q`**: the imaginary part of `q v q̄`. -/
def rot (q : Quat) (v : Vec3) : Vec3 := ⟨(conjAct q v).b, (conjAct q v).c, (conjAct q v).d⟩

/-- `q v q̄` as an expression in the variables `q = (0, 1, 2, 3)`, `v = (4, 5, 6)`. -/
def rotE : Quad Ring.Expr :=
  NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) ⟨Ring.Expr.zero, Ring.v 4, Ring.v 5, Ring.v 6⟩)
    (Quat.conjE (NumberTheory.Quat.vq 0))

theorem rotE_real : Ring.check rotE.a Ring.Expr.zero = true := rfl

/-- `q v q̄` stays in space: its real part is `0`. -/
theorem rot_real (q : Quat) (v : Vec3) : Real.Eqv (conjAct q v).a Real.zero := by
  have e : NumberTheory.Quat.evalQ (Ring.env Real.cring [q.a, q.b, q.c, q.d, v.x, v.y, v.z]) rotE = conjAct q v := by
    show NumberTheory.Quat.evalQ _ (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0)
      ⟨Ring.Expr.zero, Ring.v 4, Ring.v 5, Ring.v 6⟩) (Quat.conjE (NumberTheory.Quat.vq 0))) = _
    rw [Quat.evalQ_mulE, Quat.evalQ_mulE, Quat.evalQ_conjE]
    rfl
  have h : Real.Eqv (Ring.eval Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d, v.x, v.y, v.z]) rotE.a)
      (Ring.eval Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d, v.x, v.y, v.z]) Ring.Expr.zero) :=
    Ring.eqv_of_check Real.cring _ rotE.a Ring.Expr.zero rotE_real
  have h2 : Real.Eqv (NumberTheory.Quat.evalQ (Ring.env Real.cring [q.a, q.b, q.c, q.d, v.x, v.y, v.z]) rotE).a
      Real.zero := h
  rw [e] at h2
  exact h2

theorem nsq_conj (q : Quat) : Real.Eqv (Quat.nsq (Quat.conj q)) (Quat.nsq q) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d])
    (Ring.v 0 * Ring.v 0 + -Ring.v 1 * -Ring.v 1 + -Ring.v 2 * -Ring.v 2 + -Ring.v 3 * -Ring.v 3)
    (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) rfl

theorem nsq_toQuat (v : Vec3) : Real.Eqv (Quat.nsq (toQuat v)) (dot v v) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [v.x, v.y, v.z])
    (0 * 0 + Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2)
    (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl

theorem nsq_split (w : Quat) :
    Real.Eqv (Quat.nsq w) (Real.add (Real.mul w.a w.a) (dot ⟨w.b, w.c, w.d⟩ ⟨w.b, w.c, w.d⟩)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.a, w.b, w.c, w.d])
    (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)
    (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl

/-- **Rotations preserve length**: for `|q|² = 1`, `|q v q̄| = |v|`. -/
theorem dot_rot {q : Quat} (hq : Quat.NormOne q) (v : Vec3) : Real.Eqv (dot (rot q v) (rot q v)) (dot v v) :=
  have hn : Real.Eqv (Quat.nsq (conjAct q v)) (dot v v) :=
    Real.eqv_trans (Quat.nsq_mul _ _) (Real.eqv_trans (Real.mul_congr (Quat.nsq_mul _ _)
      (Real.eqv_trans (nsq_conj q) hq)) (Real.eqv_trans (Real.mul_one _) (Real.eqv_trans
        (Real.mul_congr hq (nsq_toQuat v)) (Ring.CRing.one_mul Real.cring _))))
  have ha : Real.Eqv (Real.mul (conjAct q v).a (conjAct q v).a) Real.zero :=
    Real.eqv_trans (Real.mul_congr (rot_real q v) (rot_real q v)) (Ring.CRing.mul_zero Real.cring _)
  Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr ha (Real.eqv_refl _))
    (Ring.CRing.zero_add Real.cring _))) (Real.eqv_trans (Real.eqv_symm (nsq_split _)) hn)

/-- **Rotations preserve sums.** -/
theorem rot_add (q : Quat) (v w : Vec3) : Eqv (rot q (add v w)) (add (rot q v) (rot q w)) :=
  have h : NumberTheory.Quat.Eqv (conjAct q (add v w)) (NumberTheory.Quat.add (conjAct q v) (conjAct q w)) :=
    NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_congr
        (NumberTheory.Quat.eqv_refl q) (toQuat_add v w)) (NumberTheory.Quat.eqv_refl _))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_add _ _ _)
        (NumberTheory.Quat.eqv_refl _)) (NumberTheory.Quat.add_mul _ _ _))
  h.2

/-- **The axis `e₁ = i` is moved by the Hopf map** (module 45), to a unit vector. -/
theorem rot_e1 (q : Quat) : rot q e1 = ⟨(Quat.hopf q).b, (Quat.hopf q).c, (Quat.hopf q).d⟩ := rfl

theorem dot_rot_e1 {q : Quat} (hq : Quat.NormOne q) : Real.Eqv (dot (rot q e1) (rot q e1)) Real.one :=
  (Quat.hopf_unitImag hq).2

/-! ### What makes `v ↦ q v q̄` a rotation -/

/-- Every quaternion with real part `0` is a vector of space. -/
theorem toQuat_onto (q : NumberTheory.Quat) (h : Real.Eqv q.a Real.zero) :
    ∃ v, NumberTheory.Quat.Eqv (toQuat v) q :=
  ⟨⟨q.b, q.c, q.d⟩, Real.eqv_symm h, Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩

theorem toQuat_rot (q : Quat) (v : Vec3) : NumberTheory.Quat.Eqv (toQuat (rot q v)) (conjAct q v) :=
  ⟨Real.eqv_symm (rot_real q v), Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩

theorem conj_mul_self {q : Quat} (hq : Quat.NormOne q) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (Quat.conj q) q) NumberTheory.Quat.one :=
  let ρ := Ring.env Real.cring [q.a, q.b, q.c, q.d]
  ⟨Real.eqv_trans (Ring.eqv_of_check Real.cring ρ
      (Ring.v 0 * Ring.v 0 + -(-Ring.v 1 * Ring.v 1) + -(-Ring.v 2 * Ring.v 2) + -(-Ring.v 3 * Ring.v 3))
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) rfl) hq,
   Ring.eqv_of_check Real.cring ρ
      (Ring.v 0 * Ring.v 1 + -Ring.v 1 * Ring.v 0 + -Ring.v 2 * Ring.v 3 + -(-Ring.v 3 * Ring.v 2)) 0 rfl,
   Ring.eqv_of_check Real.cring ρ
      (Ring.v 0 * Ring.v 2 + -(-Ring.v 1 * Ring.v 3) + -Ring.v 2 * Ring.v 0 + -Ring.v 3 * Ring.v 1) 0 rfl,
   Ring.eqv_of_check Real.cring ρ
      (Ring.v 0 * Ring.v 3 + -Ring.v 1 * Ring.v 2 + -(-Ring.v 2 * Ring.v 1) + -Ring.v 3 * Ring.v 0) 0 rfl⟩

/-- For unit `q`, `(X q̄)(q Y) = X Y`. -/
theorem cancel_mid {q : Quat} (hq : Quat.NormOne q) (X Y : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (NumberTheory.Quat.mul X (Quat.conj q)) (NumberTheory.Quat.mul q Y)) (NumberTheory.Quat.mul X Y) :=
  NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_assoc X (Quat.conj q) (NumberTheory.Quat.mul q Y)) (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl X)
    (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_assoc (Quat.conj q) q Y))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (conj_mul_self hq) (NumberTheory.Quat.eqv_refl Y)) (NumberTheory.Quat.one_mul Y))))

/-- For unit `q`, `(q V q̄)(q W q̄) = q (V W) q̄`. -/
theorem conj_mul_conj {q : Quat} (hq : Quat.NormOne q) (V W : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (NumberTheory.Quat.mul (NumberTheory.Quat.mul q V) (Quat.conj q)) (NumberTheory.Quat.mul (NumberTheory.Quat.mul q W) (Quat.conj q)))
      (NumberTheory.Quat.mul (NumberTheory.Quat.mul q (NumberTheory.Quat.mul V W)) (Quat.conj q)) :=
  NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl _) (NumberTheory.Quat.mul_assoc q W (Quat.conj q)))
    (NumberTheory.Quat.eqv_trans (cancel_mid hq (NumberTheory.Quat.mul q V) (NumberTheory.Quat.mul W (Quat.conj q)))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_assoc (NumberTheory.Quat.mul q V) W (Quat.conj q)))
        (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_assoc q V W) (NumberTheory.Quat.eqv_refl _))))

theorem conjAct_mul {q : Quat} (hq : Quat.NormOne q) (v w : Vec3) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (conjAct q v) (conjAct q w))
      (NumberTheory.Quat.mul (NumberTheory.Quat.mul q (NumberTheory.Quat.mul (toQuat v) (toQuat w))) (Quat.conj q)) :=
  conj_mul_conj hq (toQuat v) (toQuat w)

/-- `q (r + u) q̄ = r + q u q̄` for unit `q`, `r` real and `u` in space, component by component. -/
theorem conj_real_add {q : Quat} (hq : Quat.NormOne q) (r : Real) (u : Vec3) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (NumberTheory.Quat.mul q ⟨r, u.x, u.y, u.z⟩) (Quat.conj q))
      (NumberTheory.Quat.add (NumberTheory.Quat.ofReal r) (conjAct q u)) :=
  have e : NumberTheory.Quat.Eqv ⟨r, u.x, u.y, u.z⟩ (NumberTheory.Quat.add (NumberTheory.Quat.ofReal r) (toQuat u)) :=
    ⟨Real.eqv_symm (Real.add_zero _), Real.eqv_symm (Ring.CRing.zero_add Real.cring _),
     Real.eqv_symm (Ring.CRing.zero_add Real.cring _), Real.eqv_symm (Ring.CRing.zero_add Real.cring _)⟩
  have hqq : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q (Quat.conj q)) NumberTheory.Quat.one :=
    NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_one _))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_assoc _ _ _)
        (NumberTheory.Quat.eqv_trans (Quat.mul_conj_mul q NumberTheory.Quat.one) (Quat.smul_eqv_of_eqv_one hq _)))
  NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl q) e)
      (NumberTheory.Quat.eqv_refl _))
    (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_add _ _ _) (NumberTheory.Quat.eqv_refl _))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.add_mul _ _ _) (NumberTheory.Quat.add_congr
        (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.ofReal_mul_comm r q))
            (NumberTheory.Quat.eqv_refl _))
          (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_assoc _ _ _)
            (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl _) hqq) (NumberTheory.Quat.mul_one _))))
        (NumberTheory.Quat.eqv_refl _))))

theorem rot_products {q : Quat} (hq : Quat.NormOne q) (v w : Vec3) :
    NumberTheory.Quat.Eqv ⟨Real.neg (dot (rot q v) (rot q w)), (cross (rot q v) (rot q w)).x,
        (cross (rot q v) (rot q w)).y, (cross (rot q v) (rot q w)).z⟩
      (NumberTheory.Quat.add (NumberTheory.Quat.ofReal (Real.neg (dot v w))) (conjAct q (cross v w))) :=
  NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (toQuat_mul (rot q v) (rot q w)))
    (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (toQuat_rot q v) (toQuat_rot q w))
      (NumberTheory.Quat.eqv_trans (conjAct_mul hq v w)
        (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl q)
            (toQuat_mul v w)) (NumberTheory.Quat.eqv_refl _))
          (conj_real_add hq (Real.neg (dot v w)) (cross v w)))))

/-- **Rotations keep the cross product**, so they keep orientation (`v ↦ −v` keeps lengths and sums but
reverses it). -/
theorem rot_cross {q : Quat} (hq : Quat.NormOne q) (v w : Vec3) :
    Eqv (cross (rot q v) (rot q w)) (rot q (cross v w)) :=
  have h := rot_products hq v w
  ⟨Real.eqv_trans h.2.1 (Ring.CRing.zero_add Real.cring _), Real.eqv_trans h.2.2.1 (Ring.CRing.zero_add Real.cring _),
   Real.eqv_trans h.2.2.2 (Ring.CRing.zero_add Real.cring _)⟩

/-- **Rotations keep the inner product**, hence lengths and angles. -/
theorem rot_dot {q : Quat} (hq : Quat.NormOne q) (v w : Vec3) :
    Real.Eqv (dot (rot q v) (rot q w)) (dot v w) :=
  have h := (rot_products hq v w).1
  have h' : Real.Eqv (Real.neg (dot (rot q v) (rot q w))) (Real.neg (dot v w)) :=
    Real.eqv_trans h (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (rot_real q (cross v w))) (Real.add_zero _))
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [dot (rot q v) (rot q w)]) (Ring.v 0) (-(-Ring.v 0)) rfl)
    (Real.eqv_trans (Real.neg_congr h')
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [dot v w]) (-(-Ring.v 0)) (Ring.v 0) rfl))

/-- Rotations keep real multiples. -/
theorem rot_smul (q : Quat) (a : Real) (v : Vec3) : Eqv (rot q (smul a v)) (smul a (rot q v)) :=
  have e : NumberTheory.Quat.Eqv (toQuat (smul a v)) (NumberTheory.Quat.mul (NumberTheory.Quat.ofReal a) (toQuat v)) :=
    let ρ := Ring.env Real.cring [a, v.x, v.y, v.z]
    ⟨Ring.eqv_of_check Real.cring ρ 0 (Ring.v 0 * 0 + -(0 * Ring.v 1) + -(0 * Ring.v 2) + -(0 * Ring.v 3)) rfl,
     Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 1) (Ring.v 0 * Ring.v 1 + 0 * 0 + 0 * Ring.v 3 + -(0 * Ring.v 2)) rfl,
     Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 2) (Ring.v 0 * Ring.v 2 + -(0 * Ring.v 3) + 0 * 0 + 0 * Ring.v 1) rfl,
     Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 3) (Ring.v 0 * Ring.v 3 + 0 * Ring.v 2 + -(0 * Ring.v 1) + 0 * 0) rfl⟩
  have e' : ∀ X : NumberTheory.Quat, NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (NumberTheory.Quat.ofReal a) X)
      ⟨Real.mul a X.a, Real.mul a X.b, Real.mul a X.c, Real.mul a X.d⟩ := fun X =>
    let ρ := Ring.env Real.cring [a, X.a, X.b, X.c, X.d]
    ⟨Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 1 + -(0 * Ring.v 2) + -(0 * Ring.v 3) + -(0 * Ring.v 4)) (Ring.v 0 * Ring.v 1) rfl,
     Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 2 + 0 * Ring.v 1 + 0 * Ring.v 4 + -(0 * Ring.v 3)) (Ring.v 0 * Ring.v 2) rfl,
     Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 3 + -(0 * Ring.v 4) + 0 * Ring.v 1 + 0 * Ring.v 2) (Ring.v 0 * Ring.v 3) rfl,
     Ring.eqv_of_check Real.cring ρ (Ring.v 0 * Ring.v 4 + 0 * Ring.v 3 + -(0 * Ring.v 2) + 0 * Ring.v 1) (Ring.v 0 * Ring.v 4) rfl⟩
  have h : NumberTheory.Quat.Eqv (conjAct q (smul a v)) (NumberTheory.Quat.mul (NumberTheory.Quat.ofReal a) (conjAct q v)) :=
    NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl q) e)
        (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_assoc _ _ _))
          (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.ofReal_mul_comm a q))
            (NumberTheory.Quat.eqv_refl _)) (NumberTheory.Quat.mul_assoc _ _ _)))) (NumberTheory.Quat.eqv_refl _))
      (NumberTheory.Quat.mul_assoc _ _ _)
  (NumberTheory.Quat.eqv_trans h (e' (conjAct q v))).2

/-- Rotations respect equality of vectors and of quaternions. -/
theorem rot_congr {q q' : Quat} {v v' : Vec3} (hq : NumberTheory.Quat.Eqv q q') (hv : Eqv v v') :
    Eqv (rot q v) (rot q' v') :=
  (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_congr hq ((toQuat_eqv_iff v v').2 hv)) (Quat.conj_congr hq)).2

theorem conj_mul (p q : Quat) : NumberTheory.Quat.Eqv (Quat.conj (NumberTheory.Quat.mul p q))
    (NumberTheory.Quat.mul (Quat.conj q) (Quat.conj p)) :=
  NumberTheory.Quat.eqv_of_check (Quat.env2 p q)
    (Quat.conjE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 4)))
    (NumberTheory.Quat.mulE (Quat.conjE (NumberTheory.Quat.vq 4)) (Quat.conjE (NumberTheory.Quat.vq 0))) rfl rfl rfl rfl

/-- **The rotation by a product is the composite of the rotations.** -/
theorem rot_mul (p q : Quat) (v : Vec3) : Eqv (rot (NumberTheory.Quat.mul p q) v) (rot p (rot q v)) := by
  open NumberTheory.Quat in
  exact (eqv_trans (mul_congr (eqv_refl _) (conj_mul p q)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_congr (eqv_trans (mul_congr (mul_assoc _ _ _) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_congr (eqv_refl p) (eqv_symm (toQuat_rot q v))))) (eqv_refl _)))).2

theorem rot_one (v : Vec3) : Eqv (rot NumberTheory.Quat.one v) v :=
  (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.one_mul _)
    (show NumberTheory.Quat.Eqv (Quat.conj NumberTheory.Quat.one) NumberTheory.Quat.one from
      ⟨Real.eqv_refl _, Ring.CRing.neg_zero Real.cring, Ring.CRing.neg_zero Real.cring, Ring.CRing.neg_zero Real.cring⟩))
    (NumberTheory.Quat.mul_one (toQuat v))).2

/-- The rotation by the conjugate undoes the rotation. -/
theorem rot_conj_rot {q : Quat} (hq : Quat.NormOne q) (v : Vec3) : Eqv (rot (Quat.conj q) (rot q v)) v :=
  have h1 := rot_mul (Quat.conj q) q v
  have h2 : Eqv (rot (NumberTheory.Quat.mul (Quat.conj q) q) v) (rot NumberTheory.Quat.one v) :=
    rot_congr (conj_mul_self hq) ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
  have h3 := rot_one v
  ⟨Real.eqv_trans (Real.eqv_symm h1.1) (Real.eqv_trans h2.1 h3.1),
   Real.eqv_trans (Real.eqv_symm h1.2.1) (Real.eqv_trans h2.2.1 h3.2.1),
   Real.eqv_trans (Real.eqv_symm h1.2.2) (Real.eqv_trans h2.2.2 h3.2.2)⟩

end Vec3

end Geometry
