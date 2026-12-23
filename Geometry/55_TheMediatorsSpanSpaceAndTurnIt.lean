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
  exactly the mediators (`Vec3.mul_self_iff`, module 45).
* **Rotations of space** (`Vec3.rot`): `v ↦ q v q̄` for `|q|² = 1` keeps space (real part `0`,
  `Vec3.rot_real`), preserves length (`Vec3.dot_rot`) and sums (`Vec3.rot_add`), and moves the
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

end Vec3

end Geometry
