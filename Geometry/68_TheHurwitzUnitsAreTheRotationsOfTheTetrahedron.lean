import Geometry.«67_DoublingGivesNegationItsMiddle»

/-!
# 68 — The Hurwitz units are the rotations of the tetrahedron

(Title approved by the author 2026-12-23.) No axioms.

* **A rotation of space** (`Vec3.IsRotation`) is a map that respects equality, sums and real multiples and keeps
  the dot product (lengths and angles) and the cross product (orientation). Every unit quaternion gives one
  (`Vec3.rot_isRotation`, module 55).
* **Two rotations that agree at two different vertices of the tetrahedron agree everywhere**
  (`Hurwitz.agree_any`): for `(1, 1, 1)` and `(1, −1, −1)` because these and their cross product span space
  (`Vec3.eqv_of_agree`), and some unit carries these two to any other two.
* **The rotations of the tetrahedron are exactly the Hurwitz units** (`Hurwitz.tet_rotation_iff`): a rotation of
  space carries the vertices of `T` to vertices of `T` iff it is `v ↦ q v q̄` for one of the 24 units of module
  60, now over the reals.
* **Two units for each** (`Hurwitz.units_two_to_one`): two units give the same rotation iff they are equal or
  opposite. This holds for all unit quaternions (`Vec3.rot_eq_iff`): the only ones turning nothing are `±1`
  (`Vec3.rot_trivial_iff`).
-/

namespace Geometry

open NumberTheory

namespace Vec3

/-- A rotation of space: linear, keeping the dot product and the cross product. -/
structure IsRotation (f : Vec3 → Vec3) : Prop where
  congr : ∀ {v w}, Eqv v w → Eqv (f v) (f w)
  add : ∀ v w, Eqv (f (Vec3.add v w)) (Vec3.add (f v) (f w))
  smul : ∀ a v, Eqv (f (Vec3.smul a v)) (Vec3.smul a (f v))
  dot : ∀ v w, Real.Eqv (Vec3.dot (f v) (f w)) (Vec3.dot v w)
  cross : ∀ v w, Eqv (Vec3.cross (f v) (f w)) (f (Vec3.cross v w))

theorem eqv_refl (v : Vec3) : Eqv v v := ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
theorem eqv_symm {v w : Vec3} (h : Eqv v w) : Eqv w v :=
  ⟨Real.eqv_symm h.1, Real.eqv_symm h.2.1, Real.eqv_symm h.2.2⟩
theorem eqv_trans {u v w : Vec3} (h : Eqv u v) (h' : Eqv v w) : Eqv u w :=
  ⟨Real.eqv_trans h.1 h'.1, Real.eqv_trans h.2.1 h'.2.1, Real.eqv_trans h.2.2 h'.2.2⟩

theorem add_congr {v v' w w' : Vec3} (h : Eqv v v') (h' : Eqv w w') : Eqv (add v w) (add v' w') :=
  ⟨Real.add_congr h.1 h'.1, Real.add_congr h.2.1 h'.2.1, Real.add_congr h.2.2 h'.2.2⟩
theorem smul_congr (a : Real) {v v' : Vec3} (h : Eqv v v') : Eqv (smul a v) (smul a v') :=
  ⟨Real.mul_congr (Real.eqv_refl _) h.1, Real.mul_congr (Real.eqv_refl _) h.2.1, Real.mul_congr (Real.eqv_refl _) h.2.2⟩
theorem dot_congr {v v' w w' : Vec3} (h : Eqv v v') (h' : Eqv w w') : Real.Eqv (dot v w) (dot v' w') :=
  Real.add_congr (Real.add_congr (Real.mul_congr h.1 h'.1) (Real.mul_congr h.2.1 h'.2.1)) (Real.mul_congr h.2.2 h'.2.2)
theorem cross_congr {v v' w w' : Vec3} (h : Eqv v v') (h' : Eqv w w') : Eqv (cross v w) (cross v' w') :=
  ⟨Real.add_congr (Real.mul_congr h.2.1 h'.2.2) (Real.neg_congr (Real.mul_congr h.2.2 h'.2.1)),
   Real.add_congr (Real.mul_congr h.2.2 h'.1) (Real.neg_congr (Real.mul_congr h.1 h'.2.2)),
   Real.add_congr (Real.mul_congr h.1 h'.2.1) (Real.neg_congr (Real.mul_congr h.2.1 h'.1))⟩

/-- **Every unit quaternion gives a rotation.** -/
theorem rot_isRotation {q : Quat} (hq : Quat.NormOne q) : IsRotation (rot q) where
  congr h := rot_congr (NumberTheory.Quat.eqv_refl q) h
  add := rot_add q
  smul := rot_smul q
  dot := rot_dot hq
  cross := rot_cross hq

/-- Rotations compose. -/
theorem comp_isRotation {f g : Vec3 → Vec3} (hf : IsRotation f) (hg : IsRotation g) :
    IsRotation (fun v => f (g v)) where
  congr h := hf.congr (hg.congr h)
  add v w := eqv_trans (hf.congr (hg.add v w)) (hf.add _ _)
  smul a v := eqv_trans (hf.congr (hg.smul a v)) (hf.smul a _)
  dot v w := Real.eqv_trans (hf.dot (g v) (g w)) (hg.dot v w)
  cross v w := eqv_trans (hf.cross (g v) (g w)) (hf.congr (hg.cross v w))

theorem id_isRotation : IsRotation (fun v => v) where
  congr h := h
  add _ _ := eqv_refl _
  smul _ _ := eqv_refl _
  dot _ _ := Real.eqv_refl _
  cross _ _ := eqv_refl _

/-! ## Two vertices and their cross product span space -/

/-- The vertices `(1, 1, 1)` and `(1, −1, −1)` of the tetrahedron. -/
def T0 : Vec3 := ⟨Real.one, Real.one, Real.one⟩
def T1 : Vec3 := ⟨Real.one, Real.neg Real.one, Real.neg Real.one⟩

/-- `1/4`. -/
def Qr : Real := Real.ofRat (SFrac.mul SFrac.half SFrac.half)

theorem four_Qr : Real.Eqv (Real.mul (Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one)) Qr) Real.one :=
  Real.eqv_of_pointwise fun _ => rfl

def cA (v : Vec3) : Real := Real.mul Qr (Real.add (Real.add v.x v.x) (Real.add v.y v.z))
def cB (v : Vec3) : Real := Real.mul Qr (Real.add (Real.add v.x v.x) (Real.neg (Real.add v.y v.z)))
def cC (v : Vec3) : Real := Real.mul Qr (Real.add v.y (Real.neg v.z))

theorem span (v : Vec3) :
    Eqv v (add (add (smul (cA v) T0) (smul (cB v) T1)) (smul (cC v) (cross T0 T1))) := by
  have key : ∀ {u e : Real}, Real.Eqv e (Real.mul u (Real.mul
      (Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one)) Qr)) → Real.Eqv u e := fun {u e} h =>
    Real.eqv_symm (Real.eqv_trans h (Real.eqv_trans (Real.mul_congr (Real.eqv_refl u) four_Qr) (Real.mul_one u)))
  let ρ := Ring.env Real.cring [v.x, v.y, v.z, Qr]
  exact ⟨key (Ring.eqv_of_check Real.cring ρ
      (Ring.v 3 * ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 2)) * 1 + Ring.v 3 * ((Ring.v 0 + Ring.v 0) + -(Ring.v 1 + Ring.v 2)) * 1
        + Ring.v 3 * (Ring.v 1 + -Ring.v 2) * (1 * -1 + -(1 * -1)))
      (Ring.v 0 * (((1 + 1) + (1 + 1)) * Ring.v 3)) rfl),
    key (Ring.eqv_of_check Real.cring ρ
      (Ring.v 3 * ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 2)) * 1 + Ring.v 3 * ((Ring.v 0 + Ring.v 0) + -(Ring.v 1 + Ring.v 2)) * -1
        + Ring.v 3 * (Ring.v 1 + -Ring.v 2) * (1 * 1 + -(1 * -1)))
      (Ring.v 1 * (((1 + 1) + (1 + 1)) * Ring.v 3)) rfl),
    key (Ring.eqv_of_check Real.cring ρ
      (Ring.v 3 * ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 2)) * 1 + Ring.v 3 * ((Ring.v 0 + Ring.v 0) + -(Ring.v 1 + Ring.v 2)) * -1
        + Ring.v 3 * (Ring.v 1 + -Ring.v 2) * (1 * -1 + -(1 * 1)))
      (Ring.v 2 * (((1 + 1) + (1 + 1)) * Ring.v 3)) rfl)⟩

theorem rotation_combo {f : Vec3 → Vec3} (hf : IsRotation f) (a b c : Real) (u v w : Vec3) :
    Eqv (f (add (add (smul a u) (smul b v)) (smul c w)))
      (add (add (smul a (f u)) (smul b (f v))) (smul c (f w))) :=
  eqv_trans (hf.add (add (smul a u) (smul b v)) (smul c w))
    (add_congr (eqv_trans (hf.add (smul a u) (smul b v)) (add_congr (hf.smul a u) (hf.smul b v))) (hf.smul c w))

/-- **Two rotations that agree at the two vertices agree everywhere.** -/
theorem eqv_of_agree {f g : Vec3 → Vec3} (hf : IsRotation f) (hg : IsRotation g) (h0 : Eqv (f T0) (g T0))
    (h1 : Eqv (f T1) (g T1)) (v : Vec3) : Eqv (f v) (g v) :=
  have hc : Eqv (f (cross T0 T1)) (g (cross T0 T1)) :=
    eqv_trans (eqv_symm (hf.cross T0 T1)) (eqv_trans (cross_congr h0 h1) (hg.cross T0 T1))
  eqv_trans (hf.congr (span v)) (eqv_trans (rotation_combo hf (cA v) (cB v) (cC v) T0 T1 (cross T0 T1))
    (eqv_trans (add_congr (add_congr (smul_congr _ h0) (smul_congr _ h1)) (smul_congr _ hc))
      (eqv_trans (eqv_symm (rotation_combo hg (cA v) (cB v) (cC v) T0 T1 (cross T0 T1))) (hg.congr (eqv_symm (span v))))))

/-! ## The unit quaternions that turn nothing are `±1` -/

/-- A real with square `1` is `1` or `−1`. -/
theorem real_sq_one {a : Real} (h : Real.Eqv (Real.mul a a) Real.one) :
    Real.Eqv a Real.one ∨ Real.Eqv a (Real.neg Real.one) := by
  have hp : Real.Eqv (Real.mul (Real.add a (Real.neg Real.one)) (Real.add a Real.one)) Real.zero :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) ((Ring.v 0 + -1) * (Ring.v 0 + 1))
      (Ring.v 0 * Ring.v 0 + -1) rfl) (Real.eqv_trans (Real.add_congr h (Real.eqv_refl _)) (Real.add_neg _))
  have hap : Real.Apart a Real.zero := Real.apart_zero_of_mul_eqv_one h
  cases hap with
  | inl hneg =>
    refine Or.inr ?_
    have hq : Real.Lt (Real.add a (Real.neg Real.one)) Real.zero :=
      Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) ((0 + -Ring.v 0) + 1) (0 + -(Ring.v 0 + -1)) rfl)
        (Real.pos_add_nonneg hneg Real.nonNeg_one)
    obtain ⟨c, hc⟩ := Real.exists_inv_of_apart_zero (Or.inl hq)
    have hz := Quat.eqv_zero_of_mul_eqv_zero (Real.eqv_trans (Real.mul_comm _ _) hp) hc
    exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) (Ring.v 0) ((Ring.v 0 + 1) + -1) rfl)
      (Real.eqv_trans (Real.add_congr hz (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _))
  | inr hpos =>
    refine Or.inl ?_
    have hq : Real.Lt Real.zero (Real.add a Real.one) :=
      Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) ((Ring.v 0 + -0) + 1) ((Ring.v 0 + 1) + -0) rfl)
        (Real.pos_add_nonneg hpos Real.nonNeg_one)
    obtain ⟨c, hc⟩ := Real.exists_inv_of_apart_zero (Or.inr hq)
    have hz := Quat.eqv_zero_of_mul_eqv_zero hp hc
    exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) (Ring.v 0) ((Ring.v 0 + -1) + 1) rfl)
      (Real.eqv_trans (Real.add_congr hz (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _))

/-- The `i`-component of `q i q̄`, and the `j`-component of `q j q̄`. -/
theorem rot_e1_x (q : Quat) : Real.Eqv (rot q e1).x
    (Real.add (Quat.nsq q) (Real.neg (Real.add (Real.add (Real.mul q.c q.c) (Real.mul q.d q.d))
      (Real.add (Real.mul q.c q.c) (Real.mul q.d q.d))))) := by
  have e : (NumberTheory.Quat.evalQ (Ring.env Real.cring [q.a, q.b, q.c, q.d])
      (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) ⟨Ring.Expr.zero, Ring.Expr.one, Ring.Expr.zero, Ring.Expr.zero⟩)
        (Quat.conjE (NumberTheory.Quat.vq 0)))).b = (rot q e1).x := by
    rw [Quat.evalQ_mulE, Quat.evalQ_mulE, Quat.evalQ_conjE]; rfl
  rw [← e]
  exact Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d]) _
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)
      + -((Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) + (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3))) rfl

theorem rot_e2_y (q : Quat) : Real.Eqv (rot q e2).y
    (Real.add (Quat.nsq q) (Real.neg (Real.add (Real.add (Real.mul q.b q.b) (Real.mul q.d q.d))
      (Real.add (Real.mul q.b q.b) (Real.mul q.d q.d))))) := by
  have e : (NumberTheory.Quat.evalQ (Ring.env Real.cring [q.a, q.b, q.c, q.d])
      (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) ⟨Ring.Expr.zero, Ring.Expr.zero, Ring.Expr.one, Ring.Expr.zero⟩)
        (Quat.conjE (NumberTheory.Quat.vq 0)))).c = (rot q e2).y := by
    rw [Quat.evalQ_mulE, Quat.evalQ_mulE, Quat.evalQ_conjE]; rfl
  rw [← e]
  exact Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a, q.b, q.c, q.d]) _
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)
      + -((Ring.v 1 * Ring.v 1 + Ring.v 3 * Ring.v 3) + (Ring.v 1 * Ring.v 1 + Ring.v 3 * Ring.v 3))) rfl

/-- `1 = 1 − 2 s` gives `s = 0`. -/
theorem zero_of_one_sub {N X s : Real} (hN : Real.Eqv N Real.one) (h1 : Real.Eqv X Real.one)
    (h : Real.Eqv X (Real.add N (Real.neg (Real.add s s)))) : Real.Eqv s Real.zero :=
  Quat.eqv_zero_of_add_self (Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, N]) (Ring.v 0 + Ring.v 0) (Ring.v 1 + -(Ring.v 1 + -(Ring.v 0 + Ring.v 0))) rfl)
    (Real.eqv_trans (Real.add_congr hN (Real.neg_congr (Real.eqv_trans (Real.eqv_symm h) h1))) (Real.add_neg _)))

/-- **A unit quaternion turns nothing iff it is `1` or `−1`.** -/
theorem rot_trivial_iff {q : Quat} (hq : Quat.NormOne q) :
    (∀ v, Eqv (rot q v) v) ↔
      NumberTheory.Quat.Eqv q NumberTheory.Quat.one ∨ NumberTheory.Quat.Eqv q (NumberTheory.Quat.neg NumberTheory.Quat.one) := by
  constructor
  · intro h
    have s1 := zero_of_one_sub hq (h e1).1 (rot_e1_x q)
    have s2 := zero_of_one_sub hq (h e2).2.1 (rot_e2_y q)
    have hc := Quat.eqv_zero_of_sq_add_sq s1
    have hd := Quat.eqv_zero_of_sq_add_sq (Real.eqv_trans (Real.add_comm _ _) s1)
    have hb := Quat.eqv_zero_of_sq_add_sq s2
    have ha : Real.Eqv (Real.mul q.a q.a) Real.one :=
      Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.add_congr (Real.eqv_refl _)
          (Real.mul_congr hb hb)) (Real.mul_congr hc hc)) (Real.mul_congr hd hd))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a]) (Ring.v 0 * Ring.v 0 + 0 * 0 + 0 * 0 + 0 * 0) (Ring.v 0 * Ring.v 0) rfl))) hq
    have nz : ∀ {x : Real}, Real.Eqv x Real.zero → Real.Eqv x (Real.neg Real.zero) := fun hx =>
      Real.eqv_trans hx (Real.eqv_symm (Ring.CRing.neg_zero Real.cring))
    exact (real_sq_one ha).elim (fun h => Or.inl ⟨h, hb, hc, hd⟩) (fun h => Or.inr ⟨h, nz hb, nz hc, nz hd⟩)
  · intro h v
    have h1 := rot_one v
    refine h.elim (fun h => eqv_trans (rot_congr h (eqv_refl v)) h1) (fun h => eqv_trans (rot_congr h (eqv_refl v)) ?_)
    refine eqv_trans ?_ h1
    let ρ := Ring.env Real.cring [v.x, v.y, v.z]
    let E := fun (s : Ring.Expr) => NumberTheory.Quat.mulE (NumberTheory.Quat.mulE ⟨s, s * 0, s * 0, s * 0⟩
      ⟨Ring.Expr.zero, Ring.v 0, Ring.v 1, Ring.v 2⟩) (Quat.conjE ⟨s, s * 0, s * 0, s * 0⟩)
    exact ⟨Ring.eqv_of_check Real.cring ρ (((-1 * 0 + -(-0 * Ring.v 0) + -(-0 * Ring.v 1) + -(-0 * Ring.v 2)) * -(-0) + (-1 * Ring.v 0 + -0 * 0 + -0 * Ring.v 2 + -(-0 * Ring.v 1)) * -1 + (-1 * Ring.v 1 + -(-0 * Ring.v 2) + -0 * 0 + -0 * Ring.v 0) * -(-0) + -((-1 * Ring.v 2 + -0 * Ring.v 1 + -(-0 * Ring.v 0) + -0 * 0) * -(-0))))
        (((1 * 0 + -(0 * Ring.v 0) + -(0 * Ring.v 1) + -(0 * Ring.v 2)) * -0 + (1 * Ring.v 0 + 0 * 0 + 0 * Ring.v 2 + -(0 * Ring.v 1)) * 1 + (1 * Ring.v 1 + -(0 * Ring.v 2) + 0 * 0 + 0 * Ring.v 0) * -0 + -((1 * Ring.v 2 + 0 * Ring.v 1 + -(0 * Ring.v 0) + 0 * 0) * -0))) rfl,
      Ring.eqv_of_check Real.cring ρ (((-1 * 0 + -(-0 * Ring.v 0) + -(-0 * Ring.v 1) + -(-0 * Ring.v 2)) * -(-0) + -((-1 * Ring.v 0 + -0 * 0 + -0 * Ring.v 2 + -(-0 * Ring.v 1)) * -(-0)) + (-1 * Ring.v 1 + -(-0 * Ring.v 2) + -0 * 0 + -0 * Ring.v 0) * -1 + (-1 * Ring.v 2 + -0 * Ring.v 1 + -(-0 * Ring.v 0) + -0 * 0) * -(-0)))
        (((1 * 0 + -(0 * Ring.v 0) + -(0 * Ring.v 1) + -(0 * Ring.v 2)) * -0 + -((1 * Ring.v 0 + 0 * 0 + 0 * Ring.v 2 + -(0 * Ring.v 1)) * -0) + (1 * Ring.v 1 + -(0 * Ring.v 2) + 0 * 0 + 0 * Ring.v 0) * 1 + (1 * Ring.v 2 + 0 * Ring.v 1 + -(0 * Ring.v 0) + 0 * 0) * -0)) rfl,
      Ring.eqv_of_check Real.cring ρ (((-1 * 0 + -(-0 * Ring.v 0) + -(-0 * Ring.v 1) + -(-0 * Ring.v 2)) * -(-0) + (-1 * Ring.v 0 + -0 * 0 + -0 * Ring.v 2 + -(-0 * Ring.v 1)) * -(-0) + -((-1 * Ring.v 1 + -(-0 * Ring.v 2) + -0 * 0 + -0 * Ring.v 0) * -(-0)) + (-1 * Ring.v 2 + -0 * Ring.v 1 + -(-0 * Ring.v 0) + -0 * 0) * -1))
        (((1 * 0 + -(0 * Ring.v 0) + -(0 * Ring.v 1) + -(0 * Ring.v 2)) * -0 + (1 * Ring.v 0 + 0 * 0 + 0 * Ring.v 2 + -(0 * Ring.v 1)) * -0 + -((1 * Ring.v 1 + -(0 * Ring.v 2) + 0 * 0 + 0 * Ring.v 0) * -0) + (1 * Ring.v 2 + 0 * Ring.v 1 + -(0 * Ring.v 0) + 0 * 0) * 1)) rfl⟩

theorem normOne_conj {q : Quat} (hq : Quat.NormOne q) : Quat.NormOne (Quat.conj q) :=
  Real.eqv_trans (nsq_conj q) hq

theorem normOne_mul {p q : Quat} (hp : Quat.NormOne p) (hq : Quat.NormOne q) : Quat.NormOne (NumberTheory.Quat.mul p q) :=
  Real.eqv_trans (Quat.nsq_mul p q) (Quat.mul_eqv_one hp hq)

theorem mul_conj_self {q : Quat} (hq : Quat.NormOne q) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q (Quat.conj q)) NumberTheory.Quat.one :=
  NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_one _))
    (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_assoc _ _ _)
      (NumberTheory.Quat.eqv_trans (Quat.mul_conj_mul q NumberTheory.Quat.one) (Quat.smul_eqv_of_eqv_one hq _)))

theorem mul_neg_oneQ (q : Quat) : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q (NumberTheory.Quat.neg NumberTheory.Quat.one))
    (NumberTheory.Quat.neg q) :=
  let ρ := Ring.env Real.cring [q.a, q.b, q.c, q.d]
  ⟨Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -1 + -(Ring.v 1 * -0) + -(Ring.v 2 * -0) + -(Ring.v 3 * -0)) (-Ring.v 0) rfl,
   Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -0 + Ring.v 1 * -1 + Ring.v 2 * -0 + -(Ring.v 3 * -0)) (-Ring.v 1) rfl,
   Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -0 + -(Ring.v 1 * -0) + Ring.v 2 * -1 + Ring.v 3 * -0) (-Ring.v 2) rfl,
   Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -0 + Ring.v 1 * -0 + -(Ring.v 2 * -0) + Ring.v 3 * -1) (-Ring.v 3) rfl⟩

/-- **Two unit quaternions give the same rotation iff they are equal or opposite.** -/
theorem rot_eq_iff {p q : Quat} (hp : Quat.NormOne p) (hq : Quat.NormOne q) :
    (∀ v, Eqv (rot p v) (rot q v)) ↔
      NumberTheory.Quat.Eqv p q ∨ NumberTheory.Quat.Eqv p (NumberTheory.Quat.neg q) := by
  -- `p = q (q̄ p)`
  have hback : NumberTheory.Quat.Eqv p (NumberTheory.Quat.mul q (NumberTheory.Quat.mul (Quat.conj q) p)) :=
    NumberTheory.Quat.eqv_symm (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_assoc _ _ _))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (mul_conj_self hq) (NumberTheory.Quat.eqv_refl p))
        (NumberTheory.Quat.one_mul p)))
  constructor
  · intro h
    have ht : ∀ v, Eqv (rot (NumberTheory.Quat.mul (Quat.conj q) p) v) v := fun v =>
      eqv_trans (rot_mul (Quat.conj q) p v) (eqv_trans (rot_congr (NumberTheory.Quat.eqv_refl _) (h v)) (rot_conj_rot hq v))
    exact ((rot_trivial_iff (normOne_mul (normOne_conj hq) hp)).1 ht).elim
      (fun e => Or.inl (NumberTheory.Quat.eqv_trans hback (NumberTheory.Quat.eqv_trans
        (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl q) e) (NumberTheory.Quat.mul_one q))))
      (fun e => Or.inr (NumberTheory.Quat.eqv_trans hback (NumberTheory.Quat.eqv_trans
        (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl q) e) (mul_neg_oneQ q))))
  · intro h v
    refine h.elim (fun e => rot_congr e (eqv_refl v)) (fun e => ?_)
    have hn1 : Quat.NormOne (NumberTheory.Quat.neg NumberTheory.Quat.one) :=
      Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 * -1 + -0 * -0 + -0 * -0 + -0 * -0) 1 rfl
    exact eqv_trans (rot_congr (NumberTheory.Quat.eqv_trans e (NumberTheory.Quat.eqv_symm (mul_neg_oneQ q))) (eqv_refl v))
      (eqv_trans (rot_mul q _ v) (rot_congr (NumberTheory.Quat.eqv_refl q)
        ((rot_trivial_iff hn1).2 (Or.inr (NumberTheory.Quat.eqv_refl _)) v)))

end Vec3

namespace Hurwitz

/-! ## The rational units in the real quaternions -/

/-- A rational quaternion as a real one. -/
def toQ (x : QQ) : Quat := ⟨Real.ofRat x.a, Real.ofRat x.b, Real.ofRat x.c, Real.ofRat x.d⟩

/-- Its imaginary part, as a vector of space. -/
def toV (x : QQ) : Vec3 := ⟨Real.ofRat x.b, Real.ofRat x.c, Real.ofRat x.d⟩

theorem toQ_mul (x y : QQ) : NumberTheory.Quat.Eqv (toQ (mul x y)) (NumberTheory.Quat.mul (toQ x) (toQ y)) :=
  ⟨Real.eqv_of_pointwise fun _ => SFrac.eqv_refl _, Real.eqv_of_pointwise fun _ => SFrac.eqv_refl _,
   Real.eqv_of_pointwise fun _ => SFrac.eqv_refl _, Real.eqv_of_pointwise fun _ => SFrac.eqv_refl _⟩

theorem toQ_conj (x : QQ) : NumberTheory.Quat.Eqv (toQ (conj x)) (Quat.conj (toQ x)) :=
  ⟨Real.eqv_refl _, Real.eqv_symm (Circle.ofRat_neg _), Real.eqv_symm (Circle.ofRat_neg _), Real.eqv_symm (Circle.ofRat_neg _)⟩

theorem toQ_neg (x : QQ) : NumberTheory.Quat.Eqv (toQ (neg x)) (NumberTheory.Quat.neg (toQ x)) :=
  ⟨Real.eqv_symm (Circle.ofRat_neg _), Real.eqv_symm (Circle.ofRat_neg _), Real.eqv_symm (Circle.ofRat_neg _),
   Real.eqv_symm (Circle.ofRat_neg _)⟩

theorem qB_iff (p q : SFrac) : Jitter.qB p q = true ↔ SFrac.Eqv p q := by
  show (match SFrac.decEqv p q with | isTrue _ => true | isFalse _ => false) = true ↔ _
  cases SFrac.decEqv p q with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun e => Bool.noConfusion e, fun e => absurd e h⟩

theorem qeq_iff (x y : QQ) : qeq x y = true ↔ NumberTheory.Quat.Eqv (toQ x) (toQ y) := by
  have t : ∀ {b c : Bool}, b = true → c = true → (b && c) = true := fun h h' => by rw [h, h']; rfl
  constructor
  · intro h
    have ⟨h3, hd⟩ := Squares.band_true h
    have ⟨h2, hc⟩ := Squares.band_true h3
    have ⟨ha, hb⟩ := Squares.band_true h2
    exact ⟨(Real.ofRat_eqv_iff _ _).2 ((qB_iff _ _).1 ha), (Real.ofRat_eqv_iff _ _).2 ((qB_iff _ _).1 hb),
      (Real.ofRat_eqv_iff _ _).2 ((qB_iff _ _).1 hc), (Real.ofRat_eqv_iff _ _).2 ((qB_iff _ _).1 hd)⟩
  · intro ⟨ha, hb, hc, hd⟩
    exact t (t (t ((qB_iff _ _).2 ((Real.ofRat_eqv_iff _ _).1 ha)) ((qB_iff _ _).2 ((Real.ofRat_eqv_iff _ _).1 hb)))
      ((qB_iff _ _).2 ((Real.ofRat_eqv_iff _ _).1 hc))) ((qB_iff _ _).2 ((Real.ofRat_eqv_iff _ _).1 hd))

/-- Turning a rational vector by a rational unit, computed in the rationals. -/
theorem rot_toV (q : QQ) {v : QQ} (hv : Real.Eqv (Real.ofRat v.a) Real.zero) :
    Vec3.Eqv (Vec3.rot (toQ q) (toV v)) (toV (rot q v)) :=
  have hv' : NumberTheory.Quat.Eqv (Vec3.toQuat (toV v)) (toQ v) :=
    ⟨Real.eqv_symm hv, Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
  (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_trans
      (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl (toQ q)) hv') (NumberTheory.Quat.eqv_symm (toQ_mul q v)))
      (NumberTheory.Quat.eqv_symm (toQ_conj q))) (NumberTheory.Quat.eqv_symm (toQ_mul (mul q v) (conj q)))).2

theorem all_of_mem {α : Type} {p : α → Bool} : ∀ {l : List α}, l.all p = true → ∀ {a}, a ∈ l → p a = true
  | [], _, _, h => absurd h Squares.not_mem_nil
  | b :: l, hl, a, h => by
    have ⟨h1, h2⟩ := Squares.band_true (show (p b && l.all p) = true from hl)
    exact (Squares.mem_cons_iff.1 h).elim (fun e => e ▸ h1) (fun h' => all_of_mem h2 h')

/-- The units have norm `1`. -/
theorem normOne_toQ {q : QQ} (hq : q ∈ units) : Quat.NormOne (toQ q) :=
  Real.eqv_trans (Real.eqv_symm (Real.eqv_of_pointwise fun _ => SFrac.eqv_refl _ :
      Real.Eqv (Real.ofRat (nsq q)) (Quat.nsq (toQ q))))
    ((Real.ofRat_eqv_iff _ _).2 ((qB_iff _ _).1 (all_of_mem units_group.2.2.1 hq)))

/-! ## The rotations of the tetrahedron -/

/-- `v` is a vertex of the tetrahedron `T` (module 56, `tet_tetra`). -/
def IsVertex (v : Vec3) : Prop := ∃ w, w ∈ tet ∧ Vec3.Eqv v (toV w)

theorem isVertex_def (v : Vec3) : IsVertex v = ∃ w, w ∈ tet ∧ Vec3.Eqv v (toV w) := rfl

def t0 : QQ := ⟨SFrac.zero, SFrac.one, SFrac.one, SFrac.one⟩
def t1 : QQ := ⟨SFrac.zero, SFrac.one, SFrac.neg SFrac.one, SFrac.neg SFrac.one⟩

theorem tet_real : tet.all (fun v => Jitter.qB v.a SFrac.zero) = true := rfl

/-- Any two distinct vertices are where some unit takes the first two. -/
theorem units_reach : tet.all (fun a => tet.all fun b => qeq a b ||
    units.any fun q => qeq (rot q t0) a && qeq (rot q t1) b) = true := rfl

theorem T0_eqv : Vec3.Eqv Vec3.T0 (toV t0) := ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
theorem T1_eqv : Vec3.Eqv Vec3.T1 (toV t1) := ⟨Real.eqv_refl _, Circle.ofRat_neg _, Circle.ofRat_neg _⟩

/-- The two vertices are not at the same place: `v · v = 3` and `v · w = −1`. -/
theorem dot_T : ¬ Real.Eqv (Vec3.dot Vec3.T0 Vec3.T1) (Vec3.dot Vec3.T0 Vec3.T0) := fun h =>
  have id4 : Real.Eqv (Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one))
      (Real.add (Vec3.dot Vec3.T0 Vec3.T0) (Real.neg (Vec3.dot Vec3.T0 Vec3.T1))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) ((1 + 1) + (1 + 1))
      ((1 * 1 + 1 * 1 + 1 * 1) + -(1 * 1 + 1 * -1 + 1 * -1)) rfl
  have z : Real.Eqv (Real.add (Vec3.dot Vec3.T0 Vec3.T0) (Real.neg (Vec3.dot Vec3.T0 Vec3.T1))) Real.zero :=
    Real.eqv_trans (Real.add_congr (Real.eqv_refl (Vec3.dot Vec3.T0 Vec3.T0)) (Real.neg_congr h))
      (Real.add_neg (Vec3.dot Vec3.T0 Vec3.T0))
  have z4 := Real.eqv_trans id4 z
  have m0 := Real.eqv_trans (Real.mul_congr z4 (Real.eqv_refl Vec3.Qr)) (Ring.CRing.zero_mul Real.cring Vec3.Qr)
  Real.zero_ne_one (Real.eqv_symm (Real.eqv_trans (Real.eqv_symm Vec3.four_Qr) m0))

theorem or_right {a b : Bool} (h : a = false) (h' : (a || b) = true) : b = true := by subst h; exact h'

theorem toV_of_qeq {a b : QQ} (h : qeq a b = true) : Vec3.Eqv (toV a) (toV b) :=
  have h' := (qeq_iff a b).1 h
  ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩

/-- A rotation keeps the two vertices apart. -/
theorem rotation_apart {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) : ¬ Vec3.Eqv (f Vec3.T1) (f Vec3.T0) := fun e =>
  have d1 : Real.Eqv (Vec3.dot (f Vec3.T0) (f Vec3.T1)) (Vec3.dot Vec3.T0 Vec3.T1) := hf.dot Vec3.T0 Vec3.T1
  have d2 : Real.Eqv (Vec3.dot (f Vec3.T0) (f Vec3.T0)) (Vec3.dot Vec3.T0 Vec3.T0) := hf.dot Vec3.T0 Vec3.T0
  have d3 : Real.Eqv (Vec3.dot (f Vec3.T0) (f Vec3.T1)) (Vec3.dot (f Vec3.T0) (f Vec3.T0)) :=
    Vec3.dot_congr (Vec3.eqv_refl (f Vec3.T0)) e
  dot_T (Real.eqv_trans (Real.eqv_symm d1) (Real.eqv_trans d3 d2))

/-- Some unit takes the first two vertices to `a` and `b`. -/
theorem exists_unit {a b : QQ} (ha : a ∈ tet) (hb : b ∈ tet) (hab : qeq a b = false) :
    ∃ q, q ∈ units ∧ qeq (rot q t0) a = true ∧ qeq (rot q t1) b = true :=
  let ⟨q, hq, h⟩ := Four.any_true (fun q => qeq (rot q t0) a && qeq (rot q t1) b)
    (or_right hab (all_of_mem (all_of_mem units_reach ha) hb))
  ⟨q, hq, Squares.band_true h⟩

theorem rot_vertex (q : QQ) {T : Vec3} {t a : QQ} (h0 : Real.Eqv (Real.ofRat t.a) Real.zero) (hT : Vec3.Eqv T (toV t))
    (h : qeq (rot q t) a = true) : Vec3.Eqv (Vec3.rot (toQ q) T) (toV a) :=
  Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_refl (toQ q)) hT)
    (Vec3.eqv_trans (rot_toV q h0) ((qeq_iff (rot q t) a).1 h).2)

/-- **Two rotations that agree at two different vertices agree everywhere.** -/
theorem agree_any {f g : Vec3 → Vec3} (hf : Vec3.IsRotation f) (hg : Vec3.IsRotation g) {v w : Vec3}
    (hv : IsVertex v) (hw : IsVertex w) (hne : ¬ Vec3.Eqv v w)
    (e1 : Vec3.Eqv (f v) (g v)) (e2 : Vec3.Eqv (f w) (g w)) (x : Vec3) : Vec3.Eqv (f x) (g x) := by
  obtain ⟨a, ha, ea⟩ := hv
  obtain ⟨b, hb, eb⟩ := hw
  cases hq : qeq a b with
  | true => exact absurd (Vec3.eqv_trans ea (Vec3.eqv_trans (toV_of_qeq hq) (Vec3.eqv_symm eb))) hne
  | false =>
    obtain ⟨q, hqm, q0, q1⟩ := exists_unit ha hb hq
    have hn := normOne_toQ hqm
    have r := Vec3.rot_isRotation hn
    have r0 := Vec3.eqv_trans (rot_vertex q (Real.eqv_refl _ : Real.Eqv (Real.ofRat t0.a) Real.zero) T0_eqv q0) (Vec3.eqv_symm ea)
    have r1 := Vec3.eqv_trans (rot_vertex q (Real.eqv_refl _ : Real.Eqv (Real.ofRat t1.a) Real.zero) T1_eqv q1) (Vec3.eqv_symm eb)
    have h := Vec3.eqv_of_agree (Vec3.comp_isRotation hf r) (Vec3.comp_isRotation hg r)
      (Vec3.eqv_trans (hf.congr r0) (Vec3.eqv_trans e1 (Vec3.eqv_symm (hg.congr r0))))
      (Vec3.eqv_trans (hf.congr r1) (Vec3.eqv_trans e2 (Vec3.eqv_symm (hg.congr r1))))
      (Vec3.rot (Quat.conj (toQ q)) x)
    have back : Vec3.Eqv (Vec3.rot (toQ q) (Vec3.rot (Quat.conj (toQ q)) x)) x :=
      Vec3.eqv_trans (Vec3.eqv_symm (Vec3.rot_mul (toQ q) (Quat.conj (toQ q)) x))
        (Vec3.eqv_trans (Vec3.rot_congr (Vec3.mul_conj_self hn) (Vec3.eqv_refl x)) (Vec3.rot_one x))
    exact Vec3.eqv_trans (hf.congr (Vec3.eqv_symm back)) (Vec3.eqv_trans h (hg.congr back))

/-- **The rotations of the tetrahedron are exactly the Hurwitz units**: a rotation of space carries vertices
to vertices iff it is `v ↦ q v q̄` for one of the 24 units. -/
theorem tet_rotation_iff {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) :
    (∀ v, IsVertex v → IsVertex (f v)) ↔ ∃ q, q ∈ units ∧ ∀ v, Vec3.Eqv (f v) (Vec3.rot (toQ q) v) := by
  have h00 : Real.Eqv (Real.ofRat t0.a) Real.zero := Real.eqv_refl _
  have h10 : Real.Eqv (Real.ofRat t1.a) Real.zero := Real.eqv_refl _
  constructor
  · intro h
    obtain ⟨a, ha, ea⟩ := h _ ⟨t0, List.Mem.head _, T0_eqv⟩
    obtain ⟨b, hb, eb⟩ := h _ ⟨t1, List.Mem.tail _ (List.Mem.head _), T1_eqv⟩
    cases hq : qeq a b with
    | true => exact absurd (Vec3.eqv_trans eb (Vec3.eqv_trans (Vec3.eqv_symm (toV_of_qeq hq)) (Vec3.eqv_symm ea))) (rotation_apart hf)
    | false =>
      obtain ⟨q, hqm, q0, q1⟩ := exists_unit ha hb hq
      exact ⟨q, hqm, Vec3.eqv_of_agree hf (Vec3.rot_isRotation (normOne_toQ hqm))
        (Vec3.eqv_trans ea (Vec3.eqv_symm (rot_vertex q h00 T0_eqv q0)))
        (Vec3.eqv_trans eb (Vec3.eqv_symm (rot_vertex q h10 T1_eqv q1)))⟩
  · intro ⟨q, hq, h⟩ v ⟨w, hw, e⟩
    have hw0 : Real.Eqv (Real.ofRat w.a) Real.zero := (Real.ofRat_eqv_iff _ _).2 ((qB_iff _ _).1 (all_of_mem tet_real hw))
    obtain ⟨w', hw', e'⟩ := Four.any_true _ (all_of_mem (all_of_mem rot_tet hq) hw)
    exact ⟨w', hw', Vec3.eqv_trans (h v) (Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_refl _) e)
      (Vec3.eqv_trans (rot_toV q hw0) ((qeq_iff _ _).1 e').2))⟩

/-- **Two units for each rotation**: two units turn alike iff they are equal or opposite. -/
theorem units_two_to_one {p q : QQ} (hp : p ∈ units) (hq : q ∈ units) :
    (∀ v, Vec3.Eqv (Vec3.rot (toQ p) v) (Vec3.rot (toQ q) v)) ↔ qeq p q = true ∨ qeq p (neg q) = true :=
  (Vec3.rot_eq_iff (normOne_toQ hp) (normOne_toQ hq)).trans
    ⟨fun h => h.elim (fun e => Or.inl ((qeq_iff _ _).2 e))
        (fun e => Or.inr ((qeq_iff _ _).2 (NumberTheory.Quat.eqv_trans e (NumberTheory.Quat.eqv_symm (toQ_neg q))))),
     fun h => h.elim (fun e => Or.inl ((qeq_iff _ _).1 e))
        (fun e => Or.inr (NumberTheory.Quat.eqv_trans ((qeq_iff _ _).1 e) (toQ_neg q)))⟩

/-- The opposite of a unit is another unit. -/
theorem units_neg : units.all (fun q => memQ (neg q) units && !(qeq q (neg q))) = true := rfl

end Hurwitz

end Geometry
