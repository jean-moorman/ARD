import Geometry
open Potentiality Distinction NumberTheory Geometry Geometry.Circle
-- crossed exchange of ¬ on pairs of propositions: no act
theorem dne_em (p : Prop) : ¬¬(p ∨ ¬p) := fun h => h (Or.inr fun hp => h (Or.inl hp))
theorem crossed_not_no_act (m : Prop × Prop → Prop × Prop) :
    ¬ OpMediator (Middle.Dbl Iff) (Middle.crossed Not) m := fun h => by
  have c : ∀ {p q : Prop × Prop}, (p.1 ↔ q.1) → (p.2 ↔ q.2) → Middle.Dbl Iff (m p) (m q) := fun a b => h.1 ⟨a, b⟩
  let F : Prop × Prop := (False, False)
  let T : Prop × Prop := (True, True)
  have hF := h.2 F
  have hT := h.2 T
  refine dne_em (m F).1 fun h1 => dne_em (m F).2 fun h2 => ?_
  have tt : ∀ {p : Prop}, p → (p ↔ True) := fun hp => ⟨fun _ => trivial, fun _ => hp⟩
  have ff : ∀ {p : Prop}, ¬p → (p ↔ False) := fun hp => ⟨hp, False.elim⟩
  have nF : ¬ False := id
  cases h1 with
  | inl a => cases h2 with
    | inl b => -- m F = T, so m T = m m F = T ; m m T ~ F but = m T = T
      have e1 := c (p := m F) (q := T) (tt a) (tt b)     -- m(mF) ~ m T
      have t1 : (m T).1 := e1.1.1 (hF.1.2 nF)
      have t2 : (m T).2 := e1.2.1 (hF.2.2 nF)
      have e2 := c (p := m T) (q := T) (tt t1) (tt t2)
      exact hT.1.1 (e2.1.2 t1) trivial
    | inr b => -- m F = (T,F)=:X; m X = T; m m X = X (crossed fixes) ; m T = X ; m m T = m X = T but should be F
      let X : Prop × Prop := (True, False)
      have e1 := c (p := m F) (q := X) (tt a) (ff b)
      have x1 : (m X).1 := e1.1.1 (hF.1.2 nF)
      have x2 : (m X).2 := e1.2.1 (hF.2.2 nF)
      have hX := h.2 X
      have e2 := c (p := m X) (q := T) (tt x1) (tt x2)  -- m m X ~ m T
      have t1 : (m T).1 := e2.1.1 (hX.1.2 nF)
      have t2 : ¬ (m T).2 := fun k => hX.2.1 (e2.2.2 k) trivial
      have e3 := c (p := m T) (q := X) (tt t1) (ff t2)
      exact hT.1.1 (e3.1.2 x1) trivial
  | inr a => cases h2 with
    | inl b =>
      let X : Prop × Prop := (False, True)
      have e1 := c (p := m F) (q := X) (ff a) (tt b)
      have x1 : (m X).1 := e1.1.1 (hF.1.2 nF)
      have x2 : (m X).2 := e1.2.1 (hF.2.2 nF)
      have hX := h.2 X
      have e2 := c (p := m X) (q := T) (tt x1) (tt x2)
      have t1 : ¬ (m T).1 := fun k => hX.1.1 (e2.1.2 k) trivial
      have t2 : (m T).2 := e2.2.1 (hX.2.2 nF)
      have e3 := c (p := m T) (q := X) (ff t1) (tt t2)
      exact hT.1.1 (e3.1.2 x1) trivial
    | inr b =>
      have e1 := c (p := m F) (q := F) (ff a) (ff b)
      exact a (e1.1.1 (hF.1.2 nF))
#print axioms crossed_not_no_act

-- axis_square for every unit axis
theorem axis_square_any {u : Vec3} (hu : Real.Eqv (Vec3.dot u u) Real.one) (θ φ : Real) :
    (∀ v, Vec3.Eqv (Vec3.rot (Axis.axisQ u θ) v) (Vec3.rot (Axis.axisQ u φ) v)) ↔
      Cpx.Eqv (Cover.sq (cexpR θ)) (Cover.sq (cexpR φ)) := by
  refine (Vec3.rot_eq_iff (Axis.axisQ_normOne hu θ) (Axis.axisQ_normOne hu φ)).trans
    (Iff.trans ?_ (Cover.sq_eqv_iff (cexpR_onCircle φ)).symm)
  have d : ∀ s : Real, Real.Eqv (Real.add (Real.add (Real.mul (Real.mul s u.x) u.x) (Real.mul (Real.mul s u.y) u.y)) (Real.mul (Real.mul s u.z) u.z)) s := fun s =>
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, u.x, u.y, u.z])
      (Ring.v 0 * Ring.v 1 * Ring.v 1 + Ring.v 0 * Ring.v 2 * Ring.v 2 + Ring.v 0 * Ring.v 3 * Ring.v 3)
      (Ring.v 0 * (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl s) hu) (Real.mul_one s))
  have back : ∀ s t : Real, Real.Eqv (Real.mul s u.x) (Real.mul t u.x) → Real.Eqv (Real.mul s u.y) (Real.mul t u.y) →
      Real.Eqv (Real.mul s u.z) (Real.mul t u.z) → Real.Eqv s t := fun s t a b c =>
    Real.eqv_trans (Real.eqv_symm (d s)) (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.mul_congr a (Real.eqv_refl _))
      (Real.mul_congr b (Real.eqv_refl _))) (Real.mul_congr c (Real.eqv_refl _))) (d t))
  have ng : ∀ t x : Real, Real.Eqv (Real.neg (Real.mul t x)) (Real.mul (Real.neg t) x) := fun t x =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, x]) (-(Ring.v 0 * Ring.v 1)) (-Ring.v 0 * Ring.v 1) rfl
  constructor
  · intro h
    exact h.imp (fun e => ⟨e.1, back _ _ e.2.1 e.2.2.1 e.2.2.2⟩)
      (fun e => ⟨e.1, back _ _ (Real.eqv_trans e.2.1 (ng _ _)) (Real.eqv_trans e.2.2.1 (ng _ _)) (Real.eqv_trans e.2.2.2 (ng _ _))⟩)
  · intro h
    have m : ∀ {s t : Real} (x : Real), Real.Eqv s t → Real.Eqv (Real.mul s x) (Real.mul t x) := fun x e => Real.mul_congr e (Real.eqv_refl x)
    exact h.imp (fun e => ⟨e.1, m _ e.2, m _ e.2, m _ e.2⟩)
      (fun e => ⟨e.1, Real.eqv_trans (m _ e.2) (Real.eqv_symm (ng _ _)), Real.eqv_trans (m _ e.2) (Real.eqv_symm (ng _ _)), Real.eqv_trans (m _ e.2) (Real.eqv_symm (ng _ _))⟩)
#print axioms axis_square_any
