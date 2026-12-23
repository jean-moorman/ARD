import Geometry
open NumberTheory Geometry Geometry.Circle
open Distinction (Weight)
universe u v
namespace Geometry.RVec
variable {V : Type u} {G : AddGrp V} (M : RVec G) {P : Type v} (T : Torsor G P)

/-- The point of the line through `p`, `q` at `t`. -/
def at_ (p q : P) (t : Real) : P := T.vadd (M.smul t (T.vsub q p)) p

/-- `x` is reached from `y` by whole carries of the step `q − p`, forward or back. -/
def SameUpToCarries (p q x y : P) : Prop := ∃ K : Weight, T.peqv x (T.vadd (M.smul (intR K) (T.vsub q p)) y)

/-- The step is not degenerate: different multiples of it are different. -/
def Step (p q : P) : Prop := ∀ a b : Real, G.eqv (M.smul a (T.vsub q p)) (M.smul b (T.vsub q p)) → Real.Eqv a b

/-- **The circle is the line with its carries identified.** -/
theorem wrap_iff {p q : P} (h : M.Step T p q) (t s : Real) :
    Cpx.Eqv (cexpR t) (cexpR s) ↔ M.SameUpToCarries T p q (M.at_ T p q t) (M.at_ T p q s) := by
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
    (∀ x, M.line T p q x → ∃ t, T.peqv x (M.at_ T p q t)) ∧ (∀ z, Quat.OnCircle z → ∃ t, Cpx.Eqv (cexpR t) z) ∧
    ∀ t s, Cpx.Eqv (cexpR t) (cexpR s) ↔ M.SameUpToCarries T p q (M.at_ T p q t) (M.at_ T p q s) :=
  ⟨fun _ hx => hx, fun _ hz => cexpR_onto hz, M.wrap_iff T h⟩
end Geometry.RVec

/-- On the real line the step from `0` to `1` is not degenerate. -/
theorem Geometry.Real.step_zero_one : Geometry.Real.rvec.Step Geometry.Real.addGrp.selfTorsor Real.zero Real.one := fun a b h =>
  have e : ∀ x : Real, Real.Eqv (Real.mul x (Real.add Real.one (Real.neg Real.zero))) x := fun x =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (Ring.v 0 * (1 + -0)) (Ring.v 0) rfl
  Real.eqv_trans (Real.eqv_symm (e a)) (Real.eqv_trans h (e b))
#print axioms Geometry.RVec.circle_from_line
#print axioms Geometry.Real.step_zero_one
#print axioms Geometry.RVec.wrap_iff
