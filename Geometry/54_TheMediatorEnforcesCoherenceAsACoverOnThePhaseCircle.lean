import Geometry.«53_ASelfRelatingLineIsThePhaseCircle»

/-!
# 54 — The mediator enforces coherence as a cover on the phase circle

(Title from the author's outline. Reading approved by the author 2026-12-22: paths are maps with
an explicit modulus of continuity; path lifting; the winding number as the change of a lift.)
Stage 3. No axioms.

* **The cover is locally trivial** (`Circle.locally_trivial`). For `Re w ≥ 0`, the small angle
  `sa w = angle(i w) − 1/4` has `e(sa w) = w` and `|sa w| ≤ 1/4` (`Circle.cexpR_sa`,
  `Circle.sa_bounds`); turned to any centre `e(φ)` it is a continuous local inverse `Circle.la φ` on the
  half circle around `e(φ)`, and the angles of `w` there are exactly the `la φ w + K`, one for each
  integer `K`. Also `e` is injective on every interval of length `5/8` (`Circle.eqv_of_cexpR_eqv_near`).
* **Discrete paths** (points of the circle with steps of at most a quarter turn, `Circle.DPath`):
  the lift from any angle over the starting point (`Circle.DPath.lift`) lies over the path
  (`Circle.DPath.cexpR_lift`), and every lift with steps of at most a quarter turn is it
  (`Circle.DPath.lift_unique`). The **winding number** of a loop (`Circle.DPath.wind`, the sum of
  the steps) is an integer (`Circle.DPath.wind_int`) and is the change of the lift from any start
  (`Circle.DPath.lift_sub`), so of every lift with steps of at most a quarter turn; the `n`-fold loop winds `n` times (`Circle.nLoop_wind`).
* **Continuous paths** on `[0, 1]` with a modulus of continuity: two continuous lifts that agree
  at `0` agree everywhere (`Circle.lift_unique`); so the winding number `θ(1) − θ(0)` of a loop is
  an integer and the same for every continuous lift (`Circle.wind_int`, `Circle.wind_indep`), and
  `t ↦ e(n t)` winds `n` times (`Circle.circleLoop_wind`).
* **Existence of continuous lifts.** A map `γ : ℝ → S¹` with a modulus of continuity on `[0, 1]` (`Circle.PathMod`) and
  an angle `θ₀` over `γ(0)` has a lift with a modulus of continuity (`Circle.lift_exists`: the
  grid lift `Circle.liftC`, summing the local inverse over `2^{ω 4}` samples), starting exactly
  at `θ₀` (`Circle.lift_exists_from`). With `Circle.lift_unique`, the lifts of a path correspond
  to the angles over its starting point.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Circle

/-! ## The cover is locally trivial -/

/-- `1/4` as a real. -/
def quarterR : Real := Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))

theorem i_onCircle : Quat.OnCircle Cpx.i := rot_onCircle 2

/-- The small angle of a point with `Re w ≥ 0`: `angle(i w) − 1/4`. -/
def sa (w : Cpx) (hw : Quat.OnCircle w) : Real :=
  Real.add (angle (Cpx.mul Cpx.i w) (onCircle_mul i_onCircle hw)) (Real.neg quarterR)

theorem sa_def (w : Cpx) (hw : Quat.OnCircle w) :
    sa w hw = Real.add (angle (Cpx.mul Cpx.i w) (onCircle_mul i_onCircle hw)) (Real.neg quarterR) := rfl

/-- **A local inverse**: `e(sa w) = w` for `Re w ≥ 0`. -/
theorem cexpR_sa {w : Cpx} (hw : Quat.OnCircle w) (hre : Real.NonNeg w.re) : Cpx.Eqv (cexpR (sa w hw)) w :=
  have him : Real.NonNeg (Cpx.mul Cpx.i w).im := Real.nonNeg_congr (Real.eqv_symm (i_mul_im w)) hre
  have hq : Cpx.Eqv (cexpR (Real.neg quarterR)) (conj Cpx.i) :=
    Cpx.eqv_trans (cexpR_neg_conj _) (conj_congr cexpR_quarter)
  have hii : Cpx.Eqv (Cpx.mul (Cpx.mul Cpx.i w) (conj Cpx.i)) w :=
    ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im])
      ((0 * Ring.v 0 + -(1 * Ring.v 1)) * 0 + -((0 * Ring.v 1 + 1 * Ring.v 0) * -1)) (Ring.v 0) rfl,
     Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im])
      ((0 * Ring.v 0 + -(1 * Ring.v 1)) * -1 + (0 * Ring.v 1 + 1 * Ring.v 0) * 0) (Ring.v 1) rfl⟩
  Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr (cexpR_angle _ _ him) hq) hii)

/-- The small angle lies in `[−1/4, 1/4]`. -/
theorem sa_bounds (w : Cpx) (hw : Quat.OnCircle w) :
    Real.Le (Real.neg quarterR) (sa w hw) ∧ Real.Le (sa w hw) quarterR :=
  let A := angle (Cpx.mul Cpx.i w) (onCircle_mul i_onCircle hw)
  have hq : Real.Eqv (Real.add quarterR quarterR) (Real.ofRat halfQ) :=
    Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 rfl)
  ⟨Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, quarterR])
      (Ring.v 0 + -0) (Ring.v 0 + -Ring.v 1 + -(-Ring.v 1)) rfl) (angle_nonneg _ _),
   Real.nonNeg_congr (Real.eqv_trans (Real.add_congr (Real.eqv_symm hq) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, quarterR])
        (Ring.v 1 + Ring.v 1 + -Ring.v 0) (Ring.v 1 + -(Ring.v 0 + -Ring.v 1)) rfl)) (angle_le_half _ _)⟩

/-- **`e` is injective on every interval of length `5/8`.** -/
theorem eqv_of_cexpR_eqv_near {a b : Real} (h : Cpx.Eqv (cexpR a) (cexpR b))
    (h1 : Real.Le (Real.add a (Real.neg b)) (Real.ofRat (c7 80)))
    (h2 : Real.Le (Real.neg (Real.add a (Real.neg b))) (Real.ofRat (c7 80))) : Real.Eqv a b :=
  have he : Cpx.Eqv (cexpR (Real.add a (Real.neg b))) Cpx.one :=
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr h (Cpx.eqv_refl _))
      (Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _)) (Cpx.eqv_trans (cexpR_congr
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b]) (Ring.v 0 + -Ring.v 0) 0 rfl)) cexpR_zero)))
  have h0 : Real.Eqv (intR (zofNat 0)) Real.zero := (Real.ofRat_eqv_iff _ _).2 (dyad_zero 0)
  have e0 : Real.Eqv (Real.add (Real.add a (Real.neg b)) (Real.neg (intR (zofNat 0)))) (Real.add a (Real.neg b)) :=
    Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.eqv_trans (Real.neg_congr h0)
      (Ring.CRing.neg_zero Real.cring))) (Real.add_zero _)
  have hd := eqv_intR_of (K := zofNat 0) he (Real.le_congr' (Real.eqv_symm e0) (Real.eqv_refl _) h1)
    (Real.le_congr' (Real.neg_congr (Real.eqv_symm e0)) (Real.eqv_refl _) h2)
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) (Ring.v 0)
    (Ring.v 0 + -Ring.v 1 + Ring.v 1) rfl) (Real.eqv_trans (Real.add_congr (Real.eqv_trans hd h0)
      (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring b))


/-! ## Discrete paths -/

/-- A discrete path on the circle: each step turns by at most a quarter (`Re(p_{k+1} p̄_k) ≥ 0`). -/
structure DPath where
  pt : Nat → Cpx
  circ : ∀ k, Quat.OnCircle (pt k)
  step : ∀ k, Real.NonNeg (Cpx.mul (pt (k + 1)) (conj (pt k))).re

theorem conj_onCircle {z : Cpx} (hz : Quat.OnCircle z) : Quat.OnCircle (conj z) :=
  Real.eqv_trans (nsqC_conj z) hz

namespace DPath

/-- The `k`-th step `p_{k+1} p̄_k`. -/
def stepQ (P : DPath) (k : Nat) : Cpx := Cpx.mul (P.pt (k + 1)) (conj (P.pt k))

theorem stepQ_onCircle (P : DPath) (k : Nat) : Quat.OnCircle (P.stepQ k) :=
  onCircle_mul (P.circ _) (conj_onCircle (P.circ k))

/-- The angle of the `k`-th step. -/
def stepA (P : DPath) (k : Nat) : Real := sa (P.stepQ k) (P.stepQ_onCircle k)

theorem cexpR_stepA (P : DPath) (k : Nat) : Cpx.Eqv (cexpR (P.stepA k)) (P.stepQ k) :=
  cexpR_sa _ (P.step k)

/-- **The winding up to `k`**: the sum of the step angles. -/
def wind (P : DPath) : Nat → Real
  | 0 => Real.zero
  | k + 1 => Real.add (wind P k) (P.stepA k)

/-- **The lift from `θ₀`.** -/
def lift (P : DPath) (θ0 : Real) : Nat → Real
  | 0 => θ0
  | k + 1 => Real.add (lift P θ0 k) (P.stepA k)

theorem conj_mul_self' {z : Cpx} (hz : Quat.OnCircle z) : Cpx.Eqv (Cpx.mul z (conj z)) Cpx.one :=
  Cpx.eqv_trans (Cpx.mul_comm _ _) (conj_mul_self_eqv_one hz)

/-- `e(wind k) = p_k p̄_0`. -/
theorem cexpR_wind (P : DPath) : (k : Nat) →
    Cpx.Eqv (cexpR (wind P k)) (Cpx.mul (P.pt k) (conj (P.pt 0)))
  | 0 => Cpx.eqv_trans cexpR_zero (Cpx.eqv_symm (conj_mul_self' (P.circ 0)))
  | k + 1 =>
    let A := P.pt k
    let B := conj (P.pt 0)
    let C := P.pt (k + 1)
    let D := conj (P.pt k)
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr (cexpR_wind P k) (P.cexpR_stepA k))
      (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [A, B, C, D])
          (Ring.v 0 * Ring.v 1 * (Ring.v 2 * Ring.v 3)) (Ring.v 2 * Ring.v 1 * (Ring.v 3 * Ring.v 0)) rfl)
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (conj_mul_self_eqv_one (P.circ k))) (Cpx.mul_one _))))

/-- The lift is the start plus the winding. -/
theorem lift_eqv (P : DPath) (θ0 : Real) : (k : Nat) → Real.Eqv (lift P θ0 k) (Real.add θ0 (wind P k))
  | 0 => Real.eqv_symm (Real.add_zero θ0)
  | k + 1 => Real.eqv_trans (Real.add_congr (lift_eqv P θ0 k) (Real.eqv_refl _)) (Real.add_assoc _ _ _)

/-- **The lift lies over the path.** -/
theorem cexpR_lift (P : DPath) {θ0 : Real} (h0 : Cpx.Eqv (cexpR θ0) (P.pt 0)) (k : Nat) :
    Cpx.Eqv (cexpR (lift P θ0 k)) (P.pt k) :=
  Cpx.eqv_trans (cexpR_congr (lift_eqv P θ0 k)) (Cpx.eqv_trans (cexpR_add _ _)
    (Cpx.eqv_trans (Cpx.mul_congr h0 (cexpR_wind P k))
      (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [P.pt 0, P.pt k, conj (P.pt 0)])
          (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * (Ring.v 0 * Ring.v 2)) rfl)
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (conj_mul_self' (P.circ 0))) (Cpx.mul_one _)))))

/-- The change of a lift is the winding. -/
theorem lift_sub (P : DPath) (θ0 : Real) (k : Nat) :
    Real.Eqv (Real.add (lift P θ0 k) (Real.neg (lift P θ0 0))) (wind P k) :=
  Real.eqv_trans (Real.add_congr (lift_eqv P θ0 k) (Real.eqv_refl _))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ0, wind P k]) (Ring.v 0 + Ring.v 1 + -Ring.v 0) (Ring.v 1) rfl)

/-- Two steps of at most a quarter turn differ by at most `5/8`, over abstract reals. -/
theorem near_of_steps {s a Q : Real} (hs1 : Real.Le s Q) (hs2 : Real.Le (Real.neg s) Q)
    (ha1 : Real.Le (Real.neg Q) a) (ha2 : Real.Le a Q) (hQ : Real.Le (Real.add Q Q) (Real.ofRat (c7 80))) :
    Real.Le (Real.add s (Real.neg a)) (Real.ofRat (c7 80)) ∧
    Real.Le (Real.neg (Real.add s (Real.neg a))) (Real.ofRat (c7 80)) :=
  ⟨Real.le_trans' (Real.add_le_add' hs1 (Real.le_congr' (Real.eqv_refl _) (Ring.CRing.neg_neg Real.cring Q)
      (neg_le_neg' ha1))) hQ,
   Real.le_trans' (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, a])
      (-Ring.v 0 + Ring.v 1) (-(Ring.v 0 + -Ring.v 1)) rfl) (Real.eqv_refl _) (Real.add_le_add' hs2 ha2)) hQ⟩

theorem quarter_add_le : Real.Le (Real.add quarterR quarterR) (Real.ofRat (c7 80)) :=
  Real.le_congr' (Real.ofRat_add _ _) (Real.eqv_refl _) ((Real.le_ofRat_iff _ _).2 (Nat.le_of_ble_eq_true rfl))

/-- **Uniqueness of lifts**: a sequence over the path, starting at `θ₀`, with steps of at most a
quarter turn, is the lift. -/
theorem lift_unique (P : DPath) (θ0 : Real) (θ' : Nat → Real) (h' : ∀ k, Cpx.Eqv (cexpR (θ' k)) (P.pt k))
    (hz : Real.Eqv (θ' 0) θ0)
    (hs1 : ∀ k, Real.Le (Real.add (θ' (k + 1)) (Real.neg (θ' k))) quarterR)
    (hs2 : ∀ k, Real.Le (Real.neg (Real.add (θ' (k + 1)) (Real.neg (θ' k)))) quarterR) (h0 : Cpx.Eqv (cexpR θ0) (P.pt 0)) :
    (k : Nat) → Real.Eqv (θ' k) (lift P θ0 k)
  | 0 => hz
  | k + 1 =>
    have ih := lift_unique P θ0 θ' h' hz hs1 hs2 h0 k
    have hb := (sa_bounds (P.stepQ k) (P.stepQ_onCircle k))
    have hn := near_of_steps (hs1 k) (hs2 k) hb.1 hb.2 quarter_add_le
    -- `θ'(k+1) − lift(k+1) = (θ'(k+1) − θ' k) − a`
    have e : Real.Eqv (Real.add (Real.add (θ' (k + 1)) (Real.neg (θ' k))) (Real.neg (P.stepA k)))
        (Real.add (θ' (k + 1)) (Real.neg (lift P θ0 (k + 1)))) :=
      Real.eqv_trans (Real.add_congr (Real.add_congr (Real.eqv_refl _) (Real.neg_congr ih)) (Real.eqv_refl _))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ' (k + 1), lift P θ0 k, P.stepA k])
          (Ring.v 0 + -Ring.v 1 + -Ring.v 2) (Ring.v 0 + -(Ring.v 1 + Ring.v 2)) rfl)
    eqv_of_cexpR_eqv_near (Cpx.eqv_trans (h' (k + 1)) (Cpx.eqv_symm (cexpR_lift P h0 (k + 1))))
      (Real.le_congr' e (Real.eqv_refl _) hn.1) (Real.le_congr' (Real.neg_congr e) (Real.eqv_refl _) hn.2)

/-- **The winding number of a loop is an integer.** -/
theorem wind_int (P : DPath) {N : Nat} (hloop : Cpx.Eqv (P.pt N) (P.pt 0)) :
    ∃ K : Weight, Real.Eqv (wind P N) (intR K) :=
  (cexpR_eqv_one_iff _).1 (Cpx.eqv_trans (cexpR_wind P N) (Cpx.eqv_trans
    (Cpx.mul_congr hloop (Cpx.eqv_refl _)) (conj_mul_self' (P.circ 0))))

end DPath

/-! ## The `n`-fold loop -/

/-- `t^(n k)` at level `m + 2`, for `n ≤ 2ᵐ`: the loop turning `n` times in `2^{m+2}` steps. -/
def nLoop (n m : Nat) (hn : n ≤ 2 ^ m) : DPath where
  pt k := pow (rot (m + 2)) (n * k)
  circ k := onCircle_pow (rot_onCircle _) _
  step k := Real.nonNeg_congr (Real.eqv_symm (Cpx.eqv_trans (Cpx.mul_congr (pow_add _ (n * k) n) (Cpx.eqv_refl _))
      (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring
          (Ring.env Cpx.cring [pow (rot (m + 2)) (n * k), pow (rot (m + 2)) n, conj (pow (rot (m + 2)) (n * k))])
          (Ring.v 0 * Ring.v 1 * Ring.v 2) (Ring.v 1 * (Ring.v 2 * Ring.v 0)) rfl)
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (conj_mul_self_eqv_one (onCircle_pow (rot_onCircle _) _)))
          (Cpx.mul_one _)))).1) (quarter_all m n hn).1

/-- `zofNat a + zofNat b = zofNat (a + b)`. -/
theorem zadd_zofNat (a b : Nat) : Isometric (zadd (zofNat a) (zofNat b)) (zofNat (a + b)) := by
  show a + b + 0 = 0 + 0 + (a + b)
  rw [Nat.add_zero, Nat.zero_add]

/-- **The `n`-fold loop winds `n` times.** -/
theorem nLoop_wind (n m : Nat) (hn : n ≤ 2 ^ m) :
    Real.Eqv ((nLoop n m hn).wind (2 ^ (m + 2))) (intR (zofNat n)) := by
  let P := nLoop n m hn
  let s := Real.ofRat (SFrac.dyad (zofNat n) (m + 2))
  have hs : Cpx.Eqv (cexpR s) (pow (rot (m + 2)) n) :=
    Cpx.eqv_trans (cexpR_dyad (zofNat n) m) (cexpW_ofNat n (m + 2))
  have hs0 : Real.Le Real.zero s := (Real.le_ofRat_iff _ _).2 (SFrac.le_congr (dyad_zero (m + 2)) (SFrac.eqv_refl _)
    (dyad_le_of_zle (show 0 + 0 ≤ n + 0 from Nat.zero_le _)))
  have hq : SFrac.Eqv (SFrac.dyad (zofNat (2 ^ m)) (m + 2)) (SFrac.dyad (zofNat 2) (1 + 2)) := by
    show 2 ^ m * 2 ^ (1 + 2) + 0 * 2 ^ (m + 2) = 0 * 2 ^ (1 + 2) + 2 * 2 ^ (m + 2)
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
      Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.mul_comm 2 (2 ^ m * 2 * 2), Distinction.mul_assoc' (2 ^ m * 2) 2 2, Distinction.mul_assoc' (2 ^ m) 2 (2 * 2)]
  have hs1 : Real.Le s quarterR := (Real.le_ofRat_iff _ _).2 (SFrac.le_congr (SFrac.eqv_refl _) hq
    (dyad_le_of_zle (show n + 0 ≤ 2 ^ m + 0 from hn)))
  -- every step angle is `n/2^{m+2}`
  have hstep : ∀ k, Real.Eqv (P.stepA k) s := fun k =>
    have hb := sa_bounds (P.stepQ k) (P.stepQ_onCircle k)
    have hQ : Cpx.Eqv (P.stepQ k) (pow (rot (m + 2)) n) :=
      Cpx.eqv_trans (Cpx.mul_congr (pow_add _ (n * k) n) (Cpx.eqv_refl _))
        (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring
            (Ring.env Cpx.cring [pow (rot (m + 2)) (n * k), pow (rot (m + 2)) n, conj (pow (rot (m + 2)) (n * k))])
            (Ring.v 0 * Ring.v 1 * Ring.v 2) (Ring.v 1 * (Ring.v 2 * Ring.v 0)) rfl)
          (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (conj_mul_self_eqv_one (onCircle_pow (rot_onCircle _) _)))
            (Cpx.mul_one _)))
    have hn' := DPath.near_of_steps (Q := quarterR) hb.2 (Real.le_trans' (neg_le_neg' hb.1)
      (Real.le_of_eqv (Ring.CRing.neg_neg Real.cring _)))
      (Real.le_trans' (Real.le_congr' (Real.eqv_refl _) (Ring.CRing.neg_zero Real.cring)
        (neg_le_neg' (Real.le_trans' hs0 hs1))) hs0) hs1 DPath.quarter_add_le
    eqv_of_cexpR_eqv_near (Cpx.eqv_trans (P.cexpR_stepA k) (Cpx.eqv_trans hQ (Cpx.eqv_symm hs))) hn'.1 hn'.2
  -- `wind k = n k/2^{m+2}`
  have hw : ∀ k, Real.Eqv (P.wind k) (Real.ofRat (SFrac.dyad (zofNat (n * k)) (m + 2))) := fun k => by
    induction k with
    | zero => exact (Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (dyad_zero (m + 2)))
    | succ k ih =>
      exact Real.eqv_trans (Real.add_congr ih (hstep k)) (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _))
        ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_trans (SFrac.eqv_symm (Real.dyad_zadd _ _ _))
          (SFrac.dyad_congr (zadd_zofNat (n * k) n) _))))
  refine Real.eqv_trans (hw _) ((Real.ofRat_eqv_iff _ _).2 ?_)
  show n * 2 ^ (m + 2) * 2 ^ 0 + 0 * 2 ^ (m + 2) = 0 * 2 ^ 0 + n * 2 ^ (m + 2)
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]


/-! ## Continuous paths -/

/-- `f` has modulus of continuity `ω` on `[0, 1]`. -/
def UnifCont (f : Real → Real) (ω : Nat → Nat) : Prop :=
  ∀ n s t, Real.Le Real.zero s → Real.Le s Real.one → Real.Le Real.zero t → Real.Le t Real.one →
    Real.Close s t (SFrac.dyadic (ω n)) → Real.Close (f s) (f t) (SFrac.dyadic n)

/-- `θ` is a lift of the path `γ` over `[0, 1]`: `e(θ t) = γ t`. -/
def IsLift (γ : Real → Cpx) (θ : Real → Real) : Prop :=
  ∀ t, Real.Le Real.zero t → Real.Le t Real.one → Cpx.Eqv (cexpR (θ t)) (γ t)

theorem unifCont_def (f : Real → Real) (ω : Nat → Nat) : UnifCont f ω =
    ∀ n s t, Real.Le Real.zero s → Real.Le s Real.one → Real.Le Real.zero t → Real.Le t Real.one →
      Real.Close s t (SFrac.dyadic (ω n)) → Real.Close (f s) (f t) (SFrac.dyadic n) := rfl
theorem isLift_def (γ : Real → Cpx) (θ : Real → Real) : IsLift γ θ =
    ∀ t, Real.Le Real.zero t → Real.Le t Real.one → Cpx.Eqv (cexpR (θ t)) (γ t) := rfl

theorem dyad_one (n : Nat) : SFrac.Eqv (SFrac.dyad (zofNat (2 ^ n)) n) SFrac.one := by
  show 2 ^ n * 1 + 0 * 2 ^ n = 0 * 1 + 1 * 2 ^ n
  rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]

/-- A real in `[0, 1]` is within `1/2ⁿ` of a grid point `k/2ⁿ⁺²` with `k ≤ 2ⁿ⁺²`. -/
theorem exists_dyad_unit {x : Real} (h0 : Real.Le Real.zero x) (h1 : Real.Le x Real.one) (n : Nat) :
    ∃ k, k ≤ 2 ^ (n + 2) ∧ Real.Close x (Real.ofRat (SFrac.dyad (zofNat k) (n + 2))) (SFrac.dyadic n) := by
  let K := Real.apxW x n
  have hc := close_apx x n
  have hd0 : Real.Le Real.zero (Real.ofRat (SFrac.dyadic n)) := (Real.le_ofRat_iff _ _).2 (SFrac.dyadic_nonneg n)
  cases zle_total K (zofNat 0) with
  | inl hK =>
    have ha : Real.Le (Real.ofRat (Real.apx x n)) (Real.ofRat (SFrac.dyad (zofNat 0) (n + 2))) :=
      (Real.le_ofRat_iff _ _).2 (dyad_le_of_zle hK)
    have hz : Real.Eqv (Real.ofRat (SFrac.dyad (zofNat 0) (n + 2))) Real.zero :=
      (Real.ofRat_eqv_iff _ _).2 (dyad_zero _)
    exact ⟨0, Nat.zero_le _, Real.le_trans' (Real.add_le_add' (Real.le_refl' x) (neg_le_neg' ha)) hc.1,
      sub_le_of_le_of_nonneg (Real.le_congr' (Real.eqv_symm hz) (Real.eqv_refl _) h0) hd0⟩
  | inr hK =>
    obtain ⟨k, hk⟩ := Real.exists_nat_of_zle hK
    have hKk : Isometric K (zofNat k) := by
      have h' : K false + (0 + 0) = K true + (0 + k) := hk
      rw [Nat.zero_add, Nat.zero_add] at h'
      exact h'
    have ha : Real.Eqv (Real.ofRat (Real.apx x n)) (Real.ofRat (SFrac.dyad (zofNat k) (n + 2))) :=
      (Real.ofRat_eqv_iff _ _).2 (SFrac.dyad_congr hKk _)
    cases Nat.le_total k (2 ^ (n + 2)) with
    | inl hk1 => exact ⟨k, hk1, Real.close_congr (Real.eqv_refl _) ha hc⟩
    | inr hk2 =>
      have hp : Real.Eqv (Real.ofRat (SFrac.dyad (zofNat (2 ^ (n + 2))) (n + 2))) Real.one :=
        (Real.ofRat_eqv_iff _ _).2 (dyad_one _)
      have hpa : Real.Le (Real.ofRat (SFrac.dyad (zofNat (2 ^ (n + 2))) (n + 2))) (Real.ofRat (Real.apx x n)) :=
        Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm ha) ((Real.le_ofRat_iff _ _).2
          (dyad_le_of_zle (show 2 ^ (n + 2) + 0 ≤ k + 0 from hk2)))
      exact ⟨2 ^ (n + 2), Nat.le_refl _,
        sub_le_of_le_of_nonneg (Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm hp) h1) hd0,
        Real.le_trans' (Real.add_le_add' hpa (Real.le_refl' _)) hc.2⟩

/-- Grid points lie in `[0, 1]`. -/
theorem grid_mem {k N : Nat} (hk : k ≤ 2 ^ N) :
    Real.Le Real.zero (Real.ofRat (SFrac.dyad (zofNat k) N)) ∧ Real.Le (Real.ofRat (SFrac.dyad (zofNat k) N)) Real.one :=
  ⟨(Real.le_ofRat_iff _ _).2 (SFrac.le_congr (dyad_zero N) (SFrac.eqv_refl _)
      (dyad_le_of_zle (show 0 + 0 ≤ k + 0 from Nat.zero_le _))),
   (Real.le_ofRat_iff _ _).2 (SFrac.le_congr (SFrac.eqv_refl _) (dyad_one N)
      (dyad_le_of_zle (show k + 0 ≤ 2 ^ N + 0 from hk)))⟩

/-- Consecutive grid points are within `1/2ᴺ`. -/
theorem grid_close (k N : Nat) :
    Real.Close (Real.ofRat (SFrac.dyad (zofNat k) N)) (Real.ofRat (SFrac.dyad (zofNat (k + 1)) N)) (SFrac.dyadic N) :=
  Real.close_congr (Real.eqv_refl _) ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_trans
      (SFrac.eqv_symm (Real.dyad_zadd (zofNat k) (zofNat 1) N)) (SFrac.dyad_congr (zadd_zofNat k 1) N)))
    (close_add_dyadic _ (SFrac.dyadic N) (SFrac.dyadic_nonneg N))

/-- A function with a modulus respects equality on `[0, 1]`. -/
theorem uc_congr {f : Real → Real} {ω : Nat → Nat} (hf : UnifCont f ω) {s t : Real}
    (hs0 : Real.Le Real.zero s) (hs1 : Real.Le s Real.one) (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one)
    (h : Real.Eqv s t) : Real.Eqv (f s) (f t) :=
  Real.eqv_of_close_dyadic fun n => hf n s t hs0 hs1 ht0 ht1 (Real.close_of_eqv' h (SFrac.dyadic_nonneg _))

/-- Equal points have angles differing by a full number of turns: `e(a − b) = 1`. -/
theorem cexpR_sub_eqv_one {a b : Real} (h : Cpx.Eqv (cexpR a) (cexpR b)) :
    Cpx.Eqv (cexpR (Real.add a (Real.neg b))) Cpx.one :=
  Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr h (Cpx.eqv_refl _))
    (Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _)) (Cpx.eqv_trans (cexpR_congr
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b]) (Ring.v 0 + -Ring.v 0) 0 rfl)) cexpR_zero)))

theorem close_sub {a a' b b' : Real} {e : SFrac} (h1 : Real.Close a a' e) (h2 : Real.Close b b' e) :
    Real.Close (Real.add a (Real.neg b)) (Real.add a' (Real.neg b')) (SFrac.add e e) :=
  Real.close_add h1 ⟨Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b, b'])
      (Ring.v 1 + -Ring.v 0) (-Ring.v 0 + -(-Ring.v 1)) rfl) (Real.eqv_refl _) h2.2,
    Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b, b'])
      (Ring.v 0 + -Ring.v 1) (-Ring.v 1 + -(-Ring.v 0)) rfl) (Real.eqv_refl _) h2.1⟩

/-- **Uniqueness of continuous lifts**: two lifts of the same path with moduli of continuity
that agree at `0` agree on all of `[0, 1]`. -/
theorem lift_unique {γ : Real → Cpx} {θ θ' : Real → Real} {ω ω' : Nat → Nat}
    (hθ : IsLift γ θ) (hθ' : IsLift γ θ') (hm : UnifCont θ ω) (hm' : UnifCont θ' ω')
    (h0 : Real.Eqv (θ Real.zero) (θ' Real.zero)) :
    ∀ t, Real.Le Real.zero t → Real.Le t Real.one → Real.Eqv (θ t) (θ' t) := by
  let M := ω 3 + ω' 3
  let D := fun t => Real.add (θ t) (Real.neg (θ' t))
  have hD1 : ∀ t, Real.Le Real.zero t → Real.Le t Real.one → Cpx.Eqv (cexpR (D t)) Cpx.one := fun t h0 h1 =>
    cexpR_sub_eqv_one (Cpx.eqv_trans (hθ t h0 h1) (Cpx.eqv_symm (hθ' t h0 h1)))
  have hd3 : Real.Le (Real.ofRat (SFrac.add (SFrac.dyadic 3) (SFrac.dyadic 3))) (Real.ofRat (c7 80)) :=
    (Real.le_ofRat_iff _ _).2 (Nat.le_of_ble_eq_true rfl)
  have step : ∀ s t, Real.Le Real.zero s → Real.Le s Real.one → Real.Le Real.zero t → Real.Le t Real.one →
      Real.Close s t (SFrac.dyadic M) → Real.Eqv (D s) Real.zero → Real.Eqv (D t) Real.zero := by
    intro s t hs0 hs1 ht0 ht1 hc hDs
    have c1 := hm 3 s t hs0 hs1 ht0 ht1 (Real.close_mono hc (SFrac.dyadic_anti (Nat.le_add_right _ _)))
    have c2 := hm' 3 s t hs0 hs1 ht0 ht1 (Real.close_mono hc (SFrac.dyadic_anti (Nat.le_add_left _ _)))
    have hc' := close_sub c1 c2
    have he := eqv_of_cexpR_eqv_near (Cpx.eqv_trans (hD1 t ht0 ht1) (Cpx.eqv_symm (hD1 s hs0 hs1)))
      (Real.le_trans' hc'.2 hd3)
      (Real.le_trans' (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [D s, D t])
        (Ring.v 0 + -Ring.v 1) (-(Ring.v 1 + -Ring.v 0)) rfl) (Real.eqv_refl _) hc'.1) hd3)
    exact Real.eqv_trans he hDs
  let g := fun k => Real.ofRat (SFrac.dyad (zofNat k) (M + 2))
  have hg0 : Real.Eqv (g 0) Real.zero := (Real.ofRat_eqv_iff _ _).2 (dyad_zero _)
  have hz0 : Real.Le Real.zero Real.zero := Real.le_refl' _
  have hz1 : Real.Le Real.zero Real.one := (Real.le_ofRat_iff _ _).2 (Nat.le_of_ble_eq_true rfl)
  have grid : ∀ k, k ≤ 2 ^ (M + 2) → Real.Eqv (D (g k)) Real.zero := by
    intro k
    induction k with
    | zero =>
      intro _
      have hm0 := grid_mem (k := 0) (N := M + 2) (Nat.zero_le _)
      exact Real.eqv_trans (Real.add_congr (uc_congr hm hm0.1 hm0.2 hz0 hz1 hg0)
        (Real.neg_congr (uc_congr hm' hm0.1 hm0.2 hz0 hz1 hg0)))
        (Real.eqv_trans (Real.add_congr h0 (Real.eqv_refl _)) (Real.add_neg _))
    | succ k ih =>
      intro hk
      have hk' := Nat.le_of_succ_le hk
      have ha := grid_mem hk'
      have hb := grid_mem hk
      exact step _ _ ha.1 ha.2 hb.1 hb.2 (Real.close_mono (grid_close k (M + 2))
        (SFrac.dyadic_anti (Nat.le_add_right M 2))) (ih hk')
  intro t ht0 ht1
  obtain ⟨k, hk, hc⟩ := exists_dyad_unit ht0 ht1 M
  have hb := grid_mem hk
  have hDt := step _ t hb.1 hb.2 ht0 ht1 (Real.close_symm hc) (grid k hk)
  exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ t, θ' t]) (Ring.v 0)
    (Ring.v 0 + -Ring.v 1 + Ring.v 1) rfl) (Real.eqv_trans (Real.add_congr hDt (Real.eqv_refl _))
      (Ring.CRing.zero_add Real.cring _))

theorem zero_mem : Real.Le Real.zero Real.zero ∧ Real.Le Real.zero Real.one :=
  ⟨Real.le_refl' _, (Real.le_ofRat_iff _ _).2 (Nat.le_of_ble_eq_true rfl)⟩

theorem one_mem : Real.Le Real.zero Real.one ∧ Real.Le Real.one Real.one :=
  ⟨(Real.le_ofRat_iff _ _).2 (Nat.le_of_ble_eq_true rfl), Real.le_refl' _⟩

/-- **The winding number of a loop is an integer**: for a loop (`γ 1 = γ 0`) and a lift `θ`,
`θ 1 − θ 0` is an integer. -/
theorem wind_int {γ : Real → Cpx} {θ : Real → Real} (hθ : IsLift γ θ)
    (hloop : Cpx.Eqv (γ Real.one) (γ Real.zero)) :
    ∃ K : Weight, Real.Eqv (Real.add (θ Real.one) (Real.neg (θ Real.zero))) (intR K) :=
  (cexpR_eqv_iff _ _).1 (Cpx.eqv_trans (hθ _ one_mem.1 one_mem.2) (Cpx.eqv_trans hloop
    (Cpx.eqv_symm (hθ _ zero_mem.1 zero_mem.2))))

/-- **The winding number does not depend on the lift.** -/
theorem wind_indep {γ : Real → Cpx} {θ θ' : Real → Real} {ω ω' : Nat → Nat}
    (hθ : IsLift γ θ) (hθ' : IsLift γ θ') (hm : UnifCont θ ω) (hm' : UnifCont θ' ω') :
    Real.Eqv (Real.add (θ Real.one) (Real.neg (θ Real.zero))) (Real.add (θ' Real.one) (Real.neg (θ' Real.zero))) := by
  -- shift `θ'` by the integer `θ' 0 − θ 0`
  let c := Real.add (θ' Real.zero) (Real.neg (θ Real.zero))
  have hc1 : Cpx.Eqv (cexpR (Real.neg c)) Cpx.one :=
    cexpR_neg_eqv_one (cexpR_sub_eqv_one (Cpx.eqv_trans (hθ' _ zero_mem.1 zero_mem.2)
      (Cpx.eqv_symm (hθ _ zero_mem.1 zero_mem.2))))
  let θ'' := fun t => Real.add (θ' t) (Real.neg c)
  have hl : IsLift γ θ'' := fun t h0 h1 =>
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr (hθ' t h0 h1) hc1) (Cpx.mul_one _))
  have hm'' : UnifCont θ'' ω' := fun n s t hs0 hs1 ht0 ht1 hc =>
    have h := hm' n s t hs0 hs1 ht0 ht1 hc
    ⟨Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ' s, θ' t, c])
        (Ring.v 0 + -Ring.v 1) (Ring.v 0 + -Ring.v 2 + -(Ring.v 1 + -Ring.v 2)) rfl) (Real.eqv_refl _) h.1,
     Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ' s, θ' t, c])
        (Ring.v 1 + -Ring.v 0) (Ring.v 1 + -Ring.v 2 + -(Ring.v 0 + -Ring.v 2)) rfl) (Real.eqv_refl _) h.2⟩
  have h0 : Real.Eqv (θ Real.zero) (θ'' Real.zero) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ Real.zero, θ' Real.zero]) (Ring.v 0)
      (Ring.v 1 + -(Ring.v 1 + -Ring.v 0)) rfl
  have hu := lift_unique hθ hl hm hm'' h0
  exact Real.eqv_trans (Real.add_congr (hu _ one_mem.1 one_mem.2) (Real.neg_congr h0))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ' Real.one, θ' Real.zero, c])
      (Ring.v 0 + -Ring.v 2 + -(Ring.v 1 + -Ring.v 2)) (Ring.v 0 + -Ring.v 1) rfl)

/-- **`t ↦ e(n t)` winds `n` times**: its lift `t ↦ n t` has a modulus and changes by `n`. -/
theorem circleLoop_wind (n : Nat) :
    IsLift (fun t => cexpR (Real.mul (Real.natR n) t)) (fun t => Real.mul (Real.natR n) t) ∧
    UnifCont (fun t => Real.mul (Real.natR n) t) (fun k => k + n) ∧
    Cpx.Eqv (cexpR (Real.mul (Real.natR n) Real.one)) (cexpR (Real.mul (Real.natR n) Real.zero)) ∧
    Real.Eqv (Real.add (Real.mul (Real.natR n) Real.one) (Real.neg (Real.mul (Real.natR n) Real.zero))) (intR (zofNat n)) := by
  have hn : Real.Eqv (Real.mul (Real.natR n) Real.one) (intR (zofNat n)) :=
    Real.eqv_trans (Real.mul_one _) ((Real.ofRat_eqv_iff (SFrac.ofNat n) (SFrac.dyad (zofNat n) 0)).2
      (SFrac.eqv_refl _))
  have hz : Real.Eqv (Real.mul (Real.natR n) Real.zero) Real.zero := Ring.CRing.mul_zero Real.cring _
  refine ⟨fun _ _ _ => Cpx.eqv_refl _, fun k s t _ _ _ _ hc => ?_, ?_, ?_⟩
  · have hb : Real.Le (Real.mul (Real.natR n) (Real.ofRat (SFrac.dyadic (k + n)))) (Real.ofRat (SFrac.dyadic k)) :=
      Real.le_congr' (Real.ofRat_mul (SFrac.ofNat n) (SFrac.dyadic (k + n))) (Real.eqv_refl _)
        ((Real.le_ofRat_iff _ _).2 (SFrac.mul_dyadic_le (Real.le_two_pow n) k))
    exact ⟨Real.le_trans' (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.natR n, s, t])
        (Ring.v 0 * (Ring.v 1 + -Ring.v 2)) (Ring.v 0 * Ring.v 1 + -(Ring.v 0 * Ring.v 2)) rfl) (Real.eqv_refl _)
        (Real.mul_le_mul_of_nonNeg_left hc.1 (Real.natR_nonneg n))) hb,
      Real.le_trans' (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.natR n, s, t])
        (Ring.v 0 * (Ring.v 2 + -Ring.v 1)) (Ring.v 0 * Ring.v 2 + -(Ring.v 0 * Ring.v 1)) rfl) (Real.eqv_refl _)
        (Real.mul_le_mul_of_nonNeg_left hc.2 (Real.natR_nonneg n))) hb⟩
  · exact Cpx.eqv_trans (Cpx.eqv_trans (cexpR_congr hn) (cexpR_intR _))
      (Cpx.eqv_symm (Cpx.eqv_trans (cexpR_congr hz) cexpR_zero))
  · exact Real.eqv_trans (Real.add_congr hn (Real.eqv_trans (Real.neg_congr hz) (Ring.CRing.neg_zero Real.cring)))
      (Real.add_zero _)


/-! ## Existence of continuous lifts -/

/-- The angle respects equality of points. -/
theorem angle_congr {w w' : Cpx} (hw : Quat.OnCircle w) (hw' : Quat.OnCircle w') (h : Cpx.Eqv w w') :
    Real.Eqv (angle w hw) (angle w' hw') :=
  Real.eqv_of_lt_iff fun q =>
    (lt_angle_iff w hw q).trans (Iff.trans
      ⟨fun hl => hl.elim Or.inl fun ⟨a, b, c⟩ => Or.inr ⟨a, b, Real.lt_congr' h.1 (Real.eqv_refl _) c⟩,
       fun hl => hl.elim Or.inl fun ⟨a, b, c⟩ => Or.inr ⟨a, b, Real.lt_congr' (Real.eqv_symm h.1) (Real.eqv_refl _) c⟩⟩
      (lt_angle_iff w' hw' q).symm)

theorem sa_congr {w w' : Cpx} (hw : Quat.OnCircle w) (hw' : Quat.OnCircle w') (h : Cpx.Eqv w w') :
    Real.Eqv (sa w hw) (sa w' hw') :=
  Real.add_congr (angle_congr _ _ (Cpx.mul_congr (Cpx.eqv_refl _) h)) (Real.eqv_refl _)

/-- On the circle, `|u − v|² = 2 − 2 Re(u v̄)`. -/
theorem nsqC_sub_unit {u v : Cpx} (hu : Quat.OnCircle u) (hv : Quat.OnCircle v) :
    Real.Eqv (Real.add (nsqC (Cpx.add u (Cpx.neg v))) (Real.add (Cpx.mul u (conj v)).re (Cpx.mul u (conj v)).re))
      (Real.add Real.one Real.one) :=
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u.re, u.im, v.re, v.im])
      ((Ring.v 0 + -Ring.v 2) * (Ring.v 0 + -Ring.v 2) + (Ring.v 1 + -Ring.v 3) * (Ring.v 1 + -Ring.v 3) +
        ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * -Ring.v 3)) + (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * -Ring.v 3))))
      ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl)
    (Real.add_congr hu hv)

/-- `A + B = C` and `A ≤ C` give `0 ≤ B`. -/
theorem nonNeg_of_sum_eqv {A B C : Real} (h : Real.Eqv (Real.add A B) C) (hle : Real.Le A C) : Real.NonNeg B :=
  Real.nonNeg_congr (Real.eqv_trans (Real.add_congr (Real.eqv_symm h) (Real.eqv_refl _))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [A, B]) (Ring.v 0 + Ring.v 1 + -Ring.v 0) (Ring.v 1) rfl)) hle

/-- `0 ≤ R + R` gives `0 ≤ R`. -/
theorem nonNeg_of_add_self {R : Real} (h : Real.NonNeg (Real.add R R)) : Real.NonNeg R :=
  Real.nonNeg_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [R, halfR])
      ((Ring.v 0 + Ring.v 0) * Ring.v 1) (Ring.v 0 * ((1 + 1) * Ring.v 1)) rfl)
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) Real.two_mul_half) (Real.mul_one _)))
    (Real.nonNeg_mul h nonNeg_halfR)

theorem d4_sq_le_two : Real.Le (Real.mul (Real.ofRat (SFrac.dyadic 4)) (Real.ofRat (SFrac.dyadic 4)))
    (Real.add Real.one Real.one) :=
  Real.le_congr' (Real.ofRat_mul (SFrac.dyadic 4) (SFrac.dyadic 4)) (Real.ofRat_add SFrac.one SFrac.one)
    ((Real.le_ofRat_iff (SFrac.mul (SFrac.dyadic 4) (SFrac.dyadic 4)) (SFrac.add SFrac.one SFrac.one)).2
      (Nat.le_of_ble_eq_true rfl))

/-- Points of the circle within `1/16` have `Re(u v̄) ≥ 0`. -/
theorem re_nonneg_of_close {u v : Cpx} (hu : Quat.OnCircle u) (hv : Quat.OnCircle v)
    (h : Real.Le (absC (Cpx.add u (Cpx.neg v))) (Real.ofRat (SFrac.dyadic 4))) :
    Real.NonNeg (Cpx.mul u (conj v)).re :=
  have h1 : Real.Le (nsqC (Cpx.add u (Cpx.neg v))) (Real.mul (Real.ofRat (SFrac.dyadic 4)) (Real.ofRat (SFrac.dyadic 4))) :=
    Real.le_congr' (absC_mul_self _) (Real.eqv_refl _) (Real.mul_self_le_mul_self (absC_nonneg _) h)
  nonNeg_of_add_self (nonNeg_of_sum_eqv (nsqC_sub_unit hu hv) (Real.le_trans' h1 d4_sq_le_two))

/-- `1/2ʲ⁺² < 1/2ʲ⁺¹`. -/
theorem lt_dyadic_succ (j : Nat) :
    Real.Lt (Real.ofRat (SFrac.dyadic (j + 2))) (Real.ofRat (SFrac.dyadic (j + 1))) :=
  let D := Real.ofRat (SFrac.dyadic (j + 2))
  have e : Real.Eqv D (Real.add (Real.add D D) (Real.neg D)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [D]) (Ring.v 0) (Ring.v 0 + Ring.v 0 + -Ring.v 0) rfl
  Real.pos_congr (Real.eqv_trans e (Real.add_congr (ofRat_dyadic_add (j + 1)) (Real.eqv_refl _)))
    (pos_ofRat_dyadic (j + 2))

/-- One direction of the modulus of the small angle. -/
theorem sa_sub_le {q q' : Cpx} (hq : Quat.OnCircle q) (hq' : Quat.OnCircle q') (hre : Real.NonNeg q.re)
    (hre' : Real.NonNeg q'.re) (j : Nat)
    (h : Real.Le (absC (Cpx.add q (Cpx.neg q'))) (Real.ofRat (SFrac.dyadic (j + 2)))) :
    Real.Le (Real.add (sa q hq) (Real.neg (sa q' hq'))) (Real.ofRat (tj j)) :=
  Real.le_of_not_lt fun hlt => by
    let δ := Real.add (sa q hq) (Real.neg (sa q' hq'))
    have b := sa_bounds q hq
    have b' := sa_bounds q' hq'
    have hδ : Real.Le δ (Real.ofRat (c7 80)) :=
      Real.le_trans' (Real.add_le_add' b.2 (Real.le_congr' (Real.eqv_refl _) (Ring.CRing.neg_neg Real.cring _)
        (neg_le_neg' b'.1))) DPath.quarter_add_le
    have he : Cpx.Eqv (cexpR δ) (Cpx.mul q (conj q')) :=
      Cpx.eqv_trans (cexpR_add _ _) (Cpx.mul_congr (cexpR_sa hq hre)
        (Cpx.eqv_trans (cexpR_neg_conj _) (conj_congr (cexpR_sa hq' hre'))))
    have hs : Cpx.Eqv (sub1 (Cpx.mul q (conj q'))) (Cpx.mul (Cpx.add q (Cpx.neg q')) (conj q')) :=
      Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [q, q', conj q'])
          (Ring.v 0 * Ring.v 2 + -1) ((Ring.v 0 + -Ring.v 1) * Ring.v 2 + (Ring.v 1 * Ring.v 2 + -1)) rfl)
        (Cpx.eqv_trans (Cpx.add_congr (Cpx.eqv_refl _) (Cpx.eqv_trans (Cpx.add_congr (DPath.conj_mul_self' hq')
          (Cpx.eqv_refl _)) (Cpx.add_neg _))) (Cpx.add_zero _))
    have habs : Real.Eqv (absC (sub1 (cexpR δ))) (absC (Cpx.add q (Cpx.neg q'))) :=
      Real.eqv_trans (absC_congr (Cpx.add_congr he (Cpx.eqv_refl _))) (Real.eqv_trans (absC_congr hs)
        (Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
          (absC_of_onCircle (conj_onCircle hq'))) (Real.mul_one _))))
    have hc := Real.le_trans' (Real.le_congr' (Real.eqv_refl _) habs (chord_lower j δ hlt hδ)) h
    exact Real.not_lt_of_le hc (lt_dyadic_succ j)

/-- **The small angle has a modulus**: `|q − q'| ≤ 1/2ʲ⁺²` gives `|sa q − sa q'| ≤ (9/32)/2ʲ`. -/
theorem sa_close {q q' : Cpx} (hq : Quat.OnCircle q) (hq' : Quat.OnCircle q') (hre : Real.NonNeg q.re)
    (hre' : Real.NonNeg q'.re) (j : Nat)
    (h : Real.Le (absC (Cpx.add q (Cpx.neg q'))) (Real.ofRat (SFrac.dyadic (j + 2)))) :
    Real.Close (sa q hq) (sa q' hq') (tj j) :=
  ⟨sa_sub_le hq hq' hre hre' j h, sa_sub_le hq' hq hre' hre j (Real.le_congr' (absC_sub_comm _ _) (Real.eqv_refl _) h)⟩

/-! ## Local triviality -/

/-- The local inverse centred at `e(φ)`: `φ + sa(w e(−φ))`. -/
def la (φ : Real) (w : Cpx) (hw : Quat.OnCircle w) : Real :=
  Real.add φ (sa (Cpx.mul w (cexpR (Real.neg φ))) (onCircle_mul hw (cexpR_onCircle _)))

theorem la_def (φ : Real) (w : Cpx) (hw : Quat.OnCircle w) : la φ w hw =
    Real.add φ (sa (Cpx.mul w (cexpR (Real.neg φ))) (onCircle_mul hw (cexpR_onCircle _))) := rfl

/-- `w` lies in the closed half circle centred at `e(φ)`. -/
def Near (φ : Real) (w : Cpx) : Prop := Real.NonNeg (Cpx.mul w (cexpR (Real.neg φ))).re

theorem near_def (φ : Real) (w : Cpx) : Near φ w = Real.NonNeg (Cpx.mul w (cexpR (Real.neg φ))).re := rfl

theorem cexpR_mul_neg (φ : Real) : Cpx.Eqv (Cpx.mul (cexpR φ) (cexpR (Real.neg φ))) Cpx.one :=
  Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add _ _)) (Cpx.eqv_trans (cexpR_congr
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [φ]) (Ring.v 0 + -Ring.v 0) 0 rfl)) cexpR_zero)

/-- The centre is interior: there the real part is `1`. -/
theorem near_center (φ : Real) : Real.Eqv (Cpx.mul (cexpR φ) (cexpR (Real.neg φ))).re Real.one :=
  (cexpR_mul_neg φ).1

/-- **The local inverse** at every point of the circle. -/
theorem cexpR_la {φ : Real} {w : Cpx} (hw : Quat.OnCircle w) (h : Near φ w) : Cpx.Eqv (cexpR (la φ w hw)) w :=
  Cpx.eqv_trans (cexpR_add φ _) (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl (cexpR φ)) (cexpR_sa _ h))
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl (cexpR φ)) (Cpx.mul_comm w (cexpR (Real.neg φ))))
      (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc (cexpR φ) (cexpR (Real.neg φ)) w))
        (Cpx.eqv_trans (Cpx.mul_congr (cexpR_mul_neg φ) (Cpx.eqv_refl w))
          (Cpx.eqv_trans (Cpx.mul_comm _ _) (Cpx.mul_one w))))))

theorem sub_mul_right (w w' r : Cpx) :
    Cpx.Eqv (Cpx.add (Cpx.mul w r) (Cpx.neg (Cpx.mul w' r))) (Cpx.mul (Cpx.add w (Cpx.neg w')) r) :=
  let ρ := Ring.env Real.cring [w.re, w.im, w'.re, w'.im, r.re, r.im]
  ⟨Ring.eqv_of_check Real.cring ρ
      (Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 5) + -(Ring.v 2 * Ring.v 4 + -(Ring.v 3 * Ring.v 5)))
      ((Ring.v 0 + -Ring.v 2) * Ring.v 4 + -((Ring.v 1 + -Ring.v 3) * Ring.v 5)) rfl,
   Ring.eqv_of_check Real.cring ρ
      (Ring.v 0 * Ring.v 5 + Ring.v 1 * Ring.v 4 + -(Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 4))
      ((Ring.v 0 + -Ring.v 2) * Ring.v 5 + (Ring.v 1 + -Ring.v 3) * Ring.v 4) rfl⟩

theorem close_add_left (φ : Real) {x y : Real} {e : SFrac} (h : Real.Close x y e) :
    Real.Close (Real.add φ x) (Real.add φ y) e :=
  ⟨Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [φ, x, y]) (Ring.v 1 + -Ring.v 2)
      (Ring.v 0 + Ring.v 1 + -(Ring.v 0 + Ring.v 2)) rfl) (Real.eqv_refl _) h.1,
   Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [φ, x, y]) (Ring.v 2 + -Ring.v 1)
      (Ring.v 0 + Ring.v 2 + -(Ring.v 0 + Ring.v 1)) rfl) (Real.eqv_refl _) h.2⟩

/-- **The cover is locally trivial**: over the half circle centred at any `e(φ)`, the angles of `w` are
exactly the `la φ w + K` for integers `K`, each for one `K`; and the local inverse is continuous. -/
theorem locally_trivial (φ : Real) :
    (∀ (w : Cpx) (hw : Quat.OnCircle w), Near φ w → ∀ θ, Cpx.Eqv (cexpR θ) w ↔
      ∃ K : Weight, Real.Eqv θ (Real.add (la φ w hw) (intR K))) ∧
    (∀ (w : Cpx) (hw : Quat.OnCircle w) (K L : Weight),
      Real.Eqv (Real.add (la φ w hw) (intR K)) (Real.add (la φ w hw) (intR L)) → Isometric K L) ∧
    ∀ (w w' : Cpx) (hw : Quat.OnCircle w) (hw' : Quat.OnCircle w'), Near φ w → Near φ w' → ∀ j,
      Real.Le (absC (Cpx.add w (Cpx.neg w'))) (Real.ofRat (SFrac.dyadic (j + 2))) →
      Real.Close (la φ w hw) (la φ w' hw') (tj j) :=
  ⟨fun w hw h θ => by
    have hl := cexpR_la hw h
    refine ⟨fun e => ?_, fun ⟨K, hK⟩ => ?_⟩
    · obtain ⟨K, hK⟩ := (cexpR_eqv_iff θ (la φ w hw)).1 (Cpx.eqv_trans e (Cpx.eqv_symm hl))
      exact ⟨K, Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, la φ w hw]) (Ring.v 0)
        (Ring.v 1 + (Ring.v 0 + -Ring.v 1)) rfl) (Real.add_congr (Real.eqv_refl _) hK)⟩
    · exact Cpx.eqv_trans ((cexpR_eqv_iff θ (la φ w hw)).2 ⟨K, Real.eqv_trans (Real.add_congr hK (Real.eqv_refl _))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [la φ w hw, intR K]) (Ring.v 0 + Ring.v 1 + -Ring.v 0)
          (Ring.v 1) rfl)⟩) hl,
   fun w hw K L h => by
    have h' : Real.Eqv (intR K) (intR L) := Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [la φ w hw, intR K]) (Ring.v 1) (-Ring.v 0 + (Ring.v 0 + Ring.v 1)) rfl)
      (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) h)
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [la φ w hw, intR L]) (-Ring.v 0 + (Ring.v 0 + Ring.v 1)) (Ring.v 1) rfl))
    exact (SFrac.ofInt_eqv_iff K L).1 ((Real.ofRat_eqv_iff _ _).1 h'),
   fun w w' hw hw' h h' j hd => by
    have hR := cexpR_onCircle (Real.neg φ)
    have hd' : Real.Le (absC (Cpx.add (Cpx.mul w (cexpR (Real.neg φ))) (Cpx.neg (Cpx.mul w' (cexpR (Real.neg φ))))))
        (Real.ofRat (SFrac.dyadic (j + 2))) :=
      Real.le_congr' (Real.eqv_symm (Real.eqv_trans (absC_congr (sub_mul_right w w' (cexpR (Real.neg φ))))
        (Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (absC_of_onCircle hR)) (Real.mul_one _)))))
        (Real.eqv_refl _) hd
    exact close_add_left φ (sa_close (onCircle_mul hw hR) (onCircle_mul hw' hR) h h' j hd')⟩
/-- `ω` is a modulus of continuity of `γ` on `[0, 1]`. (That `γ` runs on the circle is a separate hypothesis.) -/
def PathMod (γ : Real → Cpx) (ω : Nat → Nat) : Prop :=
  ∀ n s t, Real.Le Real.zero s → Real.Le s Real.one → Real.Le Real.zero t → Real.Le t Real.one →
    Real.Close s t (SFrac.dyadic (ω n)) → Real.Le (absC (Cpx.add (γ s) (Cpx.neg (γ t)))) (Real.ofRat (SFrac.dyadic n))

/-- `PathMod γ ω` unfolds to its defining statement. -/
theorem pathMod_def (γ : Real → Cpx) (ω : Nat → Nat) : PathMod γ ω =
    ∀ n s t, Real.Le Real.zero s → Real.Le s Real.one → Real.Le Real.zero t → Real.Le t Real.one →
      Real.Close s t (SFrac.dyadic (ω n)) → Real.Le (absC (Cpx.add (γ s) (Cpx.neg (γ t)))) (Real.ofRat (SFrac.dyadic n)) :=
  rfl



/-- A path respects equality on `[0, 1]`. -/
theorem pm_congr {γ : Real → Cpx} {ω : Nat → Nat} (hm : PathMod γ ω) {s t : Real}
    (hs0 : Real.Le Real.zero s) (hs1 : Real.Le s Real.one) (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one)
    (h : Real.Eqv s t) : Cpx.Eqv (γ s) (γ t) :=
  have hc : ∀ n, CClose (γ s) (γ t) (SFrac.dyadic n) := fun n =>
    cclose_of_absC_le (hm n s t hs0 hs1 ht0 ht1 (Real.close_of_eqv' h (SFrac.dyadic_nonneg _)))
  ⟨Real.eqv_of_close_dyadic fun n => (hc n).1, Real.eqv_of_close_dyadic fun n => (hc n).2⟩

/-- Multiplying by `t ∈ [0, 1]` keeps closeness. -/
theorem close_mul_left {t a b : Real} {e : SFrac} (ht0 : Real.NonNeg t) (ht1 : Real.Le t Real.one)
    (he : SFrac.le SFrac.zero e) (h : Real.Close a b e) : Real.Close (Real.mul t a) (Real.mul t b) e :=
  have hE : Real.NonNeg (Real.ofRat e) := Real.nonNeg_ofRat he
  have hte : Real.Le (Real.mul t (Real.ofRat e)) (Real.ofRat e) :=
    Real.le_congr' (Real.mul_comm _ _) (Real.mul_one _) (Real.mul_le_mul_of_nonNeg_left ht1 hE)
  ⟨Real.le_trans' (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, a, b])
      (Ring.v 0 * (Ring.v 1 + -Ring.v 2)) (Ring.v 0 * Ring.v 1 + -(Ring.v 0 * Ring.v 2)) rfl) (Real.eqv_refl _)
      (Real.mul_le_mul_of_nonNeg_left h.1 ht0)) hte,
   Real.le_trans' (Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, a, b])
      (Ring.v 0 * (Ring.v 2 + -Ring.v 1)) (Ring.v 0 * Ring.v 2 + -(Ring.v 0 * Ring.v 1)) rfl) (Real.eqv_refl _)
      (Real.mul_le_mul_of_nonNeg_left h.2 ht0)) hte⟩

theorem close_mul_right {a s t : Real} {e : SFrac} (ha0 : Real.NonNeg a) (ha1 : Real.Le a Real.one)
    (he : SFrac.le SFrac.zero e) (h : Real.Close s t e) : Real.Close (Real.mul s a) (Real.mul t a) e :=
  Real.close_congr (Real.mul_comm _ _) (Real.mul_comm _ _) (close_mul_left ha0 ha1 he h)

/-- The `j`-th sample time `t · j/2ᴺ`. -/
def sT (N j : Nat) (t : Real) : Real := Real.mul t (Real.ofRat (SFrac.dyad (zofNat j) N))

theorem sT_mem {N j : Nat} (hj : j ≤ 2 ^ N) {t : Real} (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one) :
    Real.Le Real.zero (sT N j t) ∧ Real.Le (sT N j t) Real.one :=
  have hg := grid_mem hj
  have ht0' := (Real.le_zero_iff_nonNeg t).1 ht0
  have hg0 := (Real.le_zero_iff_nonNeg _).1 hg.1
  ⟨(Real.le_zero_iff_nonNeg _).2 (Real.nonNeg_mul ht0' hg0),
   Real.le_congr' (Real.eqv_refl _) (Real.mul_one _) (Real.mul_le_mul' ht1 hg.2 ht0' Real.nonNeg_one)⟩

/-- The `j`-th step `γ(s_{j+1}) γ(s_j)*`. -/
def stepT (γ : Real → Cpx) (N j : Nat) (t : Real) : Cpx := Cpx.mul (γ (sT N (j + 1) t)) (conj (γ (sT N j t)))

theorem stepT_onCircle {γ : Real → Cpx} (hγ : ∀ t, Quat.OnCircle (γ t)) (N j : Nat) (t : Real) :
    Quat.OnCircle (stepT γ N j t) := onCircle_mul (hγ _) (conj_onCircle (hγ _))

/-- The winding of the samples up to `j`. -/
def windT (γ : Real → Cpx) (hγ : ∀ t, Quat.OnCircle (γ t)) (N : Nat) (t : Real) : Nat → Real
  | 0 => Real.zero
  | j + 1 => Real.add (windT γ hγ N t j) (sa (stepT γ N j t) (stepT_onCircle hγ N j t))

/-- **The lift of a path**: `θ(t) = θ₀ + Σⱼ sa(γ(t(j+1)/2ᴺ) γ(t j/2ᴺ)*)`. -/
def liftC (γ : Real → Cpx) (hγ : ∀ t, Quat.OnCircle (γ t)) (N : Nat) (θ0 : Real) (t : Real) : Real :=
  Real.add θ0 (windT γ hγ N t (2 ^ N))

theorem liftC_def (γ : Real → Cpx) (hγ : ∀ t, Quat.OnCircle (γ t)) (N : Nat) (θ0 t : Real) :
    liftC γ hγ N θ0 t = Real.add θ0 (windT γ hγ N t (2 ^ N)) := rfl

section LiftLaws

variable {γ : Real → Cpx} (hγ : ∀ t, Quat.OnCircle (γ t)) {ω : Nat → Nat} (hm : PathMod γ ω)

/-- Consecutive samples are within `1/2ᴺ`. -/
theorem sT_close (N j : Nat) {t : Real} (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one) :
    Real.Close (sT N j t) (sT N (j + 1) t) (SFrac.dyadic N) :=
  close_mul_left ((Real.le_zero_iff_nonNeg t).1 ht0) ht1 (SFrac.dyadic_nonneg N) (grid_close j N)

include hγ hm in
/-- The steps at the level `ω 4` turn by at most a quarter. -/
theorem stepT_re {j : Nat} (hj : j < 2 ^ ω 4) {t : Real} (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one) :
    Real.NonNeg (stepT γ (ω 4) j t).re :=
  have m1 := sT_mem (N := ω 4) hj ht0 ht1
  have m0 := sT_mem (N := ω 4) (Nat.le_of_lt hj) ht0 ht1
  re_nonneg_of_close (hγ _) (hγ _) (Real.le_congr' (absC_sub_comm _ _) (Real.eqv_refl _)
    (hm 4 _ _ m0.1 m0.2 m1.1 m1.2 (sT_close (ω 4) j ht0 ht1)))

include hγ hm in
/-- `e(windT j) = γ(s_j) γ(s_0)*`. -/
theorem cexpR_windT {t : Real} (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one) :
    (j : Nat) → j ≤ 2 ^ ω 4 →
      Cpx.Eqv (cexpR (windT γ hγ (ω 4) t j)) (Cpx.mul (γ (sT (ω 4) j t)) (conj (γ (sT (ω 4) 0 t))))
  | 0, _ => Cpx.eqv_trans cexpR_zero (Cpx.eqv_symm (DPath.conj_mul_self' (hγ _)))
  | j + 1, hj =>
    let A := γ (sT (ω 4) j t)
    let B := conj (γ (sT (ω 4) 0 t))
    let C := γ (sT (ω 4) (j + 1) t)
    let D := conj (γ (sT (ω 4) j t))
    Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr (cexpR_windT ht0 ht1 j (Nat.le_of_succ_le hj))
        (cexpR_sa (stepT_onCircle hγ _ j t) (stepT_re hγ hm hj ht0 ht1)))
      (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [A, B, C, D])
          (Ring.v 0 * Ring.v 1 * (Ring.v 2 * Ring.v 3)) (Ring.v 2 * Ring.v 1 * (Ring.v 3 * Ring.v 0)) rfl)
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (conj_mul_self_eqv_one (hγ _))) (Cpx.mul_one _))))

theorem sT_zero (N : Nat) (t : Real) : Real.Eqv (sT N 0 t) Real.zero :=
  Real.eqv_trans (Real.mul_congr (Real.eqv_refl t) ((Real.ofRat_eqv_iff _ _).2 (dyad_zero N)))
    (Ring.CRing.mul_zero Real.cring t)

theorem sT_top (N : Nat) (t : Real) : Real.Eqv (sT N (2 ^ N) t) t :=
  Real.eqv_trans (Real.mul_congr (Real.eqv_refl t) ((Real.ofRat_eqv_iff _ _).2 (dyad_one N))) (Real.mul_one t)

include hγ hm in
/-- **The lift lies over the path.** -/
theorem liftC_isLift {θ0 : Real} (h0 : Cpx.Eqv (cexpR θ0) (γ Real.zero)) :
    IsLift γ (liftC γ hγ (ω 4) θ0) := fun t ht0 ht1 =>
  have mt := sT_mem (N := ω 4) (Nat.le_refl _) ht0 ht1
  have m0 := sT_mem (N := ω 4) (Nat.zero_le _) ht0 ht1
  have hT : Cpx.Eqv (γ (sT (ω 4) (2 ^ ω 4) t)) (γ t) := pm_congr hm mt.1 mt.2 ht0 ht1 (sT_top _ t)
  have hZ : Cpx.Eqv (γ (sT (ω 4) 0 t)) (γ Real.zero) :=
    pm_congr hm m0.1 m0.2 zero_mem.1 zero_mem.2 (sT_zero _ t)
  Cpx.eqv_trans (cexpR_add _ _) (Cpx.eqv_trans (Cpx.mul_congr h0 (Cpx.eqv_trans
      (cexpR_windT hγ hm ht0 ht1 (2 ^ ω 4) (Nat.le_refl _)) (Cpx.mul_congr hT (conj_congr hZ))))
    (Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [γ Real.zero, γ t, conj (γ Real.zero)])
        (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * (Ring.v 0 * Ring.v 2)) rfl)
      (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (DPath.conj_mul_self' (hγ _))) (Cpx.mul_one _))))

theorem absC_conj_sub (a b : Cpx) :
    Real.Eqv (absC (Cpx.add (conj a) (Cpx.neg (conj b)))) (absC (Cpx.add a (Cpx.neg b))) :=
  Real.sqrt_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a.re, a.im, b.re, b.im])
    ((Ring.v 0 + -Ring.v 2) * (Ring.v 0 + -Ring.v 2) + (-Ring.v 1 + -(-Ring.v 3)) * (-Ring.v 1 + -(-Ring.v 3)))
    ((Ring.v 0 + -Ring.v 2) * (Ring.v 0 + -Ring.v 2) + (Ring.v 1 + -Ring.v 3) * (Ring.v 1 + -Ring.v 3)) rfl)

include hγ hm in
/-- The steps move little when the time moves little. -/
theorem stepT_close {n j : Nat} (hj : j < 2 ^ ω 4) {s t : Real}
    (hs0 : Real.Le Real.zero s) (hs1 : Real.Le s Real.one) (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one)
    (hc : Real.Close s t (SFrac.dyadic (ω (n + ω 4 + 3)))) :
    Real.Le (absC (Cpx.add (stepT γ (ω 4) j s) (Cpx.neg (stepT γ (ω 4) j t))))
      (Real.ofRat (SFrac.dyadic (n + ω 4 + 2))) := by
  let N := ω 4
  have g : ∀ i, i ≤ 2 ^ N → Real.Le (absC (Cpx.add (γ (sT N i s)) (Cpx.neg (γ (sT N i t)))))
      (Real.ofRat (SFrac.dyadic (n + N + 3))) := fun i hi =>
    have ms := sT_mem hi hs0 hs1
    have mt := sT_mem hi ht0 ht1
    have hg := grid_mem hi
    hm _ _ _ ms.1 ms.2 mt.1 mt.2 (close_mul_right ((Real.le_zero_iff_nonNeg _).1 hg.1) hg.2
      (SFrac.dyadic_nonneg _) hc)
  have h1 := g (j + 1) hj
  have h2 := Real.le_congr' (Real.eqv_symm (absC_conj_sub _ _)) (Real.eqv_refl _) (g j (Nat.le_of_lt hj))
  exact Real.le_trans' (absC_mul_sub_le (conj_onCircle (hγ _)) (hγ _))
    (Real.le_congr' (Real.eqv_refl _) (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _))
      ((Real.ofRat_eqv_iff _ _).2 (SFrac.dyadic_add_dyadic (n + N + 2)))) (Real.add_le_add' h1 h2))

include hγ hm in
/-- The windings at nearby times are close. -/
theorem windT_close {n : Nat} {s t : Real}
    (hs0 : Real.Le Real.zero s) (hs1 : Real.Le s Real.one) (ht0 : Real.Le Real.zero t) (ht1 : Real.Le t Real.one)
    (hc : Real.Close s t (SFrac.dyadic (ω (n + ω 4 + 3)))) :
    (k : Nat) → k ≤ 2 ^ ω 4 →
      Real.Close (windT γ hγ (ω 4) s k) (windT γ hγ (ω 4) t k) (SFrac.mul (SFrac.ofNat k) (tj (n + ω 4)))
  | 0, _ => Real.close_of_eqv' (Real.eqv_refl _) (SFrac.mul_nonneg (SFrac.ofNat_nonneg 0)
      (SFrac.mul_nonneg (Nat.le_of_ble_eq_true rfl) (SFrac.dyadic_nonneg _)))
  | k + 1, hk =>
    have ih := windT_close hs0 hs1 ht0 ht1 hc k (Nat.le_of_succ_le hk)
    have hsa := sa_close (stepT_onCircle hγ _ k s) (stepT_onCircle hγ _ k t) (stepT_re hγ hm hk hs0 hs1)
      (stepT_re hγ hm hk ht0 ht1) (n + ω 4) (stepT_close hγ hm hk hs0 hs1 ht0 ht1 hc)
    Real.close_mono (Real.close_add ih hsa) (SFrac.le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.ofNat k, tj (n + ω 4)])
          (Ring.v 0 * Ring.v 1 + Ring.v 1) ((Ring.v 0 + 1) * Ring.v 1) rfl)
        (SFrac.mul_congr (SFrac.eqv_symm (SFrac.ofNat_add k 1)) (SFrac.eqv_refl _))) (SFrac.le_refl _))

/-- `0 ≤ 9/32`. -/
theorem c7_36_nonneg : SFrac.le SFrac.zero (c7 36) := Nat.le_of_ble_eq_true rfl

/-- `9/32 ≤ 1`. -/
theorem c7_36_le_one : SFrac.le (c7 36) SFrac.one := Nat.le_of_ble_eq_true rfl

/-- `2ᴺ · (9/32)/2ⁿ⁺ᴺ ≤ 1/2ⁿ`. -/
theorem pow_tj_le (n N : Nat) : SFrac.le (SFrac.mul (SFrac.ofNat (2 ^ N)) (tj (n + N))) (SFrac.dyadic n) :=
  have h0 : SFrac.Eqv (SFrac.mul (c7 36) (SFrac.mul (SFrac.ofNat (2 ^ N)) (SFrac.dyadic (n + N))))
      (SFrac.mul (SFrac.ofNat (2 ^ N)) (tj (n + N))) :=
    Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.ofNat (2 ^ N), c7 36, SFrac.dyadic (n + N)])
      (Ring.v 1 * (Ring.v 0 * Ring.v 2)) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) rfl
  have h1 : SFrac.le (SFrac.mul (SFrac.ofNat (2 ^ N)) (SFrac.dyadic (n + N))) (SFrac.dyadic n) :=
    SFrac.mul_dyadic_le (Nat.le_refl (2 ^ N)) n
  have h2 : SFrac.le (SFrac.mul (c7 36) (SFrac.mul (SFrac.ofNat (2 ^ N)) (SFrac.dyadic (n + N))))
      (SFrac.mul (c7 36) (SFrac.dyadic n)) :=
    SFrac.le_congr (SFrac.mul_comm _ _) (SFrac.mul_comm _ _) (SFrac.mul_le_mul_of_nonneg_right h1 c7_36_nonneg)
  have h3 : SFrac.le (SFrac.mul (c7 36) (SFrac.dyadic n)) (SFrac.dyadic n) :=
    SFrac.le_congr (SFrac.eqv_refl _) (SFrac.eqv_trans (SFrac.mul_comm _ _) (SFrac.mul_one _))
      (SFrac.mul_le_mul_of_nonneg_right c7_36_le_one (SFrac.dyadic_nonneg n))
  SFrac.le_trans (SFrac.le_congr h0 (SFrac.eqv_refl _) h2) h3

include hγ hm in
/-- **The lift has a modulus of continuity.** -/
theorem liftC_unifCont (θ0 : Real) : UnifCont (liftC γ hγ (ω 4) θ0) (fun n => ω (n + ω 4 + 3)) :=
  fun n s t hs0 hs1 ht0 ht1 hc =>
    have hw := windT_close hγ hm hs0 hs1 ht0 ht1 hc (2 ^ ω 4) (Nat.le_refl _)
    Real.close_mono (Real.close_mono (Real.close_add (Real.close_of_eqv' (Real.eqv_refl θ0) (SFrac.le_refl _)) hw)
      (SFrac.le_congr (SFrac.eqv_symm (SFrac.zero_add _)) (SFrac.eqv_refl _) (SFrac.le_refl _)))
      (pow_tj_le n (ω 4))

end LiftLaws

/-- **Existence of continuous lifts**: a path on the circle with a modulus of continuity on
`[0, 1]` and a starting angle `θ₀` over `γ(0)` has a lift with a modulus of continuity, starting
near `θ₀` up to a whole number of turns — and, by `lift_unique`, every two such lifts from the same
start agree. -/
theorem lift_exists {γ : Real → Cpx} (hγ : ∀ t, Quat.OnCircle (γ t)) {ω : Nat → Nat} (hm : PathMod γ ω)
    {θ0 : Real} (h0 : Cpx.Eqv (cexpR θ0) (γ Real.zero)) :
    ∃ θ : Real → Real, IsLift γ θ ∧ UnifCont θ (fun n => ω (n + ω 4 + 3)) ∧
      ∃ K : Weight, Real.Eqv (Real.add (θ Real.zero) (Real.neg θ0)) (intR K) :=
  ⟨liftC γ hγ (ω 4) θ0, liftC_isLift hγ hm h0, liftC_unifCont hγ hm θ0,
   (cexpR_eqv_iff _ _).1 (Cpx.eqv_trans (liftC_isLift hγ hm h0 _ zero_mem.1 zero_mem.2) (Cpx.eqv_symm h0))⟩

/-- `a − c = b` when `a − b = c`. -/
theorem sub_swap (a b c : Real) (h : Real.Eqv (Real.add a (Real.neg b)) c) :
    Real.Eqv (Real.add a (Real.neg c)) b :=
  Real.eqv_trans (Real.add_congr (Real.eqv_refl a) (Real.neg_congr (Real.eqv_symm h)))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b])
      (Ring.v 0 + -(Ring.v 0 + -Ring.v 1)) (Ring.v 1) rfl)

/-- **Existence of continuous lifts from a given start**: a path on the circle with a modulus of
continuity on `[0, 1]` and an angle `θ₀` over `γ(0)` has a lift with a modulus of continuity that
starts at `θ₀`: the lift of `lift_exists` shifted by the whole number of turns `K` (`e(−K) = 1`).
By `lift_unique` it is the only one. -/
theorem lift_exists_from {γ : Real → Cpx} (hγ : ∀ t, Quat.OnCircle (γ t)) {ω : Nat → Nat}
    (hm : PathMod γ ω) {θ0 : Real} (h0 : Cpx.Eqv (cexpR θ0) (γ Real.zero)) :
    ∃ θ : Real → Real, IsLift γ θ ∧ UnifCont θ (fun n => ω (n + ω 4 + 3)) ∧
      Real.Eqv (θ Real.zero) θ0 :=
  let ⟨θ, hl, hu, K, hK⟩ := lift_exists hγ hm h0
  have hk : Cpx.Eqv (cexpR (Real.neg (intR K))) Cpx.one := cexpR_neg_eqv_one (cexpR_intR K)
  ⟨fun t => Real.add (θ t) (Real.neg (intR K)),
   fun t ht0 ht1 => Cpx.eqv_trans (cexpR_add _ _)
     (Cpx.eqv_trans (Cpx.mul_congr (hl t ht0 ht1) hk) (Cpx.mul_one _)),
   fun n s t hs0 hs1 ht0 ht1 hc =>
     Real.close_mono
       (Real.close_add (hu n s t hs0 hs1 ht0 ht1 hc)
         (Real.close_of_eqv' (Real.eqv_refl (Real.neg (intR K))) (SFrac.le_refl _)))
       (SFrac.le_congr (SFrac.eqv_symm (SFrac.add_zero _)) (SFrac.eqv_refl _) (SFrac.le_refl _)),
   sub_swap _ _ _ hK⟩

/-- The local inverse around `1` is the small angle. -/
theorem la_zero {w : Cpx} (hw : Quat.OnCircle w) : Real.Eqv (la Real.zero w hw) (sa w hw) :=
  Real.eqv_trans (Ring.CRing.zero_add Real.cring _) (sa_congr _ hw (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl w)
    (Cpx.eqv_trans (cexpR_congr (Ring.CRing.neg_zero Real.cring)) cexpR_zero)) (Cpx.mul_one w)))

/-- The loop visiting every corner in turn: any number `n` of rounds winds `n` times, no bound on `n` -/
theorem everyCorner_wind (n m : Nat) :
    Real.Eqv ((nLoop 1 m (Nat.two_pow_pos m)).wind (2 ^ (m + 2) * n)) (intR (zofNat n)) := by
  let P := nLoop 1 m (Nat.two_pow_pos m)
  let θ : Nat → Real := fun k => Real.ofRat (SFrac.dyad (zofNat k) (m + 2))
  let s := Real.ofRat (SFrac.dyad (zofNat 1) (m + 2))
  have hover : ∀ k, Cpx.Eqv (cexpR (θ k)) (P.pt k) := fun k => by
    show Cpx.Eqv _ (pow (rot (m+2)) (1 * k)); rw [Nat.one_mul]
    exact Cpx.eqv_trans (cexpR_dyad (zofNat k) m) (cexpW_ofNat k (m+2))
  have h0 : Real.Eqv (θ 0) Real.zero := (Real.ofRat_eqv_iff _ _).2 (dyad_zero _)
  have sy : ∀ k, Isometric (zofNat (k+1)) (zadd (zofNat k) (zofNat 1)) := fun k => by
    show k + 1 + (0+0) = 0 + (k+1)
    exact (Nat.zero_add (k+1)).symm
  have hd : ∀ k, Real.Eqv (Real.add (θ (k+1)) (Real.neg (θ k))) s := fun k =>
    Real.eqv_trans (Real.add_congr (Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_trans
      (SFrac.dyad_congr (sy k) _) (Real.dyad_zadd _ _ _))) (Real.ofRat_add _ _)) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ k, s]) (Ring.v 0 + Ring.v 1 + -Ring.v 0) (Ring.v 1) rfl)
  have hs1 : Real.Le s quarterR := by
    have hb := grid_close 0 (m+2)
    exact Real.le_trans' (Real.le_of_eqv ((Real.ofRat_eqv_iff _ _).2 (dy1 (m+2)))) ((Real.le_ofRat_iff _ _).2
      (SFrac.le_trans (SFrac.dyadic_anti (Nat.le_add_left 2 m)) (Nat.le_of_ble_eq_true rfl)))
  have hs0 : Real.NonNeg s := Real.nonNeg_ofRat (SFrac.le_congr (SFrac.eqv_refl _) (SFrac.eqv_symm (dy1 _)) (SFrac.dyadic_nonneg _))
  have hs2 : Real.Le (Real.neg s) quarterR := Real.le_trans' (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
    (Ring.env Real.cring [s]) (Ring.v 0 + Ring.v 0) (Ring.v 0 + -(-Ring.v 0)) rfl) (Real.nonNeg_add hs0 hs0)) hs1
  have hu := DPath.lift_unique P (θ 0) θ hover (Real.eqv_refl _)
    (fun k => Real.le_congr' (Real.eqv_symm (hd k)) (Real.eqv_refl _) hs1)
    (fun k => Real.le_congr' (Real.neg_congr (Real.eqv_symm (hd k))) (Real.eqv_refl _) hs2) (hover 0) (2^(m+2)*n)
  have hw : Real.Eqv (P.wind (2^(m+2)*n)) (θ (2^(m+2)*n)) :=
    Real.eqv_symm (Real.eqv_trans hu (Real.eqv_trans (P.lift_eqv _ _) (Real.eqv_trans (Real.add_congr h0 (Real.eqv_refl _))
      (Ring.CRing.zero_add Real.cring _))))
  refine Real.eqv_trans hw ((Real.ofRat_eqv_iff _ _).2 ?_)
  show 2 ^ (m + 2) * n * 2 ^ 0 + 0 * 2 ^ (m + 2) = 0 * 2 ^ 0 + n * 2 ^ (m + 2)
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.mul_comm]

end Circle

end Geometry
