import Geometry.«44_SelfDoublingIsCappedAtTheOctonions»

/-!
# 45 — The mediator is a Hopf fibration

(Title from the author's outline, 2026-12-21.)

In the quaternions (module 39; level 2 of the doubling tower, module 44), the square roots of
`−1` form a sphere, and conjugating `i` by unit quaternions maps the 3-sphere onto it with circles
as fibres. No axioms.

* **The sphere of mediators.** `m² = −1` exactly when `m` has real part `0` and
  `b² + c² + d² = 1` (`Quat.mul_self_eqv_neg_one_iff`); equivalently, `m` is a geometric mean of
  `φ` and `ψ` (`Quat.mid_phi_psi_iff_unitImag`, via module 39). The case split uses apartness:
  if the real part were apart from `0` it would be invertible, forcing the imaginary part to `0`
  and `m² = a² ≥ 0`.
* **The Hopf map** `hopf q = q i q̄` sends every quaternion with `|q|² = 1` to the sphere
  (`Quat.hopf_unitImag`): its real part is `0` and `|hopf q|² = |q|⁴`.
* **Onto** (`Quat.hopf_onto`): for every `p` on the sphere, some `q` with `|q|² = 1` has
  `hopf q = p`. Approximate splitting decides whether `p` is apart from `−i` (`x > −1`) or from
  `i` (`x < 1`); then `q = (1 + x − z j + y k)/√(2(1 + x))`, or
  `q = (−z + y i + (1 − x) j)/√(2(1 − x))`.
* **The fibres are circles** (`Quat.hopf_fiber`): for `|q|² = |q'|² = 1`,
  `hopf q = hopf q'` iff `q' = q c` for a complex number `c` on the unit circle; `c ↦ q c` is
  injective (`Quat.circle_injective`), and the circle is exactly what fixes `i`
  (`Quat.hopf_ofCpx`, `Quat.complex_of_hopf_eqv_i`).
* **Over each of two charts the 3-sphere is the chart times the circle** (`Quat.chart_plus`, `Quat.chart_minus`). This is
  the algebra of a fibration: continuity is not stated, and that no continuous section exists over the whole sphere is
  classical and not formalized.
-/

namespace Geometry

open NumberTheory

namespace Quat

/-! ## Conjugation, norm, sphere -/

/-- The conjugate `a − b i − c j − d k`. -/
def conj (q : Quat) : Quat := ⟨q.a, Real.neg q.b, Real.neg q.c, Real.neg q.d⟩

/-- The sum of squares `a² + b² + c² + d²`. -/
def nsq (q : Quat) : Real :=
  Real.add (Real.add (Real.add (Real.mul q.a q.a) (Real.mul q.b q.b)) (Real.mul q.c q.c))
    (Real.mul q.d q.d)

/-- The sum of squares of the imaginary part, `b² + c² + d²`. -/
def imSq (q : Quat) : Real :=
  Real.add (Real.add (Real.mul q.b q.b) (Real.mul q.c q.c)) (Real.mul q.d q.d)

/-- `|q|² = 1`: the 3-sphere. -/
def NormOne (q : Quat) : Prop := Real.Eqv (nsq q) Real.one

/-- Real part `0` and `b² + c² + d² = 1`: the unit sphere of imaginary quaternions. -/
def UnitImag (m : Quat) : Prop := Real.Eqv m.a Real.zero ∧ Real.Eqv (imSq m) Real.one

/-- The Hopf map `q ↦ q i q̄`. -/
def hopf (q : Quat) : Quat := NumberTheory.Quat.mul (NumberTheory.Quat.mul q NumberTheory.Quat.i) (conj q)

/-- Each component multiplied by a real. -/
def smul (s : Real) (q : Quat) : Quat :=
  ⟨Real.mul s q.a, Real.mul s q.b, Real.mul s q.c, Real.mul s q.d⟩

/-- A complex number `x + y i` as the quaternion `x + y i`. -/
def ofCpx (z : Cpx) : Quat := ⟨z.re, z.im, Real.zero, Real.zero⟩

/-- `z` lies on the unit circle: `x² + y² = 1`. -/
def OnCircle (z : Cpx) : Prop := Real.Eqv (Real.add (Real.mul z.re z.re) (Real.mul z.im z.im)) Real.one

theorem normOne_def (q : Quat) : NormOne q = Real.Eqv (nsq q) Real.one := rfl
theorem unitImag_def (m : Quat) :
    UnitImag m = (Real.Eqv m.a Real.zero ∧ Real.Eqv (imSq m) Real.one) := rfl
theorem hopf_def (q : Quat) :
    hopf q = NumberTheory.Quat.mul (NumberTheory.Quat.mul q NumberTheory.Quat.i) (conj q) := rfl
theorem onCircle_def (z : Cpx) :
    OnCircle z = Real.Eqv (Real.add (Real.mul z.re z.re) (Real.mul z.im z.im)) Real.one := rfl

/-! ## Expressions for the normalizer -/

def conjE (q : Quad Ring.Expr) : Quad Ring.Expr :=
  ⟨q.a, Ring.Expr.neg q.b, Ring.Expr.neg q.c, Ring.Expr.neg q.d⟩
def iE : Quad Ring.Expr := ⟨Ring.Expr.zero, Ring.Expr.one, Ring.Expr.zero, Ring.Expr.zero⟩
def hopfE (q : Quad Ring.Expr) : Quad Ring.Expr :=
  NumberTheory.Quat.mulE (NumberTheory.Quat.mulE q iE) (conjE q)
def smulE (s : Ring.Expr) (q : Quad Ring.Expr) : Quad Ring.Expr :=
  ⟨Ring.Expr.mul s q.a, Ring.Expr.mul s q.b, Ring.Expr.mul s q.c, Ring.Expr.mul s q.d⟩
def nsqE (q : Quad Ring.Expr) : Ring.Expr :=
  Ring.Expr.add (Ring.Expr.add (Ring.Expr.add (Ring.Expr.mul q.a q.a) (Ring.Expr.mul q.b q.b))
    (Ring.Expr.mul q.c q.c)) (Ring.Expr.mul q.d q.d)
def imSqE (q : Quad Ring.Expr) : Ring.Expr :=
  Ring.Expr.add (Ring.Expr.add (Ring.Expr.mul q.b q.b) (Ring.Expr.mul q.c q.c))
    (Ring.Expr.mul q.d q.d)
def cpxE (re im : Ring.Expr) : Quad Ring.Expr := ⟨re, im, Ring.Expr.zero, Ring.Expr.zero⟩

/-- The components of one quaternion, as variables `0`–`3`. -/
def env1 (q : Quat) : Nat → Real := Ring.env Real.cring [q.a, q.b, q.c, q.d]
/-- The components of two quaternions, as variables `0`–`7`. -/
def env2 (q q' : Quat) : Nat → Real :=
  Ring.env Real.cring [q.a, q.b, q.c, q.d, q'.a, q'.b, q'.c, q'.d]

/-- The components of a quaternion and a complex number, as variables `0`–`5`. -/
def envQZ (q : Quat) (z : Cpx) : Nat → Real :=
  Ring.env Real.cring [q.a, q.b, q.c, q.d, z.re, z.im]

theorem evalQ_mulE (ρ : Nat → Real) (X Y : Quad Ring.Expr) :
    NumberTheory.Quat.evalQ ρ (NumberTheory.Quat.mulE X Y) =
      NumberTheory.Quat.mul (NumberTheory.Quat.evalQ ρ X) (NumberTheory.Quat.evalQ ρ Y) := rfl
theorem evalQ_conjE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    NumberTheory.Quat.evalQ ρ (conjE X) = conj (NumberTheory.Quat.evalQ ρ X) := rfl
theorem evalQ_iE (ρ : Nat → Real) : NumberTheory.Quat.evalQ ρ iE = NumberTheory.Quat.i := rfl
theorem evalQ_hopfE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    NumberTheory.Quat.evalQ ρ (hopfE X) = hopf (NumberTheory.Quat.evalQ ρ X) := by
  show NumberTheory.Quat.evalQ ρ (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE X iE) (conjE X)) = _
  rw [evalQ_mulE, evalQ_mulE, evalQ_iE, evalQ_conjE]; rfl
theorem evalQ_smulE (ρ : Nat → Real) (s : Ring.Expr) (X : Quad Ring.Expr) :
    NumberTheory.Quat.evalQ ρ (smulE s X) =
      smul (Ring.eval Real.cring ρ s) (NumberTheory.Quat.evalQ ρ X) := rfl
theorem evalQ_cpxE (ρ : Nat → Real) (a b : Ring.Expr) :
    NumberTheory.Quat.evalQ ρ (cpxE a b) = ofCpx ⟨Ring.eval Real.cring ρ a, Ring.eval Real.cring ρ b⟩ :=
  rfl
theorem eval_mulE (ρ : Nat → Real) (a b : Ring.Expr) :
    Ring.eval Real.cring ρ (Ring.Expr.mul a b) =
      Real.mul (Ring.eval Real.cring ρ a) (Ring.eval Real.cring ρ b) := rfl
theorem eval_nsqE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    Ring.eval Real.cring ρ (nsqE X) = nsq (NumberTheory.Quat.evalQ ρ X) := rfl
theorem eval_imSqE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    Ring.eval Real.cring ρ (imSqE X) = imSq (NumberTheory.Quat.evalQ ρ X) := rfl
theorem evalQ_env1 (q : Quat) : NumberTheory.Quat.evalQ (env1 q) (NumberTheory.Quat.vq 0) = q := rfl
theorem evalQ_env2_0 (q q' : Quat) :
    NumberTheory.Quat.evalQ (env2 q q') (NumberTheory.Quat.vq 0) = q := rfl
theorem evalQ_env2_4 (q q' : Quat) :
    NumberTheory.Quat.evalQ (env2 q q') (NumberTheory.Quat.vq 4) = q' := rfl
theorem evalQ_envQZ (q : Quat) (z : Cpx) :
    NumberTheory.Quat.evalQ (envQZ q z) (NumberTheory.Quat.vq 0) = q := rfl

/-! ## Basic laws -/

theorem conj_congr {q q' : Quat} (h : NumberTheory.Quat.Eqv q q') :
    NumberTheory.Quat.Eqv (conj q) (conj q') :=
  ⟨h.1, Real.neg_congr h.2.1, Real.neg_congr h.2.2.1, Real.neg_congr h.2.2.2⟩

theorem hopf_congr {q q' : Quat} (h : NumberTheory.Quat.Eqv q q') :
    NumberTheory.Quat.Eqv (hopf q) (hopf q') :=
  NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_congr h (NumberTheory.Quat.eqv_refl _))
    (conj_congr h)

theorem smul_eqv_of_eqv_one {s : Real} (hs : Real.Eqv s Real.one) (q : Quat) :
    NumberTheory.Quat.Eqv (smul s q) q :=
  have h : ∀ x, Real.Eqv (Real.mul s x) x := fun x =>
    Real.eqv_trans (Real.mul_congr hs (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x)
  ⟨h _, h _, h _, h _⟩

theorem mul_eqv_one {s t : Real} (hs : Real.Eqv s Real.one) (ht : Real.Eqv t Real.one) :
    Real.Eqv (Real.mul s t) Real.one :=
  Real.eqv_trans (Real.mul_congr hs ht) (Real.mul_one Real.one)

/-- `x + x = 0` gives `x = 0`. -/
theorem eqv_zero_of_add_self {x : Real} (h : Real.Eqv (Real.add x x) Real.zero) :
    Real.Eqv x Real.zero :=
  have e : Real.Eqv (Real.mul x (Real.mul (Real.add Real.one Real.one) (Real.ofRat SFrac.half)))
      (Real.mul (Real.add x x) (Real.ofRat SFrac.half)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, Real.ofRat SFrac.half])
      (Ring.v 0 * ((1 + 1) * Ring.v 1)) ((Ring.v 0 + Ring.v 0) * Ring.v 1) rfl
  Real.eqv_trans (Real.eqv_symm (Real.mul_one x))
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl x) (Real.eqv_symm Real.two_mul_half))
      (Real.eqv_trans e (Real.eqv_trans (Real.mul_congr h (Real.eqv_refl _))
        (Ring.CRing.zero_mul Real.cring _))))

/-- If `u v = 0` and `v w = 1`, then `u = 0`. -/
theorem eqv_zero_of_mul_eqv_zero {u v w : Real} (huv : Real.Eqv (Real.mul u v) Real.zero)
    (hvw : Real.Eqv (Real.mul v w) Real.one) : Real.Eqv u Real.zero :=
  Real.eqv_trans (Real.eqv_symm (Real.mul_one u))
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl u) (Real.eqv_symm hvw))
      (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _))
        (Real.eqv_trans (Real.mul_congr huv (Real.eqv_refl w))
          (Ring.CRing.zero_mul Real.cring w))))

/-- If `c² + d² = 0` then `c = 0`. -/
theorem eqv_zero_of_sq_add_sq {c d : Real}
    (h : Real.Eqv (Real.add (Real.mul c c) (Real.mul d d)) Real.zero) : Real.Eqv c Real.zero :=
  Real.eqv_of_not_apart fun ha =>
    Real.not_pos_zero (Real.pos_congr h
      (Real.pos_add_nonneg (Real.pos_mul_self_of_apart_zero ha) (Real.nonNeg_mul_self d)))

/-- `x² = 0` gives `x = 0`. -/
theorem eqv_zero_of_mul_self {x : Real} (h : Real.Eqv (Real.mul x x) Real.zero) :
    Real.Eqv x Real.zero :=
  Real.eqv_of_not_apart fun ha =>
    Real.not_pos_zero (Real.pos_congr h (Real.pos_mul_self_of_apart_zero ha))

/-! ## The sphere of mediators -/

/-- The components of `m²`: `(a² − (b² + c² + d²), 2ab, 2ac, 2ad)`. -/
theorem mul_self_components (m : Quat) :
    Real.Eqv (NumberTheory.Quat.mul m m).a (Real.add (Real.mul m.a m.a) (Real.neg (imSq m))) ∧
    Real.Eqv (NumberTheory.Quat.mul m m).b (Real.add (Real.mul m.a m.b) (Real.mul m.a m.b)) ∧
    Real.Eqv (NumberTheory.Quat.mul m m).c (Real.add (Real.mul m.a m.c) (Real.mul m.a m.c)) ∧
    Real.Eqv (NumberTheory.Quat.mul m m).d (Real.add (Real.mul m.a m.d) (Real.mul m.a m.d)) := by
  have h := NumberTheory.Quat.eqv_of_check (env1 m)
    (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 0))
    ⟨Ring.Expr.add (Ring.Expr.mul (Ring.v 0) (Ring.v 0)) (Ring.Expr.neg (imSqE (NumberTheory.Quat.vq 0))),
     Ring.Expr.add (Ring.Expr.mul (Ring.v 0) (Ring.v 1)) (Ring.Expr.mul (Ring.v 0) (Ring.v 1)),
     Ring.Expr.add (Ring.Expr.mul (Ring.v 0) (Ring.v 2)) (Ring.Expr.mul (Ring.v 0) (Ring.v 2)),
     Ring.Expr.add (Ring.Expr.mul (Ring.v 0) (Ring.v 3)) (Ring.Expr.mul (Ring.v 0) (Ring.v 3))⟩
    rfl rfl rfl rfl
  exact h

/-- The square roots of `−1` in the quaternions are exactly the unit imaginary quaternions. -/
theorem mul_self_eqv_neg_one_iff (m : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul m m) (NumberTheory.Quat.neg NumberTheory.Quat.one) ↔
      UnitImag m := by
  have ⟨ea, eb, ec, ed⟩ := mul_self_components m
  constructor
  · intro h
    -- `2ab = 2ac = 2ad = 0`
    have hb : Real.Eqv (Real.mul m.a m.b) Real.zero :=
      eqv_zero_of_add_self (Real.eqv_trans (Real.eqv_symm eb) (Real.eqv_trans h.2.1 (Ring.CRing.neg_zero Real.cring)))
    have hc : Real.Eqv (Real.mul m.a m.c) Real.zero :=
      eqv_zero_of_add_self (Real.eqv_trans (Real.eqv_symm ec) (Real.eqv_trans h.2.2.1 (Ring.CRing.neg_zero Real.cring)))
    have hd : Real.Eqv (Real.mul m.a m.d) Real.zero :=
      eqv_zero_of_add_self (Real.eqv_trans (Real.eqv_symm ed) (Real.eqv_trans h.2.2.2 (Ring.CRing.neg_zero Real.cring)))
    have hre : Real.Eqv (Real.add (Real.mul m.a m.a) (Real.neg (imSq m))) (Real.neg Real.one) :=
      Real.eqv_trans (Real.eqv_symm ea) h.1
    -- the real part is not apart from `0`: else it is invertible, `b = c = d = 0`, `a² = −1`
    have ha : Real.Eqv m.a Real.zero := Real.eqv_of_not_apart fun hap => by
      obtain ⟨w, hw⟩ := Real.exists_inv_of_apart_zero hap
      have z : ∀ {x}, Real.Eqv (Real.mul m.a x) Real.zero → Real.Eqv (Real.mul x x) Real.zero :=
        fun {x} hx => Real.eqv_trans (Real.mul_congr
          (eqv_zero_of_mul_eqv_zero (Real.eqv_trans (Real.mul_comm _ _) hx) hw) (Real.eqv_refl x))
          (Ring.CRing.zero_mul Real.cring x)
      have hS : Real.Eqv (imSq m) Real.zero :=
        Real.eqv_trans (Real.add_congr (Real.add_congr (z hb) (z hc)) (z hd))
          (Real.eqv_trans (Real.add_congr (Real.add_zero _) (Real.eqv_refl _)) (Real.add_zero _))
      exact Real.no_sqrt_neg_one m.a (Real.eqv_trans (Real.eqv_symm
        (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.eqv_trans (Real.neg_congr hS)
          (Ring.CRing.neg_zero Real.cring))) (Real.add_zero _))) hre)
    refine ⟨ha, ?_⟩
    -- `0 − S = −1`
    have e : Real.Eqv (Real.neg (imSq m)) (Real.neg Real.one) :=
      Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr
        (Real.eqv_trans (Real.mul_congr ha ha) (Ring.CRing.mul_zero Real.cring _)) (Real.eqv_refl _))
        (Ring.CRing.zero_add Real.cring _))) hre
    exact Real.eqv_trans (Real.eqv_symm (Ring.CRing.neg_neg Real.cring _))
      (Real.eqv_trans (Real.neg_congr e) (Ring.CRing.neg_neg Real.cring _))
  · intro ⟨ha, hS⟩
    have z : ∀ x, Real.Eqv (Real.add (Real.mul m.a x) (Real.mul m.a x)) Real.zero := fun x =>
      Real.eqv_trans (Real.add_congr
        (Real.eqv_trans (Real.mul_congr ha (Real.eqv_refl x)) (Ring.CRing.zero_mul Real.cring x))
        (Real.eqv_trans (Real.mul_congr ha (Real.eqv_refl x)) (Ring.CRing.zero_mul Real.cring x)))
        (Real.add_zero _)
    refine ⟨Real.eqv_trans ea ?_, Real.eqv_trans eb (Real.eqv_trans (z _) (Real.eqv_symm (Ring.CRing.neg_zero Real.cring))),
      Real.eqv_trans ec (Real.eqv_trans (z _) (Real.eqv_symm (Ring.CRing.neg_zero Real.cring))),
      Real.eqv_trans ed (Real.eqv_trans (z _) (Real.eqv_symm (Ring.CRing.neg_zero Real.cring)))⟩
    exact Real.eqv_trans (Real.add_congr
      (Real.eqv_trans (Real.mul_congr ha ha) (Ring.CRing.mul_zero Real.cring _))
      (Real.neg_congr hS)) (Ring.CRing.zero_add Real.cring _)

/-- The geometric means of `φ` and `ψ` in the quaternions (module 39) are exactly the unit
imaginary quaternions. -/
theorem mid_phi_psi_iff_unitImag (m : Quat) :
    Mid NumberTheory.Quat.Eqv NumberTheory.Quat.mul (NumberTheory.Quat.ofReal Real.phi)
      (NumberTheory.Quat.ofReal Real.psi) m ↔ UnitImag m :=
  Iff.trans (Cpx.mid_phi_psi_iff_mul_self NumberTheory.Quat.ring NumberTheory.Quat.ofRealHom m)
    (mul_self_eqv_neg_one_iff m)

/-! ## The Hopf map lands on the sphere -/

theorem hopf_re (q : Quat) : Real.Eqv (hopf q).a Real.zero :=
  Ring.eqv_of_check Real.cring (env1 q) (hopfE (NumberTheory.Quat.vq 0)).a Ring.Expr.zero rfl

theorem imSq_hopf (q : Quat) : Real.Eqv (imSq (hopf q)) (Real.mul (nsq q) (nsq q)) :=
  Ring.eqv_of_check Real.cring (env1 q) (imSqE (hopfE (NumberTheory.Quat.vq 0)))
    (Ring.Expr.mul (nsqE (NumberTheory.Quat.vq 0)) (nsqE (NumberTheory.Quat.vq 0))) rfl

/-- The Hopf map sends the 3-sphere to the sphere of mediators. -/
theorem hopf_unitImag {q : Quat} (hq : NormOne q) : UnitImag (hopf q) :=
  ⟨hopf_re q, Real.eqv_trans (imSq_hopf q) (mul_eqv_one hq hq)⟩

/-- So `hopf q` squares to `−1`: conjugating the mediator `i` by a unit gives a mediator. -/
theorem hopf_mul_self {q : Quat} (hq : NormOne q) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (hopf q) (hopf q))
      (NumberTheory.Quat.neg NumberTheory.Quat.one) :=
  (mul_self_eqv_neg_one_iff _).2 (hopf_unitImag hq)

/-! ## Onto -/

/-- `2(1 + x)`. -/
def tPlus (x : Real) : Real := Real.add (Real.add Real.one x) (Real.add Real.one x)
/-- `2(1 − x)`. -/
def tMinus (x : Real) : Real :=
  Real.add (Real.add Real.one (Real.neg x)) (Real.add Real.one (Real.neg x))

/-- `r (1 + x − z j + y k)` for `p = x i + y j + z k`. -/
def qPlus (r : Real) (p : Quat) : Quat :=
  ⟨Real.mul r (Real.add Real.one p.b), Real.zero, Real.neg (Real.mul r p.d), Real.mul r p.c⟩

/-- `r (−z + y i + (1 − x) j)` for `p = x i + y j + z k`. -/
def qMinus (r : Real) (p : Quat) : Quat :=
  ⟨Real.neg (Real.mul r p.d), Real.mul r p.c, Real.mul r (Real.add Real.one (Real.neg p.b)),
   Real.zero⟩

/-- Reduction modulo two relations `T = 1`, `N = 1`. -/
theorem mod_eqv {R U V T N : Real} (hT : Real.Eqv T Real.one) (hN : Real.Eqv N Real.one) :
    Real.Eqv (Real.add R (Real.add (Real.mul U (Real.add T (Real.neg Real.one)))
      (Real.mul V (Real.add N (Real.neg Real.one))))) R :=
  have z : ∀ {W S}, Real.Eqv S Real.one →
      Real.Eqv (Real.mul W (Real.add S (Real.neg Real.one))) Real.zero := fun hS =>
    Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
      (Real.eqv_trans (Real.add_congr hS (Real.eqv_refl _)) (Real.add_neg Real.one)))
      (Ring.CRing.mul_zero Real.cring _)
  Real.eqv_trans (Real.add_congr (Real.eqv_refl R)
    (Real.eqv_trans (Real.add_congr (z hT) (z hN)) (Real.add_zero _))) (Real.add_zero R)

/-- The point `p`'s variables: `r` and the imaginary components of `p`. -/
def envP (r : Real) (p : Quat) : Nat → Real := Ring.env Real.cring [r, p.b, p.c, p.d]

/-- `R + (U (T − 1) + V (N − 1))`, as an expression. -/
def modE (R U V T N : Ring.Expr) : Ring.Expr :=
  Ring.Expr.add R (Ring.Expr.add (Ring.Expr.mul U (Ring.Expr.add T (Ring.Expr.neg Ring.Expr.one)))
    (Ring.Expr.mul V (Ring.Expr.add N (Ring.Expr.neg Ring.Expr.one))))

theorem mod_eqvE (ρ : Nat → Real) (R U V T N : Ring.Expr)
    (hT : Real.Eqv (Ring.eval Real.cring ρ T) Real.one)
    (hN : Real.Eqv (Ring.eval Real.cring ρ N) Real.one) :
    Real.Eqv (Ring.eval Real.cring ρ (modE R U V T N)) (Ring.eval Real.cring ρ R) :=
  mod_eqv hT hN

open Ring in
/-- `N = b² + c² + d²` in the variables of `envP`. -/
def nE : Expr := v 1 * v 1 + v 2 * v 2 + v 3 * v 3
open Ring in
def qPlusE : Quad Expr := ⟨v 0 * (1 + v 1), 0, -(v 0 * v 3), v 0 * v 2⟩
open Ring in
def tPlusE : Expr := v 0 * v 0 * ((1 + v 1) + (1 + v 1))
open Ring in
def qMinusE : Quad Expr := ⟨-(v 0 * v 3), v 0 * v 2, v 0 * (1 + -v 1), 0⟩
open Ring in
def tMinusE : Expr := v 0 * v 0 * ((1 + -v 1) + (1 + -v 1))

theorem evalQ_qPlusE (r : Real) (p : Quat) :
    NumberTheory.Quat.evalQ (envP r p) qPlusE = qPlus r p := rfl
theorem evalQ_qMinusE (r : Real) (p : Quat) :
    NumberTheory.Quat.evalQ (envP r p) qMinusE = qMinus r p := rfl

open Ring in
theorem hopf_qPlus (p : Quat) (hp : UnitImag p) (r : Real)
    (hr : Real.Eqv (Real.mul (Real.mul r r) (tPlus p.b)) Real.one) :
    NormOne (qPlus r p) ∧ NumberTheory.Quat.Eqv (hopf (qPlus r p)) p := by
  have hT : Real.Eqv (Ring.eval Real.cring (envP r p) tPlusE) Real.one := hr
  have hN : Real.Eqv (Ring.eval Real.cring (envP r p) nE) Real.one := hp.2
  have hn := Ring.eqv_of_check Real.cring (envP r p) (nsqE qPlusE) (modE 1 1 (v 0 * v 0) tPlusE nE) rfl
  rw [eval_nsqE, evalQ_qPlusE] at hn
  have h := NumberTheory.Quat.eqv_of_check (envP r p) (hopfE qPlusE)
    ⟨0, modE (v 1) (v 1) (-(v 0 * v 0)) tPlusE nE, modE (v 2) (v 2) 0 tPlusE nE,
      modE (v 3) (v 3) 0 tPlusE nE⟩ rfl rfl rfl rfl
  rw [evalQ_hopfE, evalQ_qPlusE] at h
  exact ⟨Real.eqv_trans hn (mod_eqvE _ _ _ _ _ _ hT hN),
    Real.eqv_trans h.1 (Real.eqv_symm hp.1),
    Real.eqv_trans h.2.1 (mod_eqvE _ _ _ _ _ _ hT hN),
    Real.eqv_trans h.2.2.1 (mod_eqvE _ _ _ _ _ _ hT hN),
    Real.eqv_trans h.2.2.2 (mod_eqvE _ _ _ _ _ _ hT hN)⟩

open Ring in
theorem hopf_qMinus (p : Quat) (hp : UnitImag p) (r : Real)
    (hr : Real.Eqv (Real.mul (Real.mul r r) (tMinus p.b)) Real.one) :
    NormOne (qMinus r p) ∧ NumberTheory.Quat.Eqv (hopf (qMinus r p)) p := by
  have hT : Real.Eqv (Ring.eval Real.cring (envP r p) tMinusE) Real.one := hr
  have hN : Real.Eqv (Ring.eval Real.cring (envP r p) nE) Real.one := hp.2
  have hn := Ring.eqv_of_check Real.cring (envP r p) (nsqE qMinusE) (modE 1 1 (v 0 * v 0) tMinusE nE) rfl
  rw [eval_nsqE, evalQ_qMinusE] at hn
  have h := NumberTheory.Quat.eqv_of_check (envP r p) (hopfE qMinusE)
    ⟨0, modE (v 1) (v 1) (v 0 * v 0) tMinusE nE, modE (v 2) (v 2) 0 tMinusE nE,
      modE (v 3) (v 3) 0 tMinusE nE⟩ rfl rfl rfl rfl
  rw [evalQ_hopfE, evalQ_qMinusE] at h
  exact ⟨Real.eqv_trans hn (mod_eqvE _ _ _ _ _ _ hT hN),
    Real.eqv_trans h.1 (Real.eqv_symm hp.1),
    Real.eqv_trans h.2.1 (mod_eqvE _ _ _ _ _ _ hT hN),
    Real.eqv_trans h.2.2.1 (mod_eqvE _ _ _ _ _ _ hT hN),
    Real.eqv_trans h.2.2.2 (mod_eqvE _ _ _ _ _ _ hT hN)⟩

/-- `(s u)(s u) t = 1` when `s² = t` and `t u = 1`. -/
theorem sq_inv_aux {s u t : Real} (hs : Real.Eqv (Real.mul s s) t)
    (hu : Real.Eqv (Real.mul t u) Real.one) :
    Real.Eqv (Real.mul (Real.mul (Real.mul s u) (Real.mul s u)) t) Real.one :=
  Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, u, t])
      (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 1) * Ring.v 2)
      (Ring.v 0 * Ring.v 0 * Ring.v 1 * (Ring.v 2 * Ring.v 1)) rfl)
    (mul_eqv_one (Real.eqv_trans (Real.mul_congr hs (Real.eqv_refl u)) hu) hu)

/-- A positive real has a real `r` with `r² t = 1` (`r = 1/√t`). -/
theorem exists_inv_sqrt {t : Real} (ht : Real.Pos t) :
    ∃ r, Real.Eqv (Real.mul (Real.mul r r) t) Real.one :=
  let ⟨u, hu⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt t).1 ht))
  ⟨Real.mul (Real.sqrt t) u, sq_inv_aux (Real.sqrt_mul_self (Real.nonNeg_of_pos ht)) hu⟩

theorem lt_neg_one_one : Real.Lt (Real.neg Real.one) Real.one :=
  Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [])
    (1 + 1) (1 + -(-1)) rfl) (Real.pos_add Real.pos_one Real.pos_one)

/-- The Hopf map is onto the sphere of mediators. -/
theorem hopf_onto (p : Quat) (hp : UnitImag p) :
    ∃ q, NormOne q ∧ NumberTheory.Quat.Eqv (hopf q) p := by
  cases Real.lt_or_lt_of_lt lt_neg_one_one p.b with
  | inl h =>
    -- `p` is apart from `−i`
    have h1 : Real.Pos (Real.add Real.one p.b) :=
      Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [p.b])
        (Ring.v 0 + -(-1)) (1 + Ring.v 0) rfl) h
    obtain ⟨r, hr⟩ := exists_inv_sqrt (Real.pos_add h1 h1)
    exact ⟨qPlus r p, hopf_qPlus p hp r hr⟩
  | inr h =>
    -- `p` is apart from `i`
    obtain ⟨r, hr⟩ := exists_inv_sqrt (Real.pos_add h h)
    exact ⟨qMinus r p, hopf_qMinus p hp r hr⟩

/-! ## The fibres are circles -/

/-- `hopf (q c) = |c|² hopf q` for a complex `c`. -/
theorem hopf_mul_ofCpx (q : Quat) (z : Cpx) :
    NumberTheory.Quat.Eqv (hopf (NumberTheory.Quat.mul q (ofCpx z)))
      (smul (Real.add (Real.mul z.re z.re) (Real.mul z.im z.im)) (hopf q)) := by
  have h := NumberTheory.Quat.eqv_of_check (envQZ q z)
    (hopfE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (cpxE (Ring.v 4) (Ring.v 5))))
    (smulE (Ring.Expr.add (Ring.Expr.mul (Ring.v 4) (Ring.v 4)) (Ring.Expr.mul (Ring.v 5) (Ring.v 5)))
      (hopfE (NumberTheory.Quat.vq 0))) rfl rfl rfl rfl
  repeat (first | rw [evalQ_hopfE] at h | rw [evalQ_mulE] at h | rw [evalQ_conjE] at h |
    rw [evalQ_smulE] at h | rw [evalQ_iE] at h | rw [evalQ_cpxE] at h)
  rw [evalQ_envQZ] at h
  exact h

/-- The unit circle fixes `i`: `c i c̄ = |c|² i`. -/
theorem hopf_ofCpx (z : Cpx) :
    NumberTheory.Quat.Eqv (hopf (ofCpx z))
      (smul (Real.add (Real.mul z.re z.re) (Real.mul z.im z.im)) NumberTheory.Quat.i) :=
  NumberTheory.Quat.eqv_of_check (Ring.env Real.cring [z.re, z.im])
    (hopfE (cpxE (Ring.v 0) (Ring.v 1)))
    (smulE (Ring.Expr.add (Ring.Expr.mul (Ring.v 0) (Ring.v 0)) (Ring.Expr.mul (Ring.v 1) (Ring.v 1)))
      iE) rfl rfl rfl rfl

/-- `q (q̄ q') = |q|² q'`. -/
theorem mul_conj_mul (q q' : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q (NumberTheory.Quat.mul (conj q) q'))
      (smul (nsq q) q') :=
  NumberTheory.Quat.eqv_of_check (env2 q q')
    (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0)
      (NumberTheory.Quat.mulE (conjE (NumberTheory.Quat.vq 0)) (NumberTheory.Quat.vq 4)))
    (smulE (nsqE (NumberTheory.Quat.vq 0)) (NumberTheory.Quat.vq 4)) rfl rfl rfl rfl

/-- `q̄ (q c) = |q|² c`. -/
theorem conj_mul_mul (q c : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (conj q) (NumberTheory.Quat.mul q c))
      (smul (nsq q) c) :=
  NumberTheory.Quat.eqv_of_check (env2 q c)
    (NumberTheory.Quat.mulE (conjE (NumberTheory.Quat.vq 0))
      (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 4)))
    (smulE (nsqE (NumberTheory.Quat.vq 0)) (NumberTheory.Quat.vq 4)) rfl rfl rfl rfl

/-- `hopf (q̄ q') = q̄ (hopf q') q`. -/
theorem hopf_conj_mul (q q' : Quat) :
    NumberTheory.Quat.Eqv (hopf (NumberTheory.Quat.mul (conj q) q'))
      (NumberTheory.Quat.mul (NumberTheory.Quat.mul (conj q) (hopf q')) q) := by
  have h := NumberTheory.Quat.eqv_of_check (env2 q q')
    (hopfE (NumberTheory.Quat.mulE (conjE (NumberTheory.Quat.vq 0)) (NumberTheory.Quat.vq 4)))
    (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (conjE (NumberTheory.Quat.vq 0))
      (hopfE (NumberTheory.Quat.vq 4))) (NumberTheory.Quat.vq 0)) rfl rfl rfl rfl
  repeat (first | rw [evalQ_hopfE] at h | rw [evalQ_mulE] at h | rw [evalQ_conjE] at h |
    rw [evalQ_smulE] at h | rw [evalQ_iE] at h | rw [evalQ_cpxE] at h)
  rw [evalQ_env2_0, evalQ_env2_4] at h
  exact h

/-- `q̄ (hopf q) q = |q|⁴ i`. -/
theorem conj_hopf_mul (q : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (NumberTheory.Quat.mul (conj q) (hopf q)) q)
      (smul (Real.mul (nsq q) (nsq q)) NumberTheory.Quat.i) := by
  have h := NumberTheory.Quat.eqv_of_check (env1 q)
    (NumberTheory.Quat.mulE (NumberTheory.Quat.mulE (conjE (NumberTheory.Quat.vq 0))
      (hopfE (NumberTheory.Quat.vq 0))) (NumberTheory.Quat.vq 0))
    (smulE (Ring.Expr.mul (nsqE (NumberTheory.Quat.vq 0)) (nsqE (NumberTheory.Quat.vq 0))) iE)
    rfl rfl rfl rfl
  repeat (first | rw [evalQ_hopfE] at h | rw [evalQ_mulE] at h | rw [evalQ_conjE] at h |
    rw [evalQ_smulE] at h | rw [evalQ_iE] at h | rw [evalQ_cpxE] at h)
  rw [eval_mulE, eval_nsqE, evalQ_env1] at h
  exact h

/-- The four-square identity for `q̄ q'`. -/
theorem nsq_conj_mul (q q' : Quat) :
    Real.Eqv (nsq (NumberTheory.Quat.mul (conj q) q')) (Real.mul (nsq q) (nsq q')) :=
  Ring.eqv_of_check Real.cring (env2 q q')
    (nsqE (NumberTheory.Quat.mulE (conjE (NumberTheory.Quat.vq 0)) (NumberTheory.Quat.vq 4)))
    (Ring.Expr.mul (nsqE (NumberTheory.Quat.vq 0)) (nsqE (NumberTheory.Quat.vq 4))) rfl

/-- The four-square identity. -/
theorem nsq_mul (q q' : Quat) :
    Real.Eqv (nsq (NumberTheory.Quat.mul q q')) (Real.mul (nsq q) (nsq q')) :=
  Ring.eqv_of_check Real.cring (env2 q q')
    (nsqE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 4)))
    (Ring.Expr.mul (nsqE (NumberTheory.Quat.vq 0)) (nsqE (NumberTheory.Quat.vq 4))) rfl

/-- `2(c² + d²) = |c|² − (hopf c)_i`. -/
theorem two_sq_eqv (c : Quat) :
    Real.Eqv (Real.add (Real.add (Real.mul c.c c.c) (Real.mul c.d c.d))
        (Real.add (Real.mul c.c c.c) (Real.mul c.d c.d)))
      (Real.add (nsq c) (Real.neg (hopf c).b)) :=
  Ring.eqv_of_check Real.cring (env1 c)
    (Ring.Expr.add (Ring.Expr.add (Ring.Expr.mul (Ring.v 2) (Ring.v 2)) (Ring.Expr.mul (Ring.v 3) (Ring.v 3)))
      (Ring.Expr.add (Ring.Expr.mul (Ring.v 2) (Ring.v 2)) (Ring.Expr.mul (Ring.v 3) (Ring.v 3))))
    (Ring.Expr.add (nsqE (NumberTheory.Quat.vq 0)) (Ring.Expr.neg (hopfE (NumberTheory.Quat.vq 0)).b)) rfl

/-- A unit quaternion `c` with `hopf c = i` is complex: `c = a + b i`. -/
theorem complex_of_hopf_eqv_i {c : Quat} (hc : NormOne c)
    (h : NumberTheory.Quat.Eqv (hopf c) NumberTheory.Quat.i) :
    Real.Eqv c.c Real.zero ∧ Real.Eqv c.d Real.zero := by
  have h2 : Real.Eqv (Real.add (Real.add (Real.mul c.c c.c) (Real.mul c.d c.d))
      (Real.add (Real.mul c.c c.c) (Real.mul c.d c.d))) Real.zero :=
    Real.eqv_trans (two_sq_eqv c)
      (Real.eqv_trans (Real.add_congr hc (Real.neg_congr h.2.1)) (Real.add_neg Real.one))
  have h1 := eqv_zero_of_add_self h2
  exact ⟨eqv_zero_of_sq_add_sq h1,
    eqv_zero_of_sq_add_sq (Real.eqv_trans (Real.add_comm _ _) h1)⟩

/-- Over the unit circle the fibre map `c ↦ q c` is injective. -/
theorem circle_injective {q : Quat} (hq : NormOne q) {z w : Cpx}
    (h : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q (ofCpx z))
      (NumberTheory.Quat.mul q (ofCpx w))) : Cpx.Eqv z w :=
  have e := NumberTheory.Quat.eqv_trans
    (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.eqv_trans (conj_mul_mul q (ofCpx z))
      (smul_eqv_of_eqv_one hq _)))
    (NumberTheory.Quat.eqv_trans
      (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl (conj q)) h)
      (NumberTheory.Quat.eqv_trans (conj_mul_mul q (ofCpx w)) (smul_eqv_of_eqv_one hq _)))
  ⟨e.1, e.2.1⟩

/-- Multiplying by a point of the unit circle stays on the 3-sphere. -/
theorem normOne_mul_ofCpx {q : Quat} (hq : NormOne q) {z : Cpx} (hz : OnCircle z) :
    NormOne (NumberTheory.Quat.mul q (ofCpx z)) :=
  Real.eqv_trans (nsq_mul q (ofCpx z)) (mul_eqv_one hq
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
      (nsqE (cpxE (Ring.v 0) (Ring.v 1)))
      (Ring.Expr.add (Ring.Expr.mul (Ring.v 0) (Ring.v 0)) (Ring.Expr.mul (Ring.v 1) (Ring.v 1))) rfl)
      hz))

/-- **The fibres of the Hopf map are circles**: two points of the 3-sphere have the same image
exactly when one is the other times a point of the unit circle. -/
theorem hopf_fiber {q q' : Quat} (hq : NormOne q) (hq' : NormOne q') :
    NumberTheory.Quat.Eqv (hopf q) (hopf q') ↔
      ∃ z : Cpx, OnCircle z ∧ NumberTheory.Quat.Eqv q' (NumberTheory.Quat.mul q (ofCpx z)) := by
  constructor
  · intro h
    let c := NumberTheory.Quat.mul (conj q) q'
    have hc : NormOne c :=
      Real.eqv_trans (nsq_conj_mul q q') (mul_eqv_one hq hq')
    have hci : NumberTheory.Quat.Eqv (hopf c) NumberTheory.Quat.i :=
      NumberTheory.Quat.eqv_trans (hopf_conj_mul q q')
        (NumberTheory.Quat.eqv_trans
          (NumberTheory.Quat.mul_congr (NumberTheory.Quat.mul_congr
            (NumberTheory.Quat.eqv_refl (conj q)) (NumberTheory.Quat.eqv_symm h))
            (NumberTheory.Quat.eqv_refl q))
          (NumberTheory.Quat.eqv_trans (conj_hopf_mul q)
            (smul_eqv_of_eqv_one (mul_eqv_one hq hq) _)))
    have ⟨h3, h4⟩ := complex_of_hopf_eqv_i hc hci
    refine ⟨⟨c.a, c.b⟩, ?_, ?_⟩
    · -- `a² + b² = |c|² = 1`
      have z3 : Real.Eqv (Real.mul c.c c.c) Real.zero :=
        Real.eqv_trans (Real.mul_congr h3 h3) (Ring.CRing.mul_zero Real.cring _)
      have z4 : Real.Eqv (Real.mul c.d c.d) Real.zero :=
        Real.eqv_trans (Real.mul_congr h4 h4) (Ring.CRing.mul_zero Real.cring _)
      exact Real.eqv_trans (Real.eqv_symm (Real.eqv_trans
        (Real.add_congr (Real.add_congr (Real.eqv_refl _) z3) z4)
        (Real.eqv_trans (Real.add_zero _) (Real.add_zero _)))) hc
    · -- `q' = q (q̄ q') = q c`
      have hcz : NumberTheory.Quat.Eqv c (ofCpx ⟨c.a, c.b⟩) :=
        ⟨Real.eqv_refl _, Real.eqv_refl _, h3, h4⟩
      exact NumberTheory.Quat.eqv_trans
        (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.eqv_trans (mul_conj_mul q q')
          (smul_eqv_of_eqv_one hq _)))
        (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl q) hcz)
  · intro ⟨z, hz, he⟩
    exact NumberTheory.Quat.eqv_symm (NumberTheory.Quat.eqv_trans (hopf_congr he)
      (NumberTheory.Quat.eqv_trans (hopf_mul_ofCpx q z) (smul_eqv_of_eqv_one hz _)))

/-! ## Over each chart the 3-sphere is the chart times the circle -/

/-- **Over the points with `x > −1`** (where `2(1 + x)` has the inverse `r²`): every point of the 3-sphere is the chosen point
`qPlus r p` over its image `p`, times one point of the circle. -/
theorem chart_plus {q : Quat} (hq : NormOne q) (r : Real)
    (hr : Real.Eqv (Real.mul (Real.mul r r) (tPlus (hopf q).b)) Real.one) :
    ∃ z : Cpx, OnCircle z ∧
      NumberTheory.Quat.Eqv q (NumberTheory.Quat.mul (qPlus r (hopf q)) (ofCpx z)) ∧
      ∀ w, NumberTheory.Quat.Eqv q (NumberTheory.Quat.mul (qPlus r (hopf q)) (ofCpx w)) → Cpx.Eqv z w :=
  have s := hopf_qPlus _ (hopf_unitImag hq) r hr
  let ⟨z, hz, e⟩ := (hopf_fiber s.1 hq).1 s.2
  ⟨z, hz, e, fun _ hw => circle_injective s.1
    (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm e) hw)⟩

/-- **Over the points with `x < 1`**, likewise. Every point of the sphere lies in one of the two charts (`hopf_onto`'s
splitting). -/
theorem chart_minus {q : Quat} (hq : NormOne q) (r : Real)
    (hr : Real.Eqv (Real.mul (Real.mul r r) (tMinus (hopf q).b)) Real.one) :
    ∃ z : Cpx, OnCircle z ∧
      NumberTheory.Quat.Eqv q (NumberTheory.Quat.mul (qMinus r (hopf q)) (ofCpx z)) ∧
      ∀ w, NumberTheory.Quat.Eqv q (NumberTheory.Quat.mul (qMinus r (hopf q)) (ofCpx w)) → Cpx.Eqv z w :=
  have s := hopf_qMinus _ (hopf_unitImag hq) r hr
  let ⟨z, hz, e⟩ := (hopf_fiber s.1 hq).1 s.2
  ⟨z, hz, e, fun _ hw => circle_injective s.1
    (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm e) hw)⟩

end Quat

end Geometry
