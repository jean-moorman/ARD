import Geometry.«64_FourSquaresReachEveryNumber»

/-!
# 65 — Division needs the halfway points

(Title approved by the author 2026-12-23. Lagrange's four-square theorem through the Hurwitz
integers, the second of the two routes chosen by the author 2026-12-22.) No axioms.

* **The Hurwitz integers** (`Hur.H`): `a ω + b i + c j + d k` with `ω = (1 + i + j + k)/2` and
  `a, b, c, d` module 20's integers, compared componentwise (`Hur.HEqv`). The operations are
  evaluations of fixed expressions, so the laws (`Hur.mul_assoc`, `Hur.mul_add`, …) are componentwise
  checks by the normalizer, although the product is not commutative. The structure constants are
  Hamilton's: in the doubled standard coordinates `Hur.D0 … Hur.D3` the product is the quaternion
  product (`Hur.two_D0_mul` … `Hur.two_D3_mul`), and these coordinates determine the element
  (`Hur.D_inj`).
* **The norm** (`Hur.nrm`, a natural) is multiplicative (`Hur.nrm_mul`), four times it is the sum of
  the squares of the doubled coordinates (`Hur.four_nrm`), and only `0` has norm `0`
  (`Hur.nrm_zero_eqv`).
* **Euclidean division on the right** (`Hur.div_right`): round `z w̄` to the integral quaternions. The
  remainder has norm at most `N(w)`, with equality only when every coordinate sits exactly halfway
  (`Hur.all_eq`); there the half-integral units make the division exact (`Hur.round_hur`). The
  integral quaternions alone fail there: `1 + i + j + k` by `2` has no integral quotient with a smaller
  remainder (`Hur.lipschitz_not_euclidean`).
* **A common right divisor with Bézout's coefficients** (`Hur.gcd_right`), by the Euclidean algorithm.
* **Every prime is a sum of four squares** (`Hur.rep4_prime_hur`): with `x² + y² + 1 = m p` (module 64),
  a common right divisor of `p` and `1 + x i + y j` that is a combination of them has norm `p`; its
  doubled coordinates make `4p` a sum of four squares, and halving twice (module 64) gives `p`. Hence
  **every natural** (`Hur.four_squares_hur`), by Euler's identity as in 64.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Squares

namespace Hur

/-! ## The Hurwitz integers, in the basis `ω = (1 + i + j + k)/2, i, j, k` -/

/-- Hurwitz integers `a ω + b i + c j + d k`, over module 20's integers. -/
abbrev H : Type := Quad Weight

/-- Componentwise equality. -/
def HEqv (x y : H) : Prop := Isometric x.a y.a ∧ Isometric x.b y.b ∧ Isometric x.c y.c ∧ Isometric x.d y.d

theorem hEqv_def (x y : H) :
    HEqv x y = (Isometric x.a y.a ∧ Isometric x.b y.b ∧ Isometric x.c y.c ∧ Isometric x.d y.d) := rfl

theorem heqv_refl (x : H) : HEqv x x := ⟨isometric_refl _, isometric_refl _, isometric_refl _, isometric_refl _⟩
theorem heqv_symm {x y : H} (h : HEqv x y) : HEqv y x :=
  ⟨isometric_symm h.1, isometric_symm h.2.1, isometric_symm h.2.2.1, isometric_symm h.2.2.2⟩
theorem heqv_trans {x y z : H} (h₁ : HEqv x y) (h₂ : HEqv y z) : HEqv x z :=
  ⟨isometric_trans h₁.1 h₂.1, isometric_trans h₁.2.1 h₂.2.1, isometric_trans h₁.2.2.1 h₂.2.2.1,
   isometric_trans h₁.2.2.2 h₂.2.2.2⟩

/-- Evaluate four expressions. -/
def evalQ (ρ : Nat → Weight) (E : Quad Ring.Expr) : H :=
  ⟨Ring.eval zcring ρ E.a, Ring.eval zcring ρ E.b, Ring.eval zcring ρ E.c, Ring.eval zcring ρ E.d⟩

/-- Componentwise identities by the normalizer. -/
theorem eqv4_of_check (ρ : Nat → Weight) (E F : Quad Ring.Expr) (ha : Ring.check E.a F.a = true)
    (hb : Ring.check E.b F.b = true) (hc : Ring.check E.c F.c = true) (hd : Ring.check E.d F.d = true) :
    HEqv (evalQ ρ E) (evalQ ρ F) :=
  ⟨Ring.eqv_of_check zcring ρ _ _ ha, Ring.eqv_of_check zcring ρ _ _ hb,
   Ring.eqv_of_check zcring ρ _ _ hc, Ring.eqv_of_check zcring ρ _ _ hd⟩

/-- The product, as computed from `ω² = ω − 1`, `ωi = …` (integer structure constants). -/
def MULQ : Quad Ring.Expr := ⟨-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7))), (Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7), (Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7), (Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)⟩
def ADDQ : Quad Ring.Expr := ⟨(Ring.v 0) + (Ring.v 4), (Ring.v 1) + (Ring.v 5), (Ring.v 2) + (Ring.v 6), (Ring.v 3) + (Ring.v 7)⟩
def NEGQ : Quad Ring.Expr := ⟨-(Ring.v 0), -(Ring.v 1), -(Ring.v 2), -(Ring.v 3)⟩
def CONJQ : Quad Ring.Expr := ⟨(Ring.v 0), -((Ring.v 0) + (Ring.v 1)), -((Ring.v 0) + (Ring.v 2)), -((Ring.v 0) + (Ring.v 3))⟩
def OFZQ : Quad Ring.Expr := ⟨2 * (Ring.v 0), -(Ring.v 0), -(Ring.v 0), -(Ring.v 0)⟩
def LIPQ : Quad Ring.Expr := ⟨2 * (Ring.v 0), (Ring.v 1) + -(Ring.v 0), (Ring.v 2) + -(Ring.v 0), (Ring.v 3) + -(Ring.v 0)⟩
def SMULQ : Quad Ring.Expr := ⟨Ring.v 0 * Ring.v 1, Ring.v 0 * Ring.v 2, Ring.v 0 * Ring.v 3, Ring.v 0 * Ring.v 4⟩
def NORME : Ring.Expr := (Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)
def D1E : Ring.Expr := (Ring.v 0) + 2 * (Ring.v 1)
def D2E : Ring.Expr := (Ring.v 0) + 2 * (Ring.v 2)
def D3E : Ring.Expr := (Ring.v 0) + 2 * (Ring.v 3)

def mul (x y : H) : H := evalQ (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) MULQ
def add (x y : H) : H := evalQ (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ADDQ
def neg (x : H) : H := evalQ (Ring.env zcring [x.a, x.b, x.c, x.d]) NEGQ
/-- The conjugate: `ω̄ = ω − i − j − k`. -/
def conj (x : H) : H := evalQ (Ring.env zcring [x.a, x.b, x.c, x.d]) CONJQ
/-- An integer: `1 = 2ω − i − j − k`. -/
def ofZ (c : Weight) : H := evalQ (Ring.env zcring [c]) OFZQ
/-- The Lipschitz quaternion `q₀ + q₁ i + q₂ j + q₃ k`. -/
def lip (q0 q1 q2 q3 : Weight) : H := evalQ (Ring.env zcring [q0, q1, q2, q3]) LIPQ
/-- Multiplying each coordinate by an integer. -/
def smulH (c : Weight) (x : H) : H := evalQ (Ring.env zcring [c, x.a, x.b, x.c, x.d]) SMULQ
/-- The norm `a² + ab + ac + ad + b² + c² + d²`. -/
def normZ (x : H) : Weight := Ring.eval zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) NORME
/-- The doubled standard coordinates `2x₀, 2x₁, 2x₂, 2x₃` (`D0 = a`, `Dₖ = a + 2·…`). -/
def D0 (x : H) : Weight := x.a
def D1 (x : H) : Weight := Ring.eval zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) D1E
def D2 (x : H) : Weight := Ring.eval zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) D2E
def D3 (x : H) : Weight := Ring.eval zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) D3E

def zero : H := ⟨zofNat 0, zofNat 0, zofNat 0, zofNat 0⟩

theorem mul_def (x y : H) : mul x y = evalQ (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) MULQ := rfl

/-! ## Congruences -/

theorem eval_congr {ρ ρ' : Nat → Weight} (h : ∀ i, Isometric (ρ i) (ρ' i)) :
    ∀ e : Ring.Expr, Isometric (Ring.eval zcring ρ e) (Ring.eval zcring ρ' e)
  | .var i => h i
  | .zero => isometric_refl _
  | .one => isometric_refl _
  | .add a b => zadd_congr (eval_congr h a) (eval_congr h b)
  | .mul a b => zmul_congr (eval_congr h a) (eval_congr h b)
  | .neg a => zneg_congr (eval_congr h a)

theorem env8_congr {x x' y y' : H} (hx : HEqv x x') (hy : HEqv y y') : ∀ i,
    Isometric (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d] i)
      (Ring.env zcring [x'.a, x'.b, x'.c, x'.d, y'.a, y'.b, y'.c, y'.d] i)
  | 0 => hx.1 | 1 => hx.2.1 | 2 => hx.2.2.1 | 3 => hx.2.2.2
  | 4 => hy.1 | 5 => hy.2.1 | 6 => hy.2.2.1 | 7 => hy.2.2.2
  | _ + 8 => isometric_refl _

theorem env4_congr {x x' : H} (hx : HEqv x x') : ∀ i,
    Isometric (Ring.env zcring [x.a, x.b, x.c, x.d] i) (Ring.env zcring [x'.a, x'.b, x'.c, x'.d] i)
  | 0 => hx.1 | 1 => hx.2.1 | 2 => hx.2.2.1 | 3 => hx.2.2.2
  | _ + 4 => isometric_refl _

theorem evalQ_congr {ρ ρ' : Nat → Weight} (h : ∀ i, Isometric (ρ i) (ρ' i)) (E : Quad Ring.Expr) :
    HEqv (evalQ ρ E) (evalQ ρ' E) :=
  ⟨eval_congr h _, eval_congr h _, eval_congr h _, eval_congr h _⟩

theorem mul_congr {x x' y y' : H} (hx : HEqv x x') (hy : HEqv y y') : HEqv (mul x y) (mul x' y') :=
  evalQ_congr (env8_congr hx hy) MULQ
theorem add_congr {x x' y y' : H} (hx : HEqv x x') (hy : HEqv y y') : HEqv (add x y) (add x' y') :=
  evalQ_congr (env8_congr hx hy) ADDQ
theorem neg_congr {x x' : H} (hx : HEqv x x') : HEqv (neg x) (neg x') := evalQ_congr (env4_congr hx) NEGQ
theorem conj_congr {x x' : H} (hx : HEqv x x') : HEqv (conj x) (conj x') := evalQ_congr (env4_congr hx) CONJQ
theorem normZ_congr {x x' : H} (hx : HEqv x x') : Isometric (normZ x) (normZ x') := eval_congr (env4_congr hx) NORME
theorem env1_congr {c c' : Weight} (h : Isometric c c') : ∀ i,
    Isometric (Ring.env zcring [c] i) (Ring.env zcring [c'] i)
  | 0 => h
  | _ + 1 => isometric_refl _

theorem ofZ_congr {c c' : Weight} (h : Isometric c c') : HEqv (ofZ c) (ofZ c') := evalQ_congr (env1_congr h) OFZQ
theorem D1_congr {x x' : H} (hx : HEqv x x') : Isometric (D1 x) (D1 x') := eval_congr (env4_congr hx) D1E
theorem D2_congr {x x' : H} (hx : HEqv x x') : Isometric (D2 x) (D2 x') := eval_congr (env4_congr hx) D2E
theorem D3_congr {x x' : H} (hx : HEqv x x') : Isometric (D3 x) (D3 x') := eval_congr (env4_congr hx) D3E

/-! ## Identities -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem normZ_mul (x y : H) :
    Isometric (normZ (mul x y)) (zmul (normZ x) (normZ y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7))) (((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)) * ((Ring.v 4) * (Ring.v 4) + (Ring.v 4) * (Ring.v 5) + (Ring.v 4) * (Ring.v 6) + (Ring.v 4) * (Ring.v 7) + (Ring.v 5) * (Ring.v 5) + (Ring.v 6) * (Ring.v 6) + (Ring.v 7) * (Ring.v 7))) rfl

theorem normZ_conj (x : H) :
    Isometric (normZ (conj x)) (normZ x) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) (((Ring.v 0)) * ((Ring.v 0)) + ((Ring.v 0)) * (-((Ring.v 0) + (Ring.v 1))) + ((Ring.v 0)) * (-((Ring.v 0) + (Ring.v 2))) + ((Ring.v 0)) * (-((Ring.v 0) + (Ring.v 3))) + (-((Ring.v 0) + (Ring.v 1))) * (-((Ring.v 0) + (Ring.v 1))) + (-((Ring.v 0) + (Ring.v 2))) * (-((Ring.v 0) + (Ring.v 2))) + (-((Ring.v 0) + (Ring.v 3))) * (-((Ring.v 0) + (Ring.v 3)))) ((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)) rfl

theorem four_normZ (x : H) :
    Isometric (zmul (zofNat 4) (normZ x)) (zadd (zadd (zadd (zmul (D0 x) (D0 x)) (zmul (D1 x) (D1 x))) (zmul (D2 x) (D2 x))) (zmul (D3 x) (D3 x))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) ((4) * ((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3))) ((((((Ring.v 0)) * ((Ring.v 0))) + (((Ring.v 0) + 2 * (Ring.v 1)) * ((Ring.v 0) + 2 * (Ring.v 1)))) + (((Ring.v 0) + 2 * (Ring.v 2)) * ((Ring.v 0) + 2 * (Ring.v 2)))) + (((Ring.v 0) + 2 * (Ring.v 3)) * ((Ring.v 0) + 2 * (Ring.v 3)))) rfl

theorem conj_mul_self (x : H) :
    HEqv (mul (conj x) x) (ofZ (normZ x)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d]) (⟨-(((Ring.v 0)) * (Ring.v 0)) + -(((Ring.v 0)) * (Ring.v 1)) + -(((Ring.v 0)) * (Ring.v 2)) + -(((Ring.v 0)) * (Ring.v 3)) + -((-((Ring.v 0) + (Ring.v 1))) * (Ring.v 0)) + -(2 * ((-((Ring.v 0) + (Ring.v 1))) * (Ring.v 1))) + -((-((Ring.v 0) + (Ring.v 2))) * (Ring.v 0)) + -(2 * ((-((Ring.v 0) + (Ring.v 2))) * (Ring.v 2))) + -((-((Ring.v 0) + (Ring.v 3))) * (Ring.v 0)) + -(2 * ((-((Ring.v 0) + (Ring.v 3))) * (Ring.v 3))), ((Ring.v 0)) * (Ring.v 0) + ((Ring.v 0)) * (Ring.v 1) + ((Ring.v 0)) * (Ring.v 3) + (-((Ring.v 0) + (Ring.v 1))) * (Ring.v 0) + (-((Ring.v 0) + (Ring.v 1))) * (Ring.v 1) + (-((Ring.v 0) + (Ring.v 2))) * (Ring.v 0) + (-((Ring.v 0) + (Ring.v 2))) * (Ring.v 2) + (-((Ring.v 0) + (Ring.v 2))) * (Ring.v 3) + -((-((Ring.v 0) + (Ring.v 3))) * (Ring.v 2)) + (-((Ring.v 0) + (Ring.v 3))) * (Ring.v 3), ((Ring.v 0)) * (Ring.v 0) + ((Ring.v 0)) * (Ring.v 1) + ((Ring.v 0)) * (Ring.v 2) + (-((Ring.v 0) + (Ring.v 1))) * (Ring.v 1) + -((-((Ring.v 0) + (Ring.v 1))) * (Ring.v 3)) + (-((Ring.v 0) + (Ring.v 2))) * (Ring.v 0) + (-((Ring.v 0) + (Ring.v 2))) * (Ring.v 2) + (-((Ring.v 0) + (Ring.v 3))) * (Ring.v 0) + (-((Ring.v 0) + (Ring.v 3))) * (Ring.v 1) + (-((Ring.v 0) + (Ring.v 3))) * (Ring.v 3), ((Ring.v 0)) * (Ring.v 0) + ((Ring.v 0)) * (Ring.v 2) + ((Ring.v 0)) * (Ring.v 3) + (-((Ring.v 0) + (Ring.v 1))) * (Ring.v 0) + (-((Ring.v 0) + (Ring.v 1))) * (Ring.v 1) + (-((Ring.v 0) + (Ring.v 1))) * (Ring.v 2) + -((-((Ring.v 0) + (Ring.v 2))) * (Ring.v 1)) + (-((Ring.v 0) + (Ring.v 2))) * (Ring.v 2) + (-((Ring.v 0) + (Ring.v 3))) * (Ring.v 0) + (-((Ring.v 0) + (Ring.v 3))) * (Ring.v 3)⟩ : Quad Ring.Expr) (⟨2 * ((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)), -((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)), -((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)), -((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem mul_conj_self (x : H) :
    HEqv (mul x (conj x)) (ofZ (normZ x)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d]) (⟨-((Ring.v 0) * ((Ring.v 0))) + -((Ring.v 0) * (-((Ring.v 0) + (Ring.v 1)))) + -((Ring.v 0) * (-((Ring.v 0) + (Ring.v 2)))) + -((Ring.v 0) * (-((Ring.v 0) + (Ring.v 3)))) + -((Ring.v 1) * ((Ring.v 0))) + -(2 * ((Ring.v 1) * (-((Ring.v 0) + (Ring.v 1))))) + -((Ring.v 2) * ((Ring.v 0))) + -(2 * ((Ring.v 2) * (-((Ring.v 0) + (Ring.v 2))))) + -((Ring.v 3) * ((Ring.v 0))) + -(2 * ((Ring.v 3) * (-((Ring.v 0) + (Ring.v 3))))), (Ring.v 0) * ((Ring.v 0)) + (Ring.v 0) * (-((Ring.v 0) + (Ring.v 1))) + (Ring.v 0) * (-((Ring.v 0) + (Ring.v 3))) + (Ring.v 1) * ((Ring.v 0)) + (Ring.v 1) * (-((Ring.v 0) + (Ring.v 1))) + (Ring.v 2) * ((Ring.v 0)) + (Ring.v 2) * (-((Ring.v 0) + (Ring.v 2))) + (Ring.v 2) * (-((Ring.v 0) + (Ring.v 3))) + -((Ring.v 3) * (-((Ring.v 0) + (Ring.v 2)))) + (Ring.v 3) * (-((Ring.v 0) + (Ring.v 3))), (Ring.v 0) * ((Ring.v 0)) + (Ring.v 0) * (-((Ring.v 0) + (Ring.v 1))) + (Ring.v 0) * (-((Ring.v 0) + (Ring.v 2))) + (Ring.v 1) * (-((Ring.v 0) + (Ring.v 1))) + -((Ring.v 1) * (-((Ring.v 0) + (Ring.v 3)))) + (Ring.v 2) * ((Ring.v 0)) + (Ring.v 2) * (-((Ring.v 0) + (Ring.v 2))) + (Ring.v 3) * ((Ring.v 0)) + (Ring.v 3) * (-((Ring.v 0) + (Ring.v 1))) + (Ring.v 3) * (-((Ring.v 0) + (Ring.v 3))), (Ring.v 0) * ((Ring.v 0)) + (Ring.v 0) * (-((Ring.v 0) + (Ring.v 2))) + (Ring.v 0) * (-((Ring.v 0) + (Ring.v 3))) + (Ring.v 1) * ((Ring.v 0)) + (Ring.v 1) * (-((Ring.v 0) + (Ring.v 1))) + (Ring.v 1) * (-((Ring.v 0) + (Ring.v 2))) + -((Ring.v 2) * (-((Ring.v 0) + (Ring.v 1)))) + (Ring.v 2) * (-((Ring.v 0) + (Ring.v 2))) + (Ring.v 3) * ((Ring.v 0)) + (Ring.v 3) * (-((Ring.v 0) + (Ring.v 3)))⟩ : Quad Ring.Expr) (⟨2 * ((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)), -((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)), -((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)), -((Ring.v 0) * (Ring.v 0) + (Ring.v 0) * (Ring.v 1) + (Ring.v 0) * (Ring.v 2) + (Ring.v 0) * (Ring.v 3) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem one_mul (x : H) :
    HEqv (mul (ofZ (zofNat 1)) x) x :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d]) (⟨-((2 * (1)) * (Ring.v 0)) + -((2 * (1)) * (Ring.v 1)) + -((2 * (1)) * (Ring.v 2)) + -((2 * (1)) * (Ring.v 3)) + -((-(1)) * (Ring.v 0)) + -(2 * ((-(1)) * (Ring.v 1))) + -((-(1)) * (Ring.v 0)) + -(2 * ((-(1)) * (Ring.v 2))) + -((-(1)) * (Ring.v 0)) + -(2 * ((-(1)) * (Ring.v 3))), (2 * (1)) * (Ring.v 0) + (2 * (1)) * (Ring.v 1) + (2 * (1)) * (Ring.v 3) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 1) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 2) + (-(1)) * (Ring.v 3) + -((-(1)) * (Ring.v 2)) + (-(1)) * (Ring.v 3), (2 * (1)) * (Ring.v 0) + (2 * (1)) * (Ring.v 1) + (2 * (1)) * (Ring.v 2) + (-(1)) * (Ring.v 1) + -((-(1)) * (Ring.v 3)) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 2) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 1) + (-(1)) * (Ring.v 3), (2 * (1)) * (Ring.v 0) + (2 * (1)) * (Ring.v 2) + (2 * (1)) * (Ring.v 3) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 1) + (-(1)) * (Ring.v 2) + -((-(1)) * (Ring.v 1)) + (-(1)) * (Ring.v 2) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 3)⟩ : Quad Ring.Expr) (⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem mul_one (x : H) :
    HEqv (mul x (ofZ (zofNat 1))) x :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d]) (⟨-((Ring.v 0) * (2 * (1))) + -((Ring.v 0) * (-(1))) + -((Ring.v 0) * (-(1))) + -((Ring.v 0) * (-(1))) + -((Ring.v 1) * (2 * (1))) + -(2 * ((Ring.v 1) * (-(1)))) + -((Ring.v 2) * (2 * (1))) + -(2 * ((Ring.v 2) * (-(1)))) + -((Ring.v 3) * (2 * (1))) + -(2 * ((Ring.v 3) * (-(1)))), (Ring.v 0) * (2 * (1)) + (Ring.v 0) * (-(1)) + (Ring.v 0) * (-(1)) + (Ring.v 1) * (2 * (1)) + (Ring.v 1) * (-(1)) + (Ring.v 2) * (2 * (1)) + (Ring.v 2) * (-(1)) + (Ring.v 2) * (-(1)) + -((Ring.v 3) * (-(1))) + (Ring.v 3) * (-(1)), (Ring.v 0) * (2 * (1)) + (Ring.v 0) * (-(1)) + (Ring.v 0) * (-(1)) + (Ring.v 1) * (-(1)) + -((Ring.v 1) * (-(1))) + (Ring.v 2) * (2 * (1)) + (Ring.v 2) * (-(1)) + (Ring.v 3) * (2 * (1)) + (Ring.v 3) * (-(1)) + (Ring.v 3) * (-(1)), (Ring.v 0) * (2 * (1)) + (Ring.v 0) * (-(1)) + (Ring.v 0) * (-(1)) + (Ring.v 1) * (2 * (1)) + (Ring.v 1) * (-(1)) + (Ring.v 1) * (-(1)) + -((Ring.v 2) * (-(1))) + (Ring.v 2) * (-(1)) + (Ring.v 3) * (2 * (1)) + (Ring.v 3) * (-(1))⟩ : Quad Ring.Expr) (⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ : Quad Ring.Expr) rfl rfl rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem mul_assoc (x y z : H) :
    HEqv (mul (mul x y) z) (mul x (mul y z)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d]) (⟨-((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 8)) + -((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 9)) + -((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 10)) + -((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 11)) + -(((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8)) + -(2 * (((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 9))) + -(((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8)) + -(2 * (((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 10))) + -(((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8)) + -(2 * (((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 11))), (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 8) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 9) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 11) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 9) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 10) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 11) + -(((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 10)) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 11), (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 8) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 9) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 10) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 9) + -(((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 11)) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 10) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 9) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 11), (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 8) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 10) + (-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) * (Ring.v 11) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 9) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 10) + -(((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 9)) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 10) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 8) + ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) * (Ring.v 11)⟩ : Quad Ring.Expr) (⟨-((Ring.v 0) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11))))) + -((Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11))) + -((Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11))) + -((Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11))) + -((Ring.v 1) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11))))) + -(2 * ((Ring.v 1) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)))) + -((Ring.v 2) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11))))) + -(2 * ((Ring.v 2) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)))) + -((Ring.v 3) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11))))) + -(2 * ((Ring.v 3) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11)))), (Ring.v 0) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 1) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 2) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11)) + -((Ring.v 3) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11))) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11)), (Ring.v 0) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)) + -((Ring.v 1) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11))) + (Ring.v 2) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 3) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11)), (Ring.v 0) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 1) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)) + -((Ring.v 2) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11))) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)) + (Ring.v 3) * (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem mul_add (x y z : H) :
    HEqv (mul x (add y z)) (add (mul x y) (mul x z)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d]) (⟨-((Ring.v 0) * ((Ring.v 4) + (Ring.v 8))) + -((Ring.v 0) * ((Ring.v 5) + (Ring.v 9))) + -((Ring.v 0) * ((Ring.v 6) + (Ring.v 10))) + -((Ring.v 0) * ((Ring.v 7) + (Ring.v 11))) + -((Ring.v 1) * ((Ring.v 4) + (Ring.v 8))) + -(2 * ((Ring.v 1) * ((Ring.v 5) + (Ring.v 9)))) + -((Ring.v 2) * ((Ring.v 4) + (Ring.v 8))) + -(2 * ((Ring.v 2) * ((Ring.v 6) + (Ring.v 10)))) + -((Ring.v 3) * ((Ring.v 4) + (Ring.v 8))) + -(2 * ((Ring.v 3) * ((Ring.v 7) + (Ring.v 11)))), (Ring.v 0) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 0) * ((Ring.v 5) + (Ring.v 9)) + (Ring.v 0) * ((Ring.v 7) + (Ring.v 11)) + (Ring.v 1) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 1) * ((Ring.v 5) + (Ring.v 9)) + (Ring.v 2) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 2) * ((Ring.v 6) + (Ring.v 10)) + (Ring.v 2) * ((Ring.v 7) + (Ring.v 11)) + -((Ring.v 3) * ((Ring.v 6) + (Ring.v 10))) + (Ring.v 3) * ((Ring.v 7) + (Ring.v 11)), (Ring.v 0) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 0) * ((Ring.v 5) + (Ring.v 9)) + (Ring.v 0) * ((Ring.v 6) + (Ring.v 10)) + (Ring.v 1) * ((Ring.v 5) + (Ring.v 9)) + -((Ring.v 1) * ((Ring.v 7) + (Ring.v 11))) + (Ring.v 2) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 2) * ((Ring.v 6) + (Ring.v 10)) + (Ring.v 3) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 3) * ((Ring.v 5) + (Ring.v 9)) + (Ring.v 3) * ((Ring.v 7) + (Ring.v 11)), (Ring.v 0) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 0) * ((Ring.v 6) + (Ring.v 10)) + (Ring.v 0) * ((Ring.v 7) + (Ring.v 11)) + (Ring.v 1) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 1) * ((Ring.v 5) + (Ring.v 9)) + (Ring.v 1) * ((Ring.v 6) + (Ring.v 10)) + -((Ring.v 2) * ((Ring.v 5) + (Ring.v 9))) + (Ring.v 2) * ((Ring.v 6) + (Ring.v 10)) + (Ring.v 3) * ((Ring.v 4) + (Ring.v 8)) + (Ring.v 3) * ((Ring.v 7) + (Ring.v 11))⟩ : Quad Ring.Expr) (⟨(-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) + (-((Ring.v 0) * (Ring.v 8)) + -((Ring.v 0) * (Ring.v 9)) + -((Ring.v 0) * (Ring.v 10)) + -((Ring.v 0) * (Ring.v 11)) + -((Ring.v 1) * (Ring.v 8)) + -(2 * ((Ring.v 1) * (Ring.v 9))) + -((Ring.v 2) * (Ring.v 8)) + -(2 * ((Ring.v 2) * (Ring.v 10))) + -((Ring.v 3) * (Ring.v 8)) + -(2 * ((Ring.v 3) * (Ring.v 11)))), ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)) + ((Ring.v 0) * (Ring.v 8) + (Ring.v 0) * (Ring.v 9) + (Ring.v 0) * (Ring.v 11) + (Ring.v 1) * (Ring.v 8) + (Ring.v 1) * (Ring.v 9) + (Ring.v 2) * (Ring.v 8) + (Ring.v 2) * (Ring.v 10) + (Ring.v 2) * (Ring.v 11) + -((Ring.v 3) * (Ring.v 10)) + (Ring.v 3) * (Ring.v 11)), ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)) + ((Ring.v 0) * (Ring.v 8) + (Ring.v 0) * (Ring.v 9) + (Ring.v 0) * (Ring.v 10) + (Ring.v 1) * (Ring.v 9) + -((Ring.v 1) * (Ring.v 11)) + (Ring.v 2) * (Ring.v 8) + (Ring.v 2) * (Ring.v 10) + (Ring.v 3) * (Ring.v 8) + (Ring.v 3) * (Ring.v 9) + (Ring.v 3) * (Ring.v 11)), ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)) + ((Ring.v 0) * (Ring.v 8) + (Ring.v 0) * (Ring.v 10) + (Ring.v 0) * (Ring.v 11) + (Ring.v 1) * (Ring.v 8) + (Ring.v 1) * (Ring.v 9) + (Ring.v 1) * (Ring.v 10) + -((Ring.v 2) * (Ring.v 9)) + (Ring.v 2) * (Ring.v 10) + (Ring.v 3) * (Ring.v 8) + (Ring.v 3) * (Ring.v 11))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem add_mul (x y z : H) :
    HEqv (mul (add x y) z) (add (mul x z) (mul y z)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d]) (⟨-(((Ring.v 0) + (Ring.v 4)) * (Ring.v 8)) + -(((Ring.v 0) + (Ring.v 4)) * (Ring.v 9)) + -(((Ring.v 0) + (Ring.v 4)) * (Ring.v 10)) + -(((Ring.v 0) + (Ring.v 4)) * (Ring.v 11)) + -(((Ring.v 1) + (Ring.v 5)) * (Ring.v 8)) + -(2 * (((Ring.v 1) + (Ring.v 5)) * (Ring.v 9))) + -(((Ring.v 2) + (Ring.v 6)) * (Ring.v 8)) + -(2 * (((Ring.v 2) + (Ring.v 6)) * (Ring.v 10))) + -(((Ring.v 3) + (Ring.v 7)) * (Ring.v 8)) + -(2 * (((Ring.v 3) + (Ring.v 7)) * (Ring.v 11))), ((Ring.v 0) + (Ring.v 4)) * (Ring.v 8) + ((Ring.v 0) + (Ring.v 4)) * (Ring.v 9) + ((Ring.v 0) + (Ring.v 4)) * (Ring.v 11) + ((Ring.v 1) + (Ring.v 5)) * (Ring.v 8) + ((Ring.v 1) + (Ring.v 5)) * (Ring.v 9) + ((Ring.v 2) + (Ring.v 6)) * (Ring.v 8) + ((Ring.v 2) + (Ring.v 6)) * (Ring.v 10) + ((Ring.v 2) + (Ring.v 6)) * (Ring.v 11) + -(((Ring.v 3) + (Ring.v 7)) * (Ring.v 10)) + ((Ring.v 3) + (Ring.v 7)) * (Ring.v 11), ((Ring.v 0) + (Ring.v 4)) * (Ring.v 8) + ((Ring.v 0) + (Ring.v 4)) * (Ring.v 9) + ((Ring.v 0) + (Ring.v 4)) * (Ring.v 10) + ((Ring.v 1) + (Ring.v 5)) * (Ring.v 9) + -(((Ring.v 1) + (Ring.v 5)) * (Ring.v 11)) + ((Ring.v 2) + (Ring.v 6)) * (Ring.v 8) + ((Ring.v 2) + (Ring.v 6)) * (Ring.v 10) + ((Ring.v 3) + (Ring.v 7)) * (Ring.v 8) + ((Ring.v 3) + (Ring.v 7)) * (Ring.v 9) + ((Ring.v 3) + (Ring.v 7)) * (Ring.v 11), ((Ring.v 0) + (Ring.v 4)) * (Ring.v 8) + ((Ring.v 0) + (Ring.v 4)) * (Ring.v 10) + ((Ring.v 0) + (Ring.v 4)) * (Ring.v 11) + ((Ring.v 1) + (Ring.v 5)) * (Ring.v 8) + ((Ring.v 1) + (Ring.v 5)) * (Ring.v 9) + ((Ring.v 1) + (Ring.v 5)) * (Ring.v 10) + -(((Ring.v 2) + (Ring.v 6)) * (Ring.v 9)) + ((Ring.v 2) + (Ring.v 6)) * (Ring.v 10) + ((Ring.v 3) + (Ring.v 7)) * (Ring.v 8) + ((Ring.v 3) + (Ring.v 7)) * (Ring.v 11)⟩ : Quad Ring.Expr) (⟨(-((Ring.v 0) * (Ring.v 8)) + -((Ring.v 0) * (Ring.v 9)) + -((Ring.v 0) * (Ring.v 10)) + -((Ring.v 0) * (Ring.v 11)) + -((Ring.v 1) * (Ring.v 8)) + -(2 * ((Ring.v 1) * (Ring.v 9))) + -((Ring.v 2) * (Ring.v 8)) + -(2 * ((Ring.v 2) * (Ring.v 10))) + -((Ring.v 3) * (Ring.v 8)) + -(2 * ((Ring.v 3) * (Ring.v 11)))) + (-((Ring.v 4) * (Ring.v 8)) + -((Ring.v 4) * (Ring.v 9)) + -((Ring.v 4) * (Ring.v 10)) + -((Ring.v 4) * (Ring.v 11)) + -((Ring.v 5) * (Ring.v 8)) + -(2 * ((Ring.v 5) * (Ring.v 9))) + -((Ring.v 6) * (Ring.v 8)) + -(2 * ((Ring.v 6) * (Ring.v 10))) + -((Ring.v 7) * (Ring.v 8)) + -(2 * ((Ring.v 7) * (Ring.v 11)))), ((Ring.v 0) * (Ring.v 8) + (Ring.v 0) * (Ring.v 9) + (Ring.v 0) * (Ring.v 11) + (Ring.v 1) * (Ring.v 8) + (Ring.v 1) * (Ring.v 9) + (Ring.v 2) * (Ring.v 8) + (Ring.v 2) * (Ring.v 10) + (Ring.v 2) * (Ring.v 11) + -((Ring.v 3) * (Ring.v 10)) + (Ring.v 3) * (Ring.v 11)) + ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 6) * (Ring.v 11) + -((Ring.v 7) * (Ring.v 10)) + (Ring.v 7) * (Ring.v 11)), ((Ring.v 0) * (Ring.v 8) + (Ring.v 0) * (Ring.v 9) + (Ring.v 0) * (Ring.v 10) + (Ring.v 1) * (Ring.v 9) + -((Ring.v 1) * (Ring.v 11)) + (Ring.v 2) * (Ring.v 8) + (Ring.v 2) * (Ring.v 10) + (Ring.v 3) * (Ring.v 8) + (Ring.v 3) * (Ring.v 9) + (Ring.v 3) * (Ring.v 11)) + ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 9) + (Ring.v 4) * (Ring.v 10) + (Ring.v 5) * (Ring.v 9) + -((Ring.v 5) * (Ring.v 11)) + (Ring.v 6) * (Ring.v 8) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 9) + (Ring.v 7) * (Ring.v 11)), ((Ring.v 0) * (Ring.v 8) + (Ring.v 0) * (Ring.v 10) + (Ring.v 0) * (Ring.v 11) + (Ring.v 1) * (Ring.v 8) + (Ring.v 1) * (Ring.v 9) + (Ring.v 1) * (Ring.v 10) + -((Ring.v 2) * (Ring.v 9)) + (Ring.v 2) * (Ring.v 10) + (Ring.v 3) * (Ring.v 8) + (Ring.v 3) * (Ring.v 11)) + ((Ring.v 4) * (Ring.v 8) + (Ring.v 4) * (Ring.v 10) + (Ring.v 4) * (Ring.v 11) + (Ring.v 5) * (Ring.v 8) + (Ring.v 5) * (Ring.v 9) + (Ring.v 5) * (Ring.v 10) + -((Ring.v 6) * (Ring.v 9)) + (Ring.v 6) * (Ring.v 10) + (Ring.v 7) * (Ring.v 8) + (Ring.v 7) * (Ring.v 11))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem mul_neg (x y : H) :
    HEqv (mul x (neg y)) (neg (mul x y)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (⟨-((Ring.v 0) * (-(Ring.v 4))) + -((Ring.v 0) * (-(Ring.v 5))) + -((Ring.v 0) * (-(Ring.v 6))) + -((Ring.v 0) * (-(Ring.v 7))) + -((Ring.v 1) * (-(Ring.v 4))) + -(2 * ((Ring.v 1) * (-(Ring.v 5)))) + -((Ring.v 2) * (-(Ring.v 4))) + -(2 * ((Ring.v 2) * (-(Ring.v 6)))) + -((Ring.v 3) * (-(Ring.v 4))) + -(2 * ((Ring.v 3) * (-(Ring.v 7)))), (Ring.v 0) * (-(Ring.v 4)) + (Ring.v 0) * (-(Ring.v 5)) + (Ring.v 0) * (-(Ring.v 7)) + (Ring.v 1) * (-(Ring.v 4)) + (Ring.v 1) * (-(Ring.v 5)) + (Ring.v 2) * (-(Ring.v 4)) + (Ring.v 2) * (-(Ring.v 6)) + (Ring.v 2) * (-(Ring.v 7)) + -((Ring.v 3) * (-(Ring.v 6))) + (Ring.v 3) * (-(Ring.v 7)), (Ring.v 0) * (-(Ring.v 4)) + (Ring.v 0) * (-(Ring.v 5)) + (Ring.v 0) * (-(Ring.v 6)) + (Ring.v 1) * (-(Ring.v 5)) + -((Ring.v 1) * (-(Ring.v 7))) + (Ring.v 2) * (-(Ring.v 4)) + (Ring.v 2) * (-(Ring.v 6)) + (Ring.v 3) * (-(Ring.v 4)) + (Ring.v 3) * (-(Ring.v 5)) + (Ring.v 3) * (-(Ring.v 7)), (Ring.v 0) * (-(Ring.v 4)) + (Ring.v 0) * (-(Ring.v 6)) + (Ring.v 0) * (-(Ring.v 7)) + (Ring.v 1) * (-(Ring.v 4)) + (Ring.v 1) * (-(Ring.v 5)) + (Ring.v 1) * (-(Ring.v 6)) + -((Ring.v 2) * (-(Ring.v 5))) + (Ring.v 2) * (-(Ring.v 6)) + (Ring.v 3) * (-(Ring.v 4)) + (Ring.v 3) * (-(Ring.v 7))⟩ : Quad Ring.Expr) (⟨-(-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))), -((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)), -((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)), -((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem neg_mul (x y : H) :
    HEqv (mul (neg x) y) (neg (mul x y)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (⟨-((-(Ring.v 0)) * (Ring.v 4)) + -((-(Ring.v 0)) * (Ring.v 5)) + -((-(Ring.v 0)) * (Ring.v 6)) + -((-(Ring.v 0)) * (Ring.v 7)) + -((-(Ring.v 1)) * (Ring.v 4)) + -(2 * ((-(Ring.v 1)) * (Ring.v 5))) + -((-(Ring.v 2)) * (Ring.v 4)) + -(2 * ((-(Ring.v 2)) * (Ring.v 6))) + -((-(Ring.v 3)) * (Ring.v 4)) + -(2 * ((-(Ring.v 3)) * (Ring.v 7))), (-(Ring.v 0)) * (Ring.v 4) + (-(Ring.v 0)) * (Ring.v 5) + (-(Ring.v 0)) * (Ring.v 7) + (-(Ring.v 1)) * (Ring.v 4) + (-(Ring.v 1)) * (Ring.v 5) + (-(Ring.v 2)) * (Ring.v 4) + (-(Ring.v 2)) * (Ring.v 6) + (-(Ring.v 2)) * (Ring.v 7) + -((-(Ring.v 3)) * (Ring.v 6)) + (-(Ring.v 3)) * (Ring.v 7), (-(Ring.v 0)) * (Ring.v 4) + (-(Ring.v 0)) * (Ring.v 5) + (-(Ring.v 0)) * (Ring.v 6) + (-(Ring.v 1)) * (Ring.v 5) + -((-(Ring.v 1)) * (Ring.v 7)) + (-(Ring.v 2)) * (Ring.v 4) + (-(Ring.v 2)) * (Ring.v 6) + (-(Ring.v 3)) * (Ring.v 4) + (-(Ring.v 3)) * (Ring.v 5) + (-(Ring.v 3)) * (Ring.v 7), (-(Ring.v 0)) * (Ring.v 4) + (-(Ring.v 0)) * (Ring.v 6) + (-(Ring.v 0)) * (Ring.v 7) + (-(Ring.v 1)) * (Ring.v 4) + (-(Ring.v 1)) * (Ring.v 5) + (-(Ring.v 1)) * (Ring.v 6) + -((-(Ring.v 2)) * (Ring.v 5)) + (-(Ring.v 2)) * (Ring.v 6) + (-(Ring.v 3)) * (Ring.v 4) + (-(Ring.v 3)) * (Ring.v 7)⟩ : Quad Ring.Expr) (⟨-(-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))), -((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)), -((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)), -((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem mul_smul (x : H) (c : Weight) (y : H) :
    HEqv (mul x (smulH c y)) (smulH c (mul x y)) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d, c, y.a, y.b, y.c, y.d]) (⟨-((Ring.v 0) * ((Ring.v 4) * (Ring.v 5))) + -((Ring.v 0) * ((Ring.v 4) * (Ring.v 6))) + -((Ring.v 0) * ((Ring.v 4) * (Ring.v 7))) + -((Ring.v 0) * ((Ring.v 4) * (Ring.v 8))) + -((Ring.v 1) * ((Ring.v 4) * (Ring.v 5))) + -(2 * ((Ring.v 1) * ((Ring.v 4) * (Ring.v 6)))) + -((Ring.v 2) * ((Ring.v 4) * (Ring.v 5))) + -(2 * ((Ring.v 2) * ((Ring.v 4) * (Ring.v 7)))) + -((Ring.v 3) * ((Ring.v 4) * (Ring.v 5))) + -(2 * ((Ring.v 3) * ((Ring.v 4) * (Ring.v 8)))), (Ring.v 0) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 6)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 6)) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 7)) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 8)) + -((Ring.v 3) * ((Ring.v 4) * (Ring.v 7))) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8)), (Ring.v 0) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 6)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 7)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 6)) + -((Ring.v 1) * ((Ring.v 4) * (Ring.v 8))) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 7)) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 6)) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8)), (Ring.v 0) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 7)) + (Ring.v 0) * ((Ring.v 4) * (Ring.v 8)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 6)) + (Ring.v 1) * ((Ring.v 4) * (Ring.v 7)) + -((Ring.v 2) * ((Ring.v 4) * (Ring.v 6))) + (Ring.v 2) * ((Ring.v 4) * (Ring.v 7)) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 5)) + (Ring.v 3) * ((Ring.v 4) * (Ring.v 8))⟩ : Quad Ring.Expr) (⟨(Ring.v 4) * (-((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 0) * (Ring.v 8)) + -((Ring.v 1) * (Ring.v 5)) + -(2 * ((Ring.v 1) * (Ring.v 6))) + -((Ring.v 2) * (Ring.v 5)) + -(2 * ((Ring.v 2) * (Ring.v 7))) + -((Ring.v 3) * (Ring.v 5)) + -(2 * ((Ring.v 3) * (Ring.v 8)))), (Ring.v 4) * ((Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 8) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + (Ring.v 2) * (Ring.v 5) + (Ring.v 2) * (Ring.v 7) + (Ring.v 2) * (Ring.v 8) + -((Ring.v 3) * (Ring.v 7)) + (Ring.v 3) * (Ring.v 8)), (Ring.v 4) * ((Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 1) * (Ring.v 8)) + (Ring.v 2) * (Ring.v 5) + (Ring.v 2) * (Ring.v 7) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 6) + (Ring.v 3) * (Ring.v 8)), (Ring.v 4) * ((Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 0) * (Ring.v 8) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + (Ring.v 1) * (Ring.v 7) + -((Ring.v 2) * (Ring.v 6)) + (Ring.v 2) * (Ring.v 7) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 8))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem ofZ_mul (c : Weight) (x : H) :
    HEqv (mul (ofZ c) x) (smulH c x) :=
  eqv4_of_check (Ring.env zcring [c, x.a, x.b, x.c, x.d]) (⟨-((2 * (Ring.v 0)) * (Ring.v 1)) + -((2 * (Ring.v 0)) * (Ring.v 2)) + -((2 * (Ring.v 0)) * (Ring.v 3)) + -((2 * (Ring.v 0)) * (Ring.v 4)) + -((-(Ring.v 0)) * (Ring.v 1)) + -(2 * ((-(Ring.v 0)) * (Ring.v 2))) + -((-(Ring.v 0)) * (Ring.v 1)) + -(2 * ((-(Ring.v 0)) * (Ring.v 3))) + -((-(Ring.v 0)) * (Ring.v 1)) + -(2 * ((-(Ring.v 0)) * (Ring.v 4))), (2 * (Ring.v 0)) * (Ring.v 1) + (2 * (Ring.v 0)) * (Ring.v 2) + (2 * (Ring.v 0)) * (Ring.v 4) + (-(Ring.v 0)) * (Ring.v 1) + (-(Ring.v 0)) * (Ring.v 2) + (-(Ring.v 0)) * (Ring.v 1) + (-(Ring.v 0)) * (Ring.v 3) + (-(Ring.v 0)) * (Ring.v 4) + -((-(Ring.v 0)) * (Ring.v 3)) + (-(Ring.v 0)) * (Ring.v 4), (2 * (Ring.v 0)) * (Ring.v 1) + (2 * (Ring.v 0)) * (Ring.v 2) + (2 * (Ring.v 0)) * (Ring.v 3) + (-(Ring.v 0)) * (Ring.v 2) + -((-(Ring.v 0)) * (Ring.v 4)) + (-(Ring.v 0)) * (Ring.v 1) + (-(Ring.v 0)) * (Ring.v 3) + (-(Ring.v 0)) * (Ring.v 1) + (-(Ring.v 0)) * (Ring.v 2) + (-(Ring.v 0)) * (Ring.v 4), (2 * (Ring.v 0)) * (Ring.v 1) + (2 * (Ring.v 0)) * (Ring.v 3) + (2 * (Ring.v 0)) * (Ring.v 4) + (-(Ring.v 0)) * (Ring.v 1) + (-(Ring.v 0)) * (Ring.v 2) + (-(Ring.v 0)) * (Ring.v 3) + -((-(Ring.v 0)) * (Ring.v 2)) + (-(Ring.v 0)) * (Ring.v 3) + (-(Ring.v 0)) * (Ring.v 1) + (-(Ring.v 0)) * (Ring.v 4)⟩ : Quad Ring.Expr) (⟨(Ring.v 0) * (Ring.v 1), (Ring.v 0) * (Ring.v 2), (Ring.v 0) * (Ring.v 3), (Ring.v 0) * (Ring.v 4)⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem mul_ofZ (c : Weight) (x : H) :
    HEqv (mul x (ofZ c)) (smulH c x) :=
  eqv4_of_check (Ring.env zcring [c, x.a, x.b, x.c, x.d]) (⟨-((Ring.v 1) * (2 * (Ring.v 0))) + -((Ring.v 1) * (-(Ring.v 0))) + -((Ring.v 1) * (-(Ring.v 0))) + -((Ring.v 1) * (-(Ring.v 0))) + -((Ring.v 2) * (2 * (Ring.v 0))) + -(2 * ((Ring.v 2) * (-(Ring.v 0)))) + -((Ring.v 3) * (2 * (Ring.v 0))) + -(2 * ((Ring.v 3) * (-(Ring.v 0)))) + -((Ring.v 4) * (2 * (Ring.v 0))) + -(2 * ((Ring.v 4) * (-(Ring.v 0)))), (Ring.v 1) * (2 * (Ring.v 0)) + (Ring.v 1) * (-(Ring.v 0)) + (Ring.v 1) * (-(Ring.v 0)) + (Ring.v 2) * (2 * (Ring.v 0)) + (Ring.v 2) * (-(Ring.v 0)) + (Ring.v 3) * (2 * (Ring.v 0)) + (Ring.v 3) * (-(Ring.v 0)) + (Ring.v 3) * (-(Ring.v 0)) + -((Ring.v 4) * (-(Ring.v 0))) + (Ring.v 4) * (-(Ring.v 0)), (Ring.v 1) * (2 * (Ring.v 0)) + (Ring.v 1) * (-(Ring.v 0)) + (Ring.v 1) * (-(Ring.v 0)) + (Ring.v 2) * (-(Ring.v 0)) + -((Ring.v 2) * (-(Ring.v 0))) + (Ring.v 3) * (2 * (Ring.v 0)) + (Ring.v 3) * (-(Ring.v 0)) + (Ring.v 4) * (2 * (Ring.v 0)) + (Ring.v 4) * (-(Ring.v 0)) + (Ring.v 4) * (-(Ring.v 0)), (Ring.v 1) * (2 * (Ring.v 0)) + (Ring.v 1) * (-(Ring.v 0)) + (Ring.v 1) * (-(Ring.v 0)) + (Ring.v 2) * (2 * (Ring.v 0)) + (Ring.v 2) * (-(Ring.v 0)) + (Ring.v 2) * (-(Ring.v 0)) + -((Ring.v 3) * (-(Ring.v 0))) + (Ring.v 3) * (-(Ring.v 0)) + (Ring.v 4) * (2 * (Ring.v 0)) + (Ring.v 4) * (-(Ring.v 0))⟩ : Quad Ring.Expr) (⟨(Ring.v 0) * (Ring.v 1), (Ring.v 0) * (Ring.v 2), (Ring.v 0) * (Ring.v 3), (Ring.v 0) * (Ring.v 4)⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem ofZ_zmul (c d : Weight) :
    HEqv (ofZ (zmul c d)) (mul (ofZ c) (ofZ d)) :=
  eqv4_of_check (Ring.env zcring [c, d]) (⟨2 * ((Ring.v 0) * (Ring.v 1)), -((Ring.v 0) * (Ring.v 1)), -((Ring.v 0) * (Ring.v 1)), -((Ring.v 0) * (Ring.v 1))⟩ : Quad Ring.Expr) (⟨-((2 * (Ring.v 0)) * (2 * (Ring.v 1))) + -((2 * (Ring.v 0)) * (-(Ring.v 1))) + -((2 * (Ring.v 0)) * (-(Ring.v 1))) + -((2 * (Ring.v 0)) * (-(Ring.v 1))) + -((-(Ring.v 0)) * (2 * (Ring.v 1))) + -(2 * ((-(Ring.v 0)) * (-(Ring.v 1)))) + -((-(Ring.v 0)) * (2 * (Ring.v 1))) + -(2 * ((-(Ring.v 0)) * (-(Ring.v 1)))) + -((-(Ring.v 0)) * (2 * (Ring.v 1))) + -(2 * ((-(Ring.v 0)) * (-(Ring.v 1)))), (2 * (Ring.v 0)) * (2 * (Ring.v 1)) + (2 * (Ring.v 0)) * (-(Ring.v 1)) + (2 * (Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (2 * (Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (2 * (Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + -((-(Ring.v 0)) * (-(Ring.v 1))) + (-(Ring.v 0)) * (-(Ring.v 1)), (2 * (Ring.v 0)) * (2 * (Ring.v 1)) + (2 * (Ring.v 0)) * (-(Ring.v 1)) + (2 * (Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + -((-(Ring.v 0)) * (-(Ring.v 1))) + (-(Ring.v 0)) * (2 * (Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (2 * (Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)), (2 * (Ring.v 0)) * (2 * (Ring.v 1)) + (2 * (Ring.v 0)) * (-(Ring.v 1)) + (2 * (Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (2 * (Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1)) + -((-(Ring.v 0)) * (-(Ring.v 1))) + (-(Ring.v 0)) * (-(Ring.v 1)) + (-(Ring.v 0)) * (2 * (Ring.v 1)) + (-(Ring.v 0)) * (-(Ring.v 1))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem normZ_ofZ (c : Weight) :
    Isometric (normZ (ofZ c)) (zmul c c) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c]) ((2 * (Ring.v 0)) * (2 * (Ring.v 0)) + (2 * (Ring.v 0)) * (-(Ring.v 0)) + (2 * (Ring.v 0)) * (-(Ring.v 0)) + (2 * (Ring.v 0)) * (-(Ring.v 0)) + (-(Ring.v 0)) * (-(Ring.v 0)) + (-(Ring.v 0)) * (-(Ring.v 0)) + (-(Ring.v 0)) * (-(Ring.v 0))) ((Ring.v 0) * (Ring.v 0)) rfl

theorem D0_lip (q0 q1 q2 q3 : Weight) :
    Isometric (D0 (lip q0 q1 q2 q3)) (zmul (zofNat 2) q0) :=
  Ring.eqv_of_check zcring (Ring.env zcring [q0, q1, q2, q3]) ((2 * (Ring.v 0))) ((2) * (Ring.v 0)) rfl

theorem D0_add (x y : H) :
    Isometric (D0 (add x y)) (zadd (D0 x) (D0 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (((Ring.v 0) + (Ring.v 4))) (((Ring.v 0)) + ((Ring.v 4))) rfl

theorem D0_sub (t : H) (N : Weight) (u : H) :
    Isometric (D0 (add t (neg (smulH N u)))) (zadd (D0 t) (zneg (zmul N (D0 u)))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [t.a, t.b, t.c, t.d, N, u.a, u.b, u.c, u.d]) (((Ring.v 0) + (-((Ring.v 4) * (Ring.v 5))))) (((Ring.v 0)) + (-((Ring.v 4) * ((Ring.v 5))))) rfl

theorem D0_smul (c : Weight) (y : H) :
    Isometric (D0 (smulH c y)) (zmul c (D0 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, y.a, y.b, y.c, y.d]) (((Ring.v 0) * (Ring.v 1))) ((Ring.v 0) * ((Ring.v 1))) rfl

theorem D1_lip (q0 q1 q2 q3 : Weight) :
    Isometric (D1 (lip q0 q1 q2 q3)) (zmul (zofNat 2) q1) :=
  Ring.eqv_of_check zcring (Ring.env zcring [q0, q1, q2, q3]) ((2 * (Ring.v 0)) + 2 * ((Ring.v 1) + -(Ring.v 0))) ((2) * (Ring.v 1)) rfl

theorem D1_add (x y : H) :
    Isometric (D1 (add x y)) (zadd (D1 x) (D1 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (((Ring.v 0) + (Ring.v 4)) + 2 * ((Ring.v 1) + (Ring.v 5))) (((Ring.v 0) + 2 * (Ring.v 1)) + ((Ring.v 4) + 2 * (Ring.v 5))) rfl

theorem D1_sub (t : H) (N : Weight) (u : H) :
    Isometric (D1 (add t (neg (smulH N u)))) (zadd (D1 t) (zneg (zmul N (D1 u)))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [t.a, t.b, t.c, t.d, N, u.a, u.b, u.c, u.d]) (((Ring.v 0) + (-((Ring.v 4) * (Ring.v 5)))) + 2 * ((Ring.v 1) + (-((Ring.v 4) * (Ring.v 6))))) (((Ring.v 0) + 2 * (Ring.v 1)) + (-((Ring.v 4) * ((Ring.v 5) + 2 * (Ring.v 6))))) rfl

theorem D1_smul (c : Weight) (y : H) :
    Isometric (D1 (smulH c y)) (zmul c (D1 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, y.a, y.b, y.c, y.d]) (((Ring.v 0) * (Ring.v 1)) + 2 * ((Ring.v 0) * (Ring.v 2))) ((Ring.v 0) * ((Ring.v 1) + 2 * (Ring.v 2))) rfl

theorem D2_lip (q0 q1 q2 q3 : Weight) :
    Isometric (D2 (lip q0 q1 q2 q3)) (zmul (zofNat 2) q2) :=
  Ring.eqv_of_check zcring (Ring.env zcring [q0, q1, q2, q3]) ((2 * (Ring.v 0)) + 2 * ((Ring.v 2) + -(Ring.v 0))) ((2) * (Ring.v 2)) rfl

theorem D2_add (x y : H) :
    Isometric (D2 (add x y)) (zadd (D2 x) (D2 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (((Ring.v 0) + (Ring.v 4)) + 2 * ((Ring.v 2) + (Ring.v 6))) (((Ring.v 0) + 2 * (Ring.v 2)) + ((Ring.v 4) + 2 * (Ring.v 6))) rfl

theorem D2_sub (t : H) (N : Weight) (u : H) :
    Isometric (D2 (add t (neg (smulH N u)))) (zadd (D2 t) (zneg (zmul N (D2 u)))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [t.a, t.b, t.c, t.d, N, u.a, u.b, u.c, u.d]) (((Ring.v 0) + (-((Ring.v 4) * (Ring.v 5)))) + 2 * ((Ring.v 2) + (-((Ring.v 4) * (Ring.v 7))))) (((Ring.v 0) + 2 * (Ring.v 2)) + (-((Ring.v 4) * ((Ring.v 5) + 2 * (Ring.v 7))))) rfl

theorem D2_smul (c : Weight) (y : H) :
    Isometric (D2 (smulH c y)) (zmul c (D2 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, y.a, y.b, y.c, y.d]) (((Ring.v 0) * (Ring.v 1)) + 2 * ((Ring.v 0) * (Ring.v 3))) ((Ring.v 0) * ((Ring.v 1) + 2 * (Ring.v 3))) rfl

theorem D3_lip (q0 q1 q2 q3 : Weight) :
    Isometric (D3 (lip q0 q1 q2 q3)) (zmul (zofNat 2) q3) :=
  Ring.eqv_of_check zcring (Ring.env zcring [q0, q1, q2, q3]) ((2 * (Ring.v 0)) + 2 * ((Ring.v 3) + -(Ring.v 0))) ((2) * (Ring.v 3)) rfl

theorem D3_add (x y : H) :
    Isometric (D3 (add x y)) (zadd (D3 x) (D3 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (((Ring.v 0) + (Ring.v 4)) + 2 * ((Ring.v 3) + (Ring.v 7))) (((Ring.v 0) + 2 * (Ring.v 3)) + ((Ring.v 4) + 2 * (Ring.v 7))) rfl

theorem D3_sub (t : H) (N : Weight) (u : H) :
    Isometric (D3 (add t (neg (smulH N u)))) (zadd (D3 t) (zneg (zmul N (D3 u)))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [t.a, t.b, t.c, t.d, N, u.a, u.b, u.c, u.d]) (((Ring.v 0) + (-((Ring.v 4) * (Ring.v 5)))) + 2 * ((Ring.v 3) + (-((Ring.v 4) * (Ring.v 8))))) (((Ring.v 0) + 2 * (Ring.v 3)) + (-((Ring.v 4) * ((Ring.v 5) + 2 * (Ring.v 8))))) rfl

theorem D3_smul (c : Weight) (y : H) :
    Isometric (D3 (smulH c y)) (zmul c (D3 y)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, y.a, y.b, y.c, y.d]) (((Ring.v 0) * (Ring.v 1)) + 2 * ((Ring.v 0) * (Ring.v 4))) ((Ring.v 0) * ((Ring.v 1) + 2 * (Ring.v 4))) rfl

theorem div_split (z w u : H) :
    HEqv z (add (mul u w) (add z (neg (mul u w)))) :=
  eqv4_of_check (Ring.env zcring [z.a, z.b, z.c, z.d, w.a, w.b, w.c, w.d, u.a, u.b, u.c, u.d]) (⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ : Quad Ring.Expr) (⟨(-((Ring.v 8) * (Ring.v 4)) + -((Ring.v 8) * (Ring.v 5)) + -((Ring.v 8) * (Ring.v 6)) + -((Ring.v 8) * (Ring.v 7)) + -((Ring.v 9) * (Ring.v 4)) + -(2 * ((Ring.v 9) * (Ring.v 5))) + -((Ring.v 10) * (Ring.v 4)) + -(2 * ((Ring.v 10) * (Ring.v 6))) + -((Ring.v 11) * (Ring.v 4)) + -(2 * ((Ring.v 11) * (Ring.v 7)))) + ((Ring.v 0) + (-(-((Ring.v 8) * (Ring.v 4)) + -((Ring.v 8) * (Ring.v 5)) + -((Ring.v 8) * (Ring.v 6)) + -((Ring.v 8) * (Ring.v 7)) + -((Ring.v 9) * (Ring.v 4)) + -(2 * ((Ring.v 9) * (Ring.v 5))) + -((Ring.v 10) * (Ring.v 4)) + -(2 * ((Ring.v 10) * (Ring.v 6))) + -((Ring.v 11) * (Ring.v 4)) + -(2 * ((Ring.v 11) * (Ring.v 7)))))), ((Ring.v 8) * (Ring.v 4) + (Ring.v 8) * (Ring.v 5) + (Ring.v 8) * (Ring.v 7) + (Ring.v 9) * (Ring.v 4) + (Ring.v 9) * (Ring.v 5) + (Ring.v 10) * (Ring.v 4) + (Ring.v 10) * (Ring.v 6) + (Ring.v 10) * (Ring.v 7) + -((Ring.v 11) * (Ring.v 6)) + (Ring.v 11) * (Ring.v 7)) + ((Ring.v 1) + (-((Ring.v 8) * (Ring.v 4) + (Ring.v 8) * (Ring.v 5) + (Ring.v 8) * (Ring.v 7) + (Ring.v 9) * (Ring.v 4) + (Ring.v 9) * (Ring.v 5) + (Ring.v 10) * (Ring.v 4) + (Ring.v 10) * (Ring.v 6) + (Ring.v 10) * (Ring.v 7) + -((Ring.v 11) * (Ring.v 6)) + (Ring.v 11) * (Ring.v 7)))), ((Ring.v 8) * (Ring.v 4) + (Ring.v 8) * (Ring.v 5) + (Ring.v 8) * (Ring.v 6) + (Ring.v 9) * (Ring.v 5) + -((Ring.v 9) * (Ring.v 7)) + (Ring.v 10) * (Ring.v 4) + (Ring.v 10) * (Ring.v 6) + (Ring.v 11) * (Ring.v 4) + (Ring.v 11) * (Ring.v 5) + (Ring.v 11) * (Ring.v 7)) + ((Ring.v 2) + (-((Ring.v 8) * (Ring.v 4) + (Ring.v 8) * (Ring.v 5) + (Ring.v 8) * (Ring.v 6) + (Ring.v 9) * (Ring.v 5) + -((Ring.v 9) * (Ring.v 7)) + (Ring.v 10) * (Ring.v 4) + (Ring.v 10) * (Ring.v 6) + (Ring.v 11) * (Ring.v 4) + (Ring.v 11) * (Ring.v 5) + (Ring.v 11) * (Ring.v 7)))), ((Ring.v 8) * (Ring.v 4) + (Ring.v 8) * (Ring.v 6) + (Ring.v 8) * (Ring.v 7) + (Ring.v 9) * (Ring.v 4) + (Ring.v 9) * (Ring.v 5) + (Ring.v 9) * (Ring.v 6) + -((Ring.v 10) * (Ring.v 5)) + (Ring.v 10) * (Ring.v 6) + (Ring.v 11) * (Ring.v 4) + (Ring.v 11) * (Ring.v 7)) + ((Ring.v 3) + (-((Ring.v 8) * (Ring.v 4) + (Ring.v 8) * (Ring.v 6) + (Ring.v 8) * (Ring.v 7) + (Ring.v 9) * (Ring.v 4) + (Ring.v 9) * (Ring.v 5) + (Ring.v 9) * (Ring.v 6) + -((Ring.v 10) * (Ring.v 5)) + (Ring.v 10) * (Ring.v 6) + (Ring.v 11) * (Ring.v 4) + (Ring.v 11) * (Ring.v 7))))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem gcd_base_comb (z w : H) :
    HEqv z (add (mul (ofZ (zofNat 1)) z) (mul zero w)) :=
  eqv4_of_check (Ring.env zcring [z.a, z.b, z.c, z.d, w.a, w.b, w.c, w.d]) (⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ : Quad Ring.Expr) (⟨(-((2 * (1)) * (Ring.v 0)) + -((2 * (1)) * (Ring.v 1)) + -((2 * (1)) * (Ring.v 2)) + -((2 * (1)) * (Ring.v 3)) + -((-(1)) * (Ring.v 0)) + -(2 * ((-(1)) * (Ring.v 1))) + -((-(1)) * (Ring.v 0)) + -(2 * ((-(1)) * (Ring.v 2))) + -((-(1)) * (Ring.v 0)) + -(2 * ((-(1)) * (Ring.v 3)))) + (-((0) * (Ring.v 4)) + -((0) * (Ring.v 5)) + -((0) * (Ring.v 6)) + -((0) * (Ring.v 7)) + -((0) * (Ring.v 4)) + -(2 * ((0) * (Ring.v 5))) + -((0) * (Ring.v 4)) + -(2 * ((0) * (Ring.v 6))) + -((0) * (Ring.v 4)) + -(2 * ((0) * (Ring.v 7)))), ((2 * (1)) * (Ring.v 0) + (2 * (1)) * (Ring.v 1) + (2 * (1)) * (Ring.v 3) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 1) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 2) + (-(1)) * (Ring.v 3) + -((-(1)) * (Ring.v 2)) + (-(1)) * (Ring.v 3)) + ((0) * (Ring.v 4) + (0) * (Ring.v 5) + (0) * (Ring.v 7) + (0) * (Ring.v 4) + (0) * (Ring.v 5) + (0) * (Ring.v 4) + (0) * (Ring.v 6) + (0) * (Ring.v 7) + -((0) * (Ring.v 6)) + (0) * (Ring.v 7)), ((2 * (1)) * (Ring.v 0) + (2 * (1)) * (Ring.v 1) + (2 * (1)) * (Ring.v 2) + (-(1)) * (Ring.v 1) + -((-(1)) * (Ring.v 3)) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 2) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 1) + (-(1)) * (Ring.v 3)) + ((0) * (Ring.v 4) + (0) * (Ring.v 5) + (0) * (Ring.v 6) + (0) * (Ring.v 5) + -((0) * (Ring.v 7)) + (0) * (Ring.v 4) + (0) * (Ring.v 6) + (0) * (Ring.v 4) + (0) * (Ring.v 5) + (0) * (Ring.v 7)), ((2 * (1)) * (Ring.v 0) + (2 * (1)) * (Ring.v 2) + (2 * (1)) * (Ring.v 3) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 1) + (-(1)) * (Ring.v 2) + -((-(1)) * (Ring.v 1)) + (-(1)) * (Ring.v 2) + (-(1)) * (Ring.v 0) + (-(1)) * (Ring.v 3)) + ((0) * (Ring.v 4) + (0) * (Ring.v 6) + (0) * (Ring.v 7) + (0) * (Ring.v 4) + (0) * (Ring.v 5) + (0) * (Ring.v 6) + -((0) * (Ring.v 5)) + (0) * (Ring.v 6) + (0) * (Ring.v 4) + (0) * (Ring.v 7))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem zero_mul (z : H) :
    HEqv (mul zero z) zero :=
  eqv4_of_check (Ring.env zcring [z.a, z.b, z.c, z.d]) (⟨-((0) * (Ring.v 0)) + -((0) * (Ring.v 1)) + -((0) * (Ring.v 2)) + -((0) * (Ring.v 3)) + -((0) * (Ring.v 0)) + -(2 * ((0) * (Ring.v 1))) + -((0) * (Ring.v 0)) + -(2 * ((0) * (Ring.v 2))) + -((0) * (Ring.v 0)) + -(2 * ((0) * (Ring.v 3))), (0) * (Ring.v 0) + (0) * (Ring.v 1) + (0) * (Ring.v 3) + (0) * (Ring.v 0) + (0) * (Ring.v 1) + (0) * (Ring.v 0) + (0) * (Ring.v 2) + (0) * (Ring.v 3) + -((0) * (Ring.v 2)) + (0) * (Ring.v 3), (0) * (Ring.v 0) + (0) * (Ring.v 1) + (0) * (Ring.v 2) + (0) * (Ring.v 1) + -((0) * (Ring.v 3)) + (0) * (Ring.v 0) + (0) * (Ring.v 2) + (0) * (Ring.v 0) + (0) * (Ring.v 1) + (0) * (Ring.v 3), (0) * (Ring.v 0) + (0) * (Ring.v 2) + (0) * (Ring.v 3) + (0) * (Ring.v 0) + (0) * (Ring.v 1) + (0) * (Ring.v 2) + -((0) * (Ring.v 1)) + (0) * (Ring.v 2) + (0) * (Ring.v 0) + (0) * (Ring.v 3)⟩ : Quad Ring.Expr) (⟨0, 0, 0, 0⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem rem_eq (r s : H) :
    HEqv r (add (add s r) (neg s)) :=
  eqv4_of_check (Ring.env zcring [r.a, r.b, r.c, r.d, s.a, s.b, s.c, s.d]) (⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ : Quad Ring.Expr) (⟨((Ring.v 4) + (Ring.v 0)) + (-(Ring.v 4)), ((Ring.v 5) + (Ring.v 1)) + (-(Ring.v 5)), ((Ring.v 6) + (Ring.v 2)) + (-(Ring.v 6)), ((Ring.v 7) + (Ring.v 3)) + (-(Ring.v 7))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem swap_atoms (A1 A2 A3 : H) :
    HEqv (add A1 (add A2 (neg A3))) (add A2 (add A1 (neg A3))) :=
  eqv4_of_check (Ring.env zcring [A1.a, A1.b, A1.c, A1.d, A2.a, A2.b, A2.c, A2.d, A3.a, A3.b, A3.c, A3.d]) (⟨(Ring.v 0) + ((Ring.v 4) + (-(Ring.v 8))), (Ring.v 1) + ((Ring.v 5) + (-(Ring.v 9))), (Ring.v 2) + ((Ring.v 6) + (-(Ring.v 10))), (Ring.v 3) + ((Ring.v 7) + (-(Ring.v 11)))⟩ : Quad Ring.Expr) (⟨(Ring.v 4) + ((Ring.v 0) + (-(Ring.v 8))), (Ring.v 5) + ((Ring.v 1) + (-(Ring.v 9))), (Ring.v 6) + ((Ring.v 2) + (-(Ring.v 10))), (Ring.v 7) + ((Ring.v 3) + (-(Ring.v 11)))⟩ : Quad Ring.Expr) rfl rfl rfl rfl

theorem normZ_alpha (X Y : Weight) :
    Isometric (normZ (lip (zofNat 1) X Y (zofNat 0))) (zadd (zadd (zmul X X) (zmul Y Y)) (zofNat 1)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [X, Y]) ((2 * (1)) * (2 * (1)) + (2 * (1)) * ((Ring.v 0) + -(1)) + (2 * (1)) * ((Ring.v 1) + -(1)) + (2 * (1)) * ((0) + -(1)) + ((Ring.v 0) + -(1)) * ((Ring.v 0) + -(1)) + ((Ring.v 1) + -(1)) * ((Ring.v 1) + -(1)) + ((0) + -(1)) * ((0) + -(1))) ((((Ring.v 0) * (Ring.v 0)) + ((Ring.v 1) * (Ring.v 1))) + (1)) rfl

theorem smulH_a (c : Weight) (x : H) :
    Isometric (smulH c x).a (zmul c x.a) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, x.a, x.b, x.c, x.d]) ((Ring.v 0) * (Ring.v 1)) ((Ring.v 0) * (Ring.v 1)) rfl

theorem smulH_b (c : Weight) (x : H) :
    Isometric (smulH c x).b (zmul c x.b) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, x.a, x.b, x.c, x.d]) ((Ring.v 0) * (Ring.v 2)) ((Ring.v 0) * (Ring.v 2)) rfl

theorem smulH_c (c : Weight) (x : H) :
    Isometric (smulH c x).c (zmul c x.c) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, x.a, x.b, x.c, x.d]) ((Ring.v 0) * (Ring.v 3)) ((Ring.v 0) * (Ring.v 3)) rfl

theorem smulH_d (c : Weight) (x : H) :
    Isometric (smulH c x).d (zmul c x.d) :=
  Ring.eqv_of_check zcring (Ring.env zcring [c, x.a, x.b, x.c, x.d]) ((Ring.v 0) * (Ring.v 4)) ((Ring.v 0) * (Ring.v 4)) rfl

theorem two_b (x : H) :
    Isometric (zmul (zofNat 2) x.b) (zadd (D1 x) (zneg (D0 x))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) ((2) * (Ring.v 1)) (((Ring.v 0) + 2 * (Ring.v 1)) + (-((Ring.v 0)))) rfl

theorem two_c (x : H) :
    Isometric (zmul (zofNat 2) x.c) (zadd (D2 x) (zneg (D0 x))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) ((2) * (Ring.v 2)) (((Ring.v 0) + 2 * (Ring.v 2)) + (-((Ring.v 0)))) rfl

theorem two_d (x : H) :
    Isometric (zmul (zofNat 2) x.d) (zadd (D3 x) (zneg (D0 x))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d]) ((2) * (Ring.v 3)) (((Ring.v 0) + 2 * (Ring.v 3)) + (-((Ring.v 0)))) rfl

theorem add_neg_self (x : H) :
    HEqv (add x (neg x)) zero :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d]) (⟨(Ring.v 0) + (-(Ring.v 0)), (Ring.v 1) + (-(Ring.v 1)), (Ring.v 2) + (-(Ring.v 2)), (Ring.v 3) + (-(Ring.v 3))⟩ : Quad Ring.Expr) (⟨0, 0, 0, 0⟩ : Quad Ring.Expr) rfl rfl rfl rfl


theorem two_D0_mul (x y : H) :
    Isometric (zmul (zofNat 2) (D0 (mul x y))) (zadd (zadd (zadd (zmul (D0 x) (D0 y)) (zneg (zmul (D1 x) (D1 y)))) (zneg (zmul (D2 x) (D2 y)))) (zneg (zmul (D3 x) (D3 y)))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ((2) * ((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))))) ((((((Ring.v 0)) * ((Ring.v 4))) + (-(((Ring.v 0) + 2 * (Ring.v 1)) * ((Ring.v 4) + 2 * (Ring.v 5))))) + (-(((Ring.v 0) + 2 * (Ring.v 2)) * ((Ring.v 4) + 2 * (Ring.v 6))))) + (-(((Ring.v 0) + 2 * (Ring.v 3)) * ((Ring.v 4) + 2 * (Ring.v 7))))) rfl

theorem two_D1_mul (x y : H) :
    Isometric (zmul (zofNat 2) (D1 (mul x y))) (zadd (zadd (zadd (zmul (D0 x) (D1 y)) (zmul (D1 x) (D0 y))) (zmul (D2 x) (D3 y))) (zneg (zmul (D3 x) (D2 y)))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ((2) * ((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) + 2 * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 2) * (Ring.v 7) + -((Ring.v 3) * (Ring.v 6)) + (Ring.v 3) * (Ring.v 7)))) ((((((Ring.v 0)) * ((Ring.v 4) + 2 * (Ring.v 5))) + (((Ring.v 0) + 2 * (Ring.v 1)) * ((Ring.v 4)))) + (((Ring.v 0) + 2 * (Ring.v 2)) * ((Ring.v 4) + 2 * (Ring.v 7)))) + (-(((Ring.v 0) + 2 * (Ring.v 3)) * ((Ring.v 4) + 2 * (Ring.v 6))))) rfl

theorem two_D2_mul (x y : H) :
    Isometric (zmul (zofNat 2) (D2 (mul x y))) (zadd (zadd (zadd (zmul (D0 x) (D2 y)) (zneg (zmul (D1 x) (D3 y)))) (zmul (D2 x) (D0 y))) (zmul (D3 x) (D1 y))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ((2) * ((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) + 2 * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 5) + (Ring.v 0) * (Ring.v 6) + (Ring.v 1) * (Ring.v 5) + -((Ring.v 1) * (Ring.v 7)) + (Ring.v 2) * (Ring.v 4) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 5) + (Ring.v 3) * (Ring.v 7)))) ((((((Ring.v 0)) * ((Ring.v 4) + 2 * (Ring.v 6))) + (-(((Ring.v 0) + 2 * (Ring.v 1)) * ((Ring.v 4) + 2 * (Ring.v 7))))) + (((Ring.v 0) + 2 * (Ring.v 2)) * ((Ring.v 4)))) + (((Ring.v 0) + 2 * (Ring.v 3)) * ((Ring.v 4) + 2 * (Ring.v 5)))) rfl

theorem two_D3_mul (x y : H) :
    Isometric (zmul (zofNat 2) (D3 (mul x y))) (zadd (zadd (zadd (zmul (D0 x) (D3 y)) (zmul (D1 x) (D2 y))) (zneg (zmul (D2 x) (D1 y)))) (zmul (D3 x) (D0 y))) :=
  Ring.eqv_of_check zcring (Ring.env zcring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ((2) * ((-((Ring.v 0) * (Ring.v 4)) + -((Ring.v 0) * (Ring.v 5)) + -((Ring.v 0) * (Ring.v 6)) + -((Ring.v 0) * (Ring.v 7)) + -((Ring.v 1) * (Ring.v 4)) + -(2 * ((Ring.v 1) * (Ring.v 5))) + -((Ring.v 2) * (Ring.v 4)) + -(2 * ((Ring.v 2) * (Ring.v 6))) + -((Ring.v 3) * (Ring.v 4)) + -(2 * ((Ring.v 3) * (Ring.v 7)))) + 2 * ((Ring.v 0) * (Ring.v 4) + (Ring.v 0) * (Ring.v 6) + (Ring.v 0) * (Ring.v 7) + (Ring.v 1) * (Ring.v 4) + (Ring.v 1) * (Ring.v 5) + (Ring.v 1) * (Ring.v 6) + -((Ring.v 2) * (Ring.v 5)) + (Ring.v 2) * (Ring.v 6) + (Ring.v 3) * (Ring.v 4) + (Ring.v 3) * (Ring.v 7)))) ((((((Ring.v 0)) * ((Ring.v 4) + 2 * (Ring.v 7))) + (((Ring.v 0) + 2 * (Ring.v 1)) * ((Ring.v 4) + 2 * (Ring.v 6)))) + (-(((Ring.v 0) + 2 * (Ring.v 2)) * ((Ring.v 4) + 2 * (Ring.v 5))))) + (((Ring.v 0) + 2 * (Ring.v 3)) * ((Ring.v 4)))) rfl

theorem add_zero (x : H) :
    HEqv x (add x zero) :=
  eqv4_of_check (Ring.env zcring [x.a, x.b, x.c, x.d]) (⟨Ring.v 0, Ring.v 1, Ring.v 2, Ring.v 3⟩ : Quad Ring.Expr) (⟨(Ring.v 0) + (0), (Ring.v 1) + (0), (Ring.v 2) + (0), (Ring.v 3) + (0)⟩ : Quad Ring.Expr) rfl rfl rfl rfl


/-! ## The norm as a natural -/

/-- The norm, as a natural. -/
def nrm (x : H) : Nat := Gauss.mag (normZ x)

theorem nrm_def (x : H) : nrm x = Gauss.mag (normZ x) := rfl

theorem four_normZ_pm (x : H) :
    Isometric (zmul (zofNat 4) (normZ x))
      (zofNat (Gauss.mag (D0 x) * Gauss.mag (D0 x) + Gauss.mag (D1 x) * Gauss.mag (D1 x)
        + Gauss.mag (D2 x) * Gauss.mag (D2 x) + Gauss.mag (D3 x) * Gauss.mag (D3 x))) :=
  isometric_trans (four_normZ x) (Four.sq4_pm (Gauss.isPM_mag _) (Gauss.isPM_mag _) (Gauss.isPM_mag _) (Gauss.isPM_mag _))

/-- **The norm is a natural**: `N(x) = nrm x`. -/
theorem normZ_eqv (x : H) : Isometric (normZ x) (zofNat (nrm x)) := by
  show Isometric (normZ x) (zofNat (Gauss.mag (normZ x)))
  cases Gauss.isPM_mag (normZ x) with
  | inl hpos => exact hpos
  | inr hneg =>
    have h1 : Isometric (zneg (zofNat (4 * Gauss.mag (normZ x))))
        (zofNat (Gauss.mag (D0 x) * Gauss.mag (D0 x) + Gauss.mag (D1 x) * Gauss.mag (D1 x)
          + Gauss.mag (D2 x) * Gauss.mag (D2 x) + Gauss.mag (D3 x) * Gauss.mag (D3 x))) :=
      isometric_trans (isometric_symm (isometric_trans (zmul_congr (isometric_refl _) hneg)
        (isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat 4, zofNat (Gauss.mag (normZ x))])
          (Ring.v 0 * -Ring.v 1) (-(Ring.v 0 * Ring.v 1)) rfl) (zneg_congr (zofNat_mul _ _)))))
        (four_normZ_pm x)
    have h2 : 0 + 0 = 4 * Gauss.mag (normZ x) + _ := h1
    have hK : Gauss.mag (normZ x) = 0 := by
      have h4 : 4 * Gauss.mag (normZ x) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h2.symm))
      cases hm : Gauss.mag (normZ x) with
      | zero => rfl
      | succ k => rw [hm] at h4; exact absurd h4 (fun h => Nat.noConfusion h)
    rw [hK] at hneg ⊢
    exact isometric_trans hneg (isometric_of_eq rfl rfl)

theorem four_nrm (x : H) : 4 * nrm x = Gauss.mag (D0 x) * Gauss.mag (D0 x) + Gauss.mag (D1 x) * Gauss.mag (D1 x)
    + Gauss.mag (D2 x) * Gauss.mag (D2 x) + Gauss.mag (D3 x) * Gauss.mag (D3 x) :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (zofNat_mul _ _))
    (isometric_trans (zmul_congr (isometric_refl _) (isometric_symm (normZ_eqv x))) (four_normZ_pm x)))

theorem nrm_congr {x y : H} (h : HEqv x y) : nrm x = nrm y :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (normZ_eqv x)) (isometric_trans (normZ_congr h) (normZ_eqv y)))

/-- **The norm is multiplicative.** -/
theorem nrm_mul (x y : H) : nrm (mul x y) = nrm x * nrm y :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (normZ_eqv _)) (isometric_trans (normZ_mul x y)
    (isometric_trans (zmul_congr (normZ_eqv x) (normZ_eqv y)) (zofNat_mul _ _))))

theorem nrm_conj (x : H) : nrm (conj x) = nrm x :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (normZ_eqv _)) (isometric_trans (normZ_conj x) (normZ_eqv x)))

/-! ## Doubled coordinates determine the element; cancelling an integer -/

theorem zcancel {n : Nat} (hn : 0 < n) {b b' : Weight}
    (h : Isometric (zmul (zofNat n) b) (zmul (zofNat n) b')) : Isometric b b' := by
  have h' : n * b false + 0 * b true + (n * b' true + 0 * b' false) = n * b true + 0 * b false + (n * b' false + 0 * b' true) := h
  have e1 : n * b false + 0 * b true + (n * b' true + 0 * b' false) = n * (b false + b' true) :=
    nat_eq_of_check (nenv [n, b false, b true, b' false, b' true])
      (Ring.v 0 * Ring.v 1 + 0 * Ring.v 2 + (Ring.v 0 * Ring.v 4 + 0 * Ring.v 3)) (Ring.v 0 * (Ring.v 1 + Ring.v 4)) rfl rfl rfl
  have e2 : n * b true + 0 * b false + (n * b' false + 0 * b' true) = n * (b true + b' false) :=
    nat_eq_of_check (nenv [n, b false, b true, b' false, b' true])
      (Ring.v 0 * Ring.v 2 + 0 * Ring.v 1 + (Ring.v 0 * Ring.v 3 + 0 * Ring.v 4)) (Ring.v 0 * (Ring.v 2 + Ring.v 3)) rfl rfl rfl
  exact Nat.eq_of_mul_eq_mul_left hn (e1.symm.trans (h'.trans e2))

theorem cancel2 {b b' : Weight} (h : Isometric (zmul (zofNat 2) b) (zmul (zofNat 2) b')) : Isometric b b' :=
  zcancel (Nat.zero_lt_succ 1) h

/-- **The doubled coordinates determine the element.** -/
theorem D_inj {x y : H} (h0 : Isometric (D0 x) (D0 y)) (h1 : Isometric (D1 x) (D1 y)) (h2 : Isometric (D2 x) (D2 y))
    (h3 : Isometric (D3 x) (D3 y)) : HEqv x y :=
  ⟨h0,
   cancel2 (isometric_trans (two_b x) (isometric_trans (zadd_congr h1 (zneg_congr h0)) (isometric_symm (two_b y)))),
   cancel2 (isometric_trans (two_c x) (isometric_trans (zadd_congr h2 (zneg_congr h0)) (isometric_symm (two_c y)))),
   cancel2 (isometric_trans (two_d x) (isometric_trans (zadd_congr h3 (zneg_congr h0)) (isometric_symm (two_d y))))⟩

/-- Norm zero is zero. -/
theorem nrm_zero_eqv {x : H} (h : nrm x = 0) : HEqv x zero := by
  have h4 := four_nrm x
  rw [h] at h4
  have ⟨e0, e1, e2, e3⟩ := Four.sq_zero_of_sum h4.symm
  exact D_inj (eqv_zero_of_isPM_zero (e0 ▸ Gauss.isPM_mag (D0 x))) (eqv_zero_of_isPM_zero (e1 ▸ Gauss.isPM_mag (D1 x)))
    (eqv_zero_of_isPM_zero (e2 ▸ Gauss.isPM_mag (D2 x))) (eqv_zero_of_isPM_zero (e3 ▸ Gauss.isPM_mag (D3 x)))

theorem nrm_zero : nrm zero = 0 := rfl

theorem smulH_cancel {n : Nat} (hn : 0 < n) {x y : H} (h : HEqv (smulH (zofNat n) x) (smulH (zofNat n) y)) : HEqv x y :=
  ⟨zcancel hn (isometric_trans (isometric_symm (smulH_a _ x)) (isometric_trans h.1 (smulH_a _ y))),
   zcancel hn (isometric_trans (isometric_symm (smulH_b _ x)) (isometric_trans h.2.1 (smulH_b _ y))),
   zcancel hn (isometric_trans (isometric_symm (smulH_c _ x)) (isometric_trans h.2.2.1 (smulH_c _ y))),
   zcancel hn (isometric_trans (isometric_symm (smulH_d _ x)) (isometric_trans h.2.2.2 (smulH_d _ y)))⟩

/-! ## Signs and the half-integral units -/

/-- `v` or `−v`. -/
def sgnW : Bool → Weight → Weight
  | true, v => v
  | false, v => zneg v

theorem pm_sign {s : Weight} {n : Nat} (h : IsPM s n) : ∃ σ : Bool, Isometric s (sgnW σ (zofNat n)) :=
  h.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)

theorem sgnW_scale (n : Nat) : ∀ σ : Bool, Isometric (sgnW σ (zofNat n)) (zmul (zofNat n) (sgnW σ (zofNat 1)))
  | true => Ring.eqv_of_check zcring (Ring.env zcring [zofNat n]) (Ring.v 0) (Ring.v 0 * 1) rfl
  | false => Ring.eqv_of_check zcring (Ring.env zcring [zofNat n]) (-Ring.v 0) (Ring.v 0 * -1) rfl

/-- `(σ₁ − σ₀)/2`. -/
def dh : Bool → Bool → Weight
  | true, true => zofNat 0
  | false, false => zofNat 0
  | false, true => zofNat 1
  | true, false => zneg (zofNat 1)

/-- The unit with doubled coordinates `(±1, ±1, ±1, ±1)`. -/
def hurE (σ0 σ1 σ2 σ3 : Bool) : H := ⟨sgnW σ0 (zofNat 1), dh σ0 σ1, dh σ0 σ2, dh σ0 σ3⟩

theorem D0_hurE (σ0 σ1 σ2 σ3 : Bool) : Isometric (D0 (hurE σ0 σ1 σ2 σ3)) (sgnW σ0 (zofNat 1)) := isometric_refl _
theorem D1_hurE : ∀ σ0 σ1 σ2 σ3 : Bool, Isometric (D1 (hurE σ0 σ1 σ2 σ3)) (sgnW σ1 (zofNat 1))
  | true, true, _, _ => rfl | true, false, _, _ => rfl | false, true, _, _ => rfl | false, false, _, _ => rfl
theorem D2_hurE : ∀ σ0 σ1 σ2 σ3 : Bool, Isometric (D2 (hurE σ0 σ1 σ2 σ3)) (sgnW σ2 (zofNat 1))
  | true, _, true, _ => rfl | true, _, false, _ => rfl | false, _, true, _ => rfl | false, _, false, _ => rfl
theorem D3_hurE : ∀ σ0 σ1 σ2 σ3 : Bool, Isometric (D3 (hurE σ0 σ1 σ2 σ3)) (sgnW σ3 (zofNat 1))
  | true, _, _, true => rfl | true, _, _, false => rfl | false, _, _, true => rfl | false, _, _, false => rfl

/-! ## Euclidean division on the right -/

theorem reduce_coord {T N q s : Weight} {n : Nat} (hT : Isometric T (zadd (zmul q (zofNat (2 * n))) s))
    (hN : Isometric N (zofNat n)) : Isometric (zadd T (zneg (zmul N (zmul (zofNat 2) q)))) s :=
  isometric_trans (zadd_congr (isometric_trans hT (zadd_congr (zmul_congr (isometric_refl q) (isometric_symm (zofNat_mul 2 n)))
      (isometric_refl s))) (zneg_congr (zmul_congr hN (isometric_refl _))))
    (Ring.eqv_of_check zcring (Ring.env zcring [q, zofNat 2, zofNat n, s])
      (Ring.v 0 * (Ring.v 1 * Ring.v 2) + Ring.v 3 + -(Ring.v 2 * (Ring.v 1 * Ring.v 0))) (Ring.v 3) rfl)

theorem exact_coord {T q s : Weight} {n : Nat} {σ : Bool} (hT : Isometric T (zadd (zmul q (zofNat (2 * n))) s))
    (hs : Isometric s (sgnW σ (zofNat n))) :
    Isometric T (zmul (zofNat n) (zadd (zmul (zofNat 2) q) (sgnW σ (zofNat 1)))) :=
  isometric_trans hT (isometric_trans (zadd_congr (zmul_congr (isometric_refl q) (isometric_symm (zofNat_mul 2 n)))
      (isometric_trans hs (sgnW_scale n σ)))
    (Ring.eqv_of_check zcring (Ring.env zcring [q, zofNat 2, zofNat n, sgnW σ (zofNat 1)])
      (Ring.v 0 * (Ring.v 1 * Ring.v 2) + Ring.v 2 * Ring.v 3) (Ring.v 2 * (Ring.v 1 * Ring.v 0 + Ring.v 3)) rfl))

theorem le_of_two_le {S n : Nat} (h : 2 * S ≤ 2 * n) : S ≤ n :=
  Gauss.le_of_mul_le_mul_right' (c := 2) (by rw [Nat.mul_comm S, Nat.mul_comm n]; exact h) (Nat.zero_lt_succ 1)

theorem lt_of_four_lt {a n : Nat} (h : 4 * (a * n) < 4 * (n * n)) : a < n :=
  match Nat.lt_or_ge a n with
  | Or.inl hlt => hlt
  | Or.inr hge => absurd h (Nat.not_lt_of_le (Nat.mul_le_mul (Nat.le_refl 4) (Nat.mul_le_mul hge (Nat.le_refl n))))

theorem sq_lt_of_lt {S n : Nat} (h : S < n) : S * S < n * n :=
  Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h) (Nat.lt_of_le_of_lt (Nat.zero_le S) h)

theorem all_eq {S0 S1 S2 S3 n : Nat} (h0 : S0 ≤ n) (h1 : S1 ≤ n) (h2 : S2 ≤ n) (h3 : S3 ≤ n)
    (hs : 4 * (n * n) ≤ S0 * S0 + S1 * S1 + S2 * S2 + S3 * S3) : S0 = n ∧ S1 = n ∧ S2 = n ∧ S3 = n := by
  have e4 : 4 * (n * n) = n * n + n * n + n * n + n * n :=
    nat_eq_of_check (nenv [n]) (4 * (Ring.v 0 * Ring.v 0)) (Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0) rfl rfl rfl
  rw [e4] at hs
  have q0 := Nat.mul_le_mul h0 h0
  have q1 := Nat.mul_le_mul h1 h1
  have q2 := Nat.mul_le_mul h2 h2
  have q3 := Nat.mul_le_mul h3 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact match Nat.lt_or_ge S0 n with
    | Or.inr hge => Nat.le_antisymm h0 hge
    | Or.inl hlt => absurd hs (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_right
        (Nat.add_lt_add_right (sq_lt_of_lt hlt) _) _) _) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) q1) q2) q3)))
  · exact match Nat.lt_or_ge S1 n with
    | Or.inr hge => Nat.le_antisymm h1 hge
    | Or.inl hlt => absurd hs (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_right
        (Nat.add_lt_add_left (sq_lt_of_lt hlt) _) _) _) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add q0 (Nat.le_refl _)) q2) q3)))
  · exact match Nat.lt_or_ge S2 n with
    | Or.inr hge => Nat.le_antisymm h2 hge
    | Or.inl hlt => absurd hs (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right
        (Nat.add_lt_add_left (sq_lt_of_lt hlt) _) _) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add q0 q1) (Nat.le_refl _)) q3)))
  · exact match Nat.lt_or_ge S3 n with
    | Or.inr hge => Nat.le_antisymm h3 hge
    | Or.inl hlt => absurd hs (Nat.not_le_of_gt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (sq_lt_of_lt hlt) _) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add q0 q1) q2) (Nat.le_refl _))))

/-- The remainder's doubled coordinates, read against `w̄`. -/
theorem rem_conj (z w u : H) : HEqv (mul (add z (neg (mul u w))) (conj w))
    (add (mul z (conj w)) (neg (smulH (normZ w) u))) :=
  heqv_trans (add_mul z (neg (mul u w)) (conj w)) (add_congr (heqv_refl _)
    (heqv_trans (neg_mul (mul u w) (conj w)) (neg_congr
      (heqv_trans (mul_assoc u w (conj w)) (heqv_trans (mul_congr (heqv_refl u) (mul_conj_self w))
        (mul_ofZ (normZ w) u))))))

/-- Four times the norm, through magnitudes of the doubled coordinates. -/
theorem four_nrm_of {x : H} {s0 s1 s2 s3 : Weight} {S0 S1 S2 S3 : Nat}
    (k0 : Isometric (D0 x) s0) (k1 : Isometric (D1 x) s1) (k2 : Isometric (D2 x) s2) (k3 : Isometric (D3 x) s3)
    (p0 : IsPM s0 S0) (p1 : IsPM s1 S1) (p2 : IsPM s2 S2) (p3 : IsPM s3 S3) :
    4 * nrm x = S0 * S0 + S1 * S1 + S2 * S2 + S3 * S3 :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (zofNat_mul 4 (nrm x)))
    (isometric_trans (zmul_congr (isometric_refl _) (isometric_symm (normZ_eqv x)))
      (isometric_trans (four_normZ x) (isometric_trans (Four.sq4_congr k0 k1 k2 k3) (Four.sq4_pm p0 p1 p2 p3)))))

/-- Rounding `t` to the Lipschitz lattice, `n` a natural: the doubled coordinates of `t − N u` are
the four remainders. -/
theorem round_lip {t : H} {N q0 q1 q2 q3 s0 s1 s2 s3 : Weight} {n : Nat} (hN : Isometric N (zofNat n))
    (h0 : Isometric (D0 t) (zadd (zmul q0 (zofNat (2 * n))) s0))
    (h1 : Isometric (D1 t) (zadd (zmul q1 (zofNat (2 * n))) s1))
    (h2 : Isometric (D2 t) (zadd (zmul q2 (zofNat (2 * n))) s2))
    (h3 : Isometric (D3 t) (zadd (zmul q3 (zofNat (2 * n))) s3)) {x : H}
    (hx : HEqv x (add t (neg (smulH N (lip q0 q1 q2 q3))))) :
    Isometric (D0 x) s0 ∧ Isometric (D1 x) s1 ∧ Isometric (D2 x) s2 ∧ Isometric (D3 x) s3 :=
  ⟨isometric_trans hx.1 (isometric_trans (D0_sub t N (lip q0 q1 q2 q3)) (isometric_trans (zadd_congr (isometric_refl _)
      (zneg_congr (zmul_congr (isometric_refl _) (D0_lip q0 q1 q2 q3)))) (reduce_coord h0 hN))),
   isometric_trans (D1_congr hx) (isometric_trans (D1_sub t N (lip q0 q1 q2 q3)) (isometric_trans (zadd_congr (isometric_refl _)
      (zneg_congr (zmul_congr (isometric_refl _) (D1_lip q0 q1 q2 q3)))) (reduce_coord h1 hN))),
   isometric_trans (D2_congr hx) (isometric_trans (D2_sub t N (lip q0 q1 q2 q3)) (isometric_trans (zadd_congr (isometric_refl _)
      (zneg_congr (zmul_congr (isometric_refl _) (D2_lip q0 q1 q2 q3)))) (reduce_coord h2 hN))),
   isometric_trans (D3_congr hx) (isometric_trans (D3_sub t N (lip q0 q1 q2 q3)) (isometric_trans (zadd_congr (isometric_refl _)
      (zneg_congr (zmul_congr (isometric_refl _) (D3_lip q0 q1 q2 q3)))) (reduce_coord h3 hN)))⟩

/-- When every remainder is `±n`, `t` is exactly `n` times a Hurwitz integer: the rounding plus a
half-integral unit. -/
theorem round_hur {t : H} {q0 q1 q2 q3 s0 s1 s2 s3 : Weight} {n : Nat} {σ0 σ1 σ2 σ3 : Bool}
    (h0 : Isometric (D0 t) (zadd (zmul q0 (zofNat (2 * n))) s0))
    (h1 : Isometric (D1 t) (zadd (zmul q1 (zofNat (2 * n))) s1))
    (h2 : Isometric (D2 t) (zadd (zmul q2 (zofNat (2 * n))) s2))
    (h3 : Isometric (D3 t) (zadd (zmul q3 (zofNat (2 * n))) s3))
    (t0 : Isometric s0 (sgnW σ0 (zofNat n))) (t1 : Isometric s1 (sgnW σ1 (zofNat n)))
    (t2 : Isometric s2 (sgnW σ2 (zofNat n))) (t3 : Isometric s3 (sgnW σ3 (zofNat n))) :
    HEqv t (smulH (zofNat n) (add (lip q0 q1 q2 q3) (hurE σ0 σ1 σ2 σ3))) :=
  D_inj
    (isometric_trans (exact_coord h0 t0) (isometric_symm (isometric_trans (D0_smul _ _)
      (zmul_congr (isometric_refl _) (isometric_trans (D0_add _ _) (zadd_congr (D0_lip q0 q1 q2 q3) (D0_hurE σ0 σ1 σ2 σ3)))))))
    (isometric_trans (exact_coord h1 t1) (isometric_symm (isometric_trans (D1_smul _ _)
      (zmul_congr (isometric_refl _) (isometric_trans (D1_add _ _) (zadd_congr (D1_lip q0 q1 q2 q3) (D1_hurE σ0 σ1 σ2 σ3)))))))
    (isometric_trans (exact_coord h2 t2) (isometric_symm (isometric_trans (D2_smul _ _)
      (zmul_congr (isometric_refl _) (isometric_trans (D2_add _ _) (zadd_congr (D2_lip q0 q1 q2 q3) (D2_hurE σ0 σ1 σ2 σ3)))))))
    (isometric_trans (exact_coord h3 t3) (isometric_symm (isometric_trans (D3_smul _ _)
      (zmul_congr (isometric_refl _) (isometric_trans (D3_add _ _) (zadd_congr (D3_lip q0 q1 q2 q3) (D3_hurE σ0 σ1 σ2 σ3)))))))

/-- Dividing exactly: `z w̄ = N(w) u` gives `z = u w`. -/
theorem exact_div {z w u : H} (hw : 0 < nrm w) (ht : HEqv (mul z (conj w)) (smulH (zofNat (nrm w)) u)) :
    HEqv z (mul u w) := by
  apply smulH_cancel hw
  refine heqv_trans (heqv_symm (mul_ofZ (zofNat (nrm w)) z)) ?_
  refine heqv_trans (mul_congr (heqv_refl z) (heqv_trans (ofZ_congr (isometric_symm (normZ_eqv w)))
    (heqv_symm (conj_mul_self w)))) ?_
  refine heqv_trans (heqv_symm (mul_assoc z (conj w) w)) ?_
  refine heqv_trans (mul_congr (heqv_trans ht (heqv_symm (mul_ofZ (zofNat (nrm w)) u))) (heqv_refl w)) ?_
  refine heqv_trans (mul_assoc u (ofZ (zofNat (nrm w))) w) ?_
  exact heqv_trans (mul_congr (heqv_refl u) (ofZ_mul (zofNat (nrm w)) w)) (mul_smul u (zofNat (nrm w)) w)

/-- **Euclidean division on the right**: `z = q w + r` with `N(r) < N(w)`, rounding `z w̄` to the
Lipschitz lattice, or exactly when it sits halfway on every axis. -/
theorem div_right (z w : H) (hw : 0 < nrm w) : ∃ q r : H, HEqv z (add (mul q w) r) ∧ nrm r < nrm w := by
  have hn2 : 0 < 2 * nrm w := Nat.mul_pos (Nat.zero_lt_succ 1) hw
  obtain ⟨q0, s0, S0, h0, p0, b0⟩ := Gauss.round (D0 (mul z (conj w))) hn2
  obtain ⟨q1, s1, S1, h1, p1, b1⟩ := Gauss.round (D1 (mul z (conj w))) hn2
  obtain ⟨q2, s2, S2, h2, p2, b2⟩ := Gauss.round (D2 (mul z (conj w))) hn2
  obtain ⟨q3, s3, S3, h3, p3, b3⟩ := Gauss.round (D3 (mul z (conj w))) hn2
  cases Nat.lt_or_ge (S0 * S0 + S1 * S1 + S2 * S2 + S3 * S3) (4 * (nrm w * nrm w)) with
  | inl hlt =>
    have ⟨k0, k1, k2, k3⟩ := round_lip (normZ_eqv w) h0 h1 h2 h3 (rem_conj z w (lip q0 q1 q2 q3))
    have hkey := four_nrm_of k0 k1 k2 k3 p0 p1 p2 p3
    have hn : nrm (mul (add z (neg (mul (lip q0 q1 q2 q3) w))) (conj w))
        = nrm (add z (neg (mul (lip q0 q1 q2 q3) w))) * nrm w :=
      (nrm_mul (add z (neg (mul (lip q0 q1 q2 q3) w))) (conj w)).trans
        (congrArg (nrm (add z (neg (mul (lip q0 q1 q2 q3) w))) * ·) (nrm_conj w))
    exact ⟨lip q0 q1 q2 q3, add z (neg (mul (lip q0 q1 q2 q3) w)), div_split z w (lip q0 q1 q2 q3),
      lt_of_four_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq ((congrArg (4 * ·) hn).symm.trans hkey)) hlt)⟩
  | inr hge =>
    have ⟨e0, e1, e2, e3⟩ := all_eq (le_of_two_le b0) (le_of_two_le b1) (le_of_two_le b2) (le_of_two_le b3) hge
    obtain ⟨σ0, t0⟩ := pm_sign (e0 ▸ p0)
    obtain ⟨σ1, t1⟩ := pm_sign (e1 ▸ p1)
    obtain ⟨σ2, t2⟩ := pm_sign (e2 ▸ p2)
    obtain ⟨σ3, t3⟩ := pm_sign (e3 ▸ p3)
    have hz := exact_div hw (round_hur h0 h1 h2 h3 t0 t1 t2 t3)
    refine ⟨add (lip q0 q1 q2 q3) (hurE σ0 σ1 σ2 σ3), zero, heqv_trans hz (add_zero _), ?_⟩
    rw [nrm_zero]
    exact hw

/-! ## The integral quaternions alone do not divide with remainder -/

theorem normZ_lip (q0 q1 q2 q3 : Weight) : Isometric (normZ (lip q0 q1 q2 q3)) (Four.sq4 q0 q1 q2 q3) :=
  Ring.eqv_of_check zcring (Ring.env zcring [q0, q1, q2, q3])
    ((2 * Ring.v 0)*(2 * Ring.v 0) + (2 * Ring.v 0)*(Ring.v 1 + -Ring.v 0) + (2 * Ring.v 0)*(Ring.v 2 + -Ring.v 0) + (2 * Ring.v 0)*(Ring.v 3 + -Ring.v 0) + (Ring.v 1 + -Ring.v 0)*(Ring.v 1 + -Ring.v 0) + (Ring.v 2 + -Ring.v 0)*(Ring.v 2 + -Ring.v 0) + (Ring.v 3 + -Ring.v 0)*(Ring.v 3 + -Ring.v 0))
    (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) rfl

theorem nrm_lip (q0 q1 q2 q3 : Weight) : nrm (lip q0 q1 q2 q3) =
    Gauss.mag q0 * Gauss.mag q0 + Gauss.mag q1 * Gauss.mag q1 + Gauss.mag q2 * Gauss.mag q2 + Gauss.mag q3 * Gauss.mag q3 :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (normZ_eqv _)) (isometric_trans (normZ_lip q0 q1 q2 q3)
    (Four.sq4_pm (Gauss.isPM_mag q0) (Gauss.isPM_mag q1) (Gauss.isPM_mag q2) (Gauss.isPM_mag q3))))

/-- An `r` with `1 = 2q + r` is odd, so its square is at least `1`. -/
theorem one_le_of_odd {q r : Weight} (h : Isometric (zofNat 1) (zadd (zmul (zofNat 2) q) r)) :
    1 ≤ Gauss.mag r * Gauss.mag r := by
  have hr := Gauss.isPM_mag r
  cases hm : Gauss.mag r with
  | zero =>
    rw [hm] at hr
    have h0 := eqv_zero_of_isPM_zero hr
    exact (no_int_mid_zero_one q (isometric_symm (isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring []) (0 + 1) 1 rfl)
      (isometric_trans h (isometric_trans (zadd_congr (isometric_refl _) h0)
        (Ring.eqv_of_check zcring (Ring.env zcring [q]) (2 * Ring.v 0 + 0) (Ring.v 0 + Ring.v 0) rfl)))))).elim
  | succ k => exact Nat.mul_le_mul (Nat.le_add_left 1 k) (Nat.le_add_left 1 k)

/-- **The integral quaternions fail exactly here**: `1 + i + j + k`, halfway between the multiples of `2` on
every axis, has no quotient and remainder by `2` with integral components and a remainder of smaller
norm. (In the Hurwitz order it is `2 ω`.) -/
theorem no_integral_division (q0 q1 q2 q3 r0 r1 r2 r3 : Weight)
    (h0 : Isometric (zofNat 1) (zadd (zmul (zofNat 2) q0) r0)) (h1 : Isometric (zofNat 1) (zadd (zmul (zofNat 2) q1) r1))
    (h2 : Isometric (zofNat 1) (zadd (zmul (zofNat 2) q2) r2)) (h3 : Isometric (zofNat 1) (zadd (zmul (zofNat 2) q3) r3)) :
    ¬ nrm (lip r0 r1 r2 r3) < nrm (ofZ (zofNat 2)) := fun hlt => by
  rw [nrm_lip] at hlt
  exact absurd hlt (Nat.not_lt_of_le (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one_le_of_odd h0) (one_le_of_odd h1))
    (one_le_of_odd h2)) (one_le_of_odd h3)))

theorem integral_components {q0 q1 q2 q3 r0 r1 r2 r3 : Weight}
    (h : HEqv (lip (zofNat 1) (zofNat 1) (zofNat 1) (zofNat 1)) (add (mul (lip q0 q1 q2 q3) (ofZ (zofNat 2))) (lip r0 r1 r2 r3))) :
    Isometric (zofNat 1) (zadd (zmul (zofNat 2) q0) r0) ∧ Isometric (zofNat 1) (zadd (zmul (zofNat 2) q1) r1) ∧
      Isometric (zofNat 1) (zadd (zmul (zofNat 2) q2) r2) ∧ Isometric (zofNat 1) (zadd (zmul (zofNat 2) q3) r3) :=
  have h' := heqv_trans h (add_congr (mul_ofZ (zofNat 2) (lip q0 q1 q2 q3)) (heqv_refl _))
  have key : ∀ {D q r : Weight}, Isometric (zmul (zofNat 2) (zofNat 1)) D →
      Isometric D (zadd (zmul (zofNat 2) (zmul (zofNat 2) q)) (zmul (zofNat 2) r)) →
      Isometric (zofNat 1) (zadd (zmul (zofNat 2) q) r) := fun {D q r} a b =>
    cancel2 (isometric_trans a (isometric_trans b (Ring.eqv_of_check zcring (Ring.env zcring [q, r])
      (2 * (2 * Ring.v 0) + 2 * Ring.v 1) (2 * (2 * Ring.v 0 + Ring.v 1)) rfl)))
  ⟨key (isometric_symm (D0_lip (zofNat 1) (zofNat 1) (zofNat 1) (zofNat 1))) (isometric_trans h'.1 (isometric_trans (D0_add _ _)
      (zadd_congr (isometric_trans (D0_smul (zofNat 2) (lip q0 q1 q2 q3)) (zmul_congr (isometric_refl _) (D0_lip q0 q1 q2 q3))) (D0_lip r0 r1 r2 r3)))),
   key (isometric_symm (D1_lip (zofNat 1) (zofNat 1) (zofNat 1) (zofNat 1))) (isometric_trans (D1_congr h') (isometric_trans (D1_add _ _)
      (zadd_congr (isometric_trans (D1_smul (zofNat 2) (lip q0 q1 q2 q3)) (zmul_congr (isometric_refl _) (D1_lip q0 q1 q2 q3))) (D1_lip r0 r1 r2 r3)))),
   key (isometric_symm (D2_lip (zofNat 1) (zofNat 1) (zofNat 1) (zofNat 1))) (isometric_trans (D2_congr h') (isometric_trans (D2_add _ _)
      (zadd_congr (isometric_trans (D2_smul (zofNat 2) (lip q0 q1 q2 q3)) (zmul_congr (isometric_refl _) (D2_lip q0 q1 q2 q3))) (D2_lip r0 r1 r2 r3)))),
   key (isometric_symm (D3_lip (zofNat 1) (zofNat 1) (zofNat 1) (zofNat 1))) (isometric_trans (D3_congr h') (isometric_trans (D3_add _ _)
      (zadd_congr (isometric_trans (D3_smul (zofNat 2) (lip q0 q1 q2 q3)) (zmul_congr (isometric_refl _) (D3_lip q0 q1 q2 q3))) (D3_lip r0 r1 r2 r3))))⟩

/-- **Division with remainder fails for the integral quaternions**: `1 + i + j + k` by `2`. -/
theorem lipschitz_not_euclidean : ¬ ∃ q0 q1 q2 q3 r0 r1 r2 r3 : Weight,
    HEqv (lip (zofNat 1) (zofNat 1) (zofNat 1) (zofNat 1)) (add (mul (lip q0 q1 q2 q3) (ofZ (zofNat 2))) (lip r0 r1 r2 r3)) ∧
      nrm (lip r0 r1 r2 r3) < nrm (ofZ (zofNat 2)) :=
  fun ⟨q0, q1, q2, q3, r0, r1, r2, r3, h, hlt⟩ =>
    have ⟨h0, h1, h2, h3⟩ := integral_components h
    no_integral_division q0 q1 q2 q3 r0 r1 r2 r3 h0 h1 h2 h3 hlt

/-! ## A greatest common right divisor, with Bézout's coefficients -/

/-- `g` divides `z` on the right. -/
def RDvd (g z : H) : Prop := ∃ h, HEqv z (mul h g)

theorem rdvd_def (g z : H) : RDvd g z = ∃ h, HEqv z (mul h g) := rfl

theorem gcd_right : ∀ (N : Nat) (z w : H), nrm w ≤ N →
    ∃ g l m : H, HEqv g (add (mul l z) (mul m w)) ∧ RDvd g z ∧ RDvd g w := by
  intro N
  induction N with
  | zero =>
    intro z w hn
    have h0 := nrm_zero_eqv (Nat.eq_zero_of_le_zero hn)
    exact ⟨z, ofZ (zofNat 1), zero, gcd_base_comb z w, ⟨ofZ (zofNat 1), heqv_symm (one_mul z)⟩,
      ⟨zero, heqv_trans h0 (heqv_symm (zero_mul z))⟩⟩
  | succ N ih =>
    intro z w hn
    cases Nat.decEq (nrm w) 0 with
    | isTrue h0 =>
      exact ⟨z, ofZ (zofNat 1), zero, gcd_base_comb z w, ⟨ofZ (zofNat 1), heqv_symm (one_mul z)⟩,
        ⟨zero, heqv_trans (nrm_zero_eqv h0) (heqv_symm (zero_mul z))⟩⟩
    | isFalse hne =>
      obtain ⟨q, r, hz, hr⟩ := div_right z w (Nat.pos_of_ne_zero hne)
      obtain ⟨g, l, m, hg, ⟨h1, hw1⟩, ⟨h2, hr2⟩⟩ := ih w r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr hn))
      have hrz : HEqv r (add z (neg (mul q w))) :=
        heqv_trans (rem_eq r (mul q w)) (add_congr (heqv_symm hz) (heqv_refl _))
      refine ⟨g, m, add l (neg (mul m q)), ?_, ⟨add (mul q h1) h2, ?_⟩, ⟨h1, hw1⟩⟩
      · refine heqv_trans hg (heqv_trans (add_congr (heqv_refl _) (mul_congr (heqv_refl m) hrz)) ?_)
        refine heqv_trans (add_congr (heqv_refl _) (heqv_trans (mul_add _ _ _) (add_congr (heqv_refl _)
          (heqv_trans (mul_neg _ _) (neg_congr (heqv_symm (mul_assoc _ _ _))))))) ?_
        refine heqv_trans (swap_atoms _ _ _) ?_
        exact add_congr (heqv_refl _) (heqv_symm (heqv_trans (add_mul _ _ _) (add_congr (heqv_refl _) (neg_mul _ _))))
      · refine heqv_trans hz (heqv_trans (add_congr (mul_congr (heqv_refl q) hw1) hr2) ?_)
        exact heqv_trans (add_congr (heqv_symm (mul_assoc _ _ _)) (heqv_refl _)) (heqv_symm (add_mul _ _ _))

/-! ## Every prime is a sum of four squares, through the Hurwitz integers -/

theorem no_two {p h : Nat} (hp : IsPrime p) (hodd : p = 2 * h + 1) (T : Weight)
    (H2 : Isometric (zofNat 2) (zmul (zofNat p) T)) : False := by
  have hpm : IsPM (zmul (zofNat p) T) (p * Gauss.mag T) := isPM_zmul (Or.inl (isometric_refl _)) (Gauss.isPM_mag T)
  cases hpm with
  | inl hq =>
    have e : 2 = p * Gauss.mag T := (zofNat_iso_iff _ _).1 (isometric_trans H2 hq)
    have hp2 : p = 2 := prime_dvd_prime hp prime_two ⟨Gauss.mag T, e⟩
    exact Four.two_ne_odd 1 h (hp2.symm.trans hodd)
  | inr hq =>
    have e : 2 + p * Gauss.mag T = 0 + 0 := isometric_trans H2 hq
    exact Nat.noConfusion ((Nat.add_comm _ _).symm.trans e)

/-- **Every prime is a sum of four squares, through the Hurwitz integers**: with
`x² + y² + 1 = m p` (module 64), a greatest common right divisor `g` of `p` and `1 + x i + y j` has
norm `p`; its doubled coordinates make `4p` a sum of four squares, and halving twice gives `p`. -/
theorem rep4_prime_hur {p : Nat} (hp : IsPrime p) : Four.Rep4 p := by
  obtain ⟨h, hh⟩ := even_or_odd p
  cases hh with
  | inl he =>
    have h1 : h = 1 := (hp.2 2 h he.symm).elim (fun e => absurd (Nat.succ.inj e) (fun h => Nat.noConfusion h)) id
    rw [he, h1]; exact Four.rep4_two
  | inr ho =>
    have h1 : 1 ≤ h := by
      cases h with
      | zero => rw [ho] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
      | succ h' => exact Nat.le_add_left 1 h'
    obtain ⟨m, x, y, _, _, hxy⟩ := Four.sum_sq_add_one hp ho h1
    have hAA : HEqv (mul (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0)) (conj (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0))))
        (mul (ofZ (zofNat p)) (ofZ (zofNat m))) :=
      heqv_trans (mul_conj_self _) (heqv_trans (ofZ_congr (isometric_trans (normZ_alpha _ _)
        (isometric_trans (zadd_congr (isometric_trans (zadd_congr (zofNat_mul x x) (zofNat_mul y y)) (zofNat_add _ _)) (isometric_refl _))
          (isometric_trans (zofNat_add _ _) (isometric_trans (isometric_of_eq (congrArg (fun n => zofNat n false) hxy)
            (congrArg (fun n => zofNat n true) hxy)) (isometric_symm (zofNat_mul p m)))))))
        (ofZ_zmul _ _))
    obtain ⟨g, l, m', hg, ⟨hd, hPh⟩, ⟨hd', hAh⟩⟩ :=
      gcd_right (nrm (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0))) (ofZ (zofNat p)) (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0)) (Nat.le_refl _)
    have hnP : nrm (ofZ (zofNat p)) = p * p :=
      (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (normZ_eqv _)) (isometric_trans (normZ_ofZ _) (zofNat_mul p p)))
    have hnorm : nrm g * nrm hd = p * p :=
      (Nat.mul_comm _ _).trans ((nrm_mul hd g).symm.trans ((nrm_congr hPh).symm.trans hnP))
    have hA2 : Isometric (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0)).a (zofNat 2) := rfl
    rcases Gauss.divisors_sq hp hnorm with hg1 | hgp | hgpp
    · -- `g` is a unit
      have hu : HEqv (mul (conj g) g) (ofZ (zofNat 1)) := heqv_trans (conj_mul_self g) (ofZ_congr (by
        have := normZ_eqv g; rw [hg1] at this; exact this))
      have chain := heqv_trans (heqv_symm (one_mul (conj (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0)))))
        (heqv_trans (mul_congr (heqv_trans (heqv_symm hu) (mul_congr (heqv_refl _) hg)) (heqv_refl _))
          (heqv_trans (mul_congr (heqv_trans (mul_add _ _ _) (add_congr (heqv_symm (mul_assoc _ _ _)) (heqv_symm (mul_assoc _ _ _)))) (heqv_refl _))
            (heqv_trans (add_mul _ _ _) (add_congr
              (heqv_trans (mul_assoc _ _ _) (heqv_trans (mul_congr (heqv_refl _) (ofZ_mul _ _)) (mul_smul _ _ _)))
              (heqv_trans (mul_assoc _ _ _) (heqv_trans (mul_congr (heqv_refl _) (heqv_trans hAA (ofZ_mul _ _))) (mul_smul _ _ _)))))))
      refine (no_two hp ho _ (isometric_trans (isometric_symm hA2) (isometric_trans chain.1
        (isometric_trans (zadd_congr (smulH_a _ _) (smulH_a _ _))
          (Ring.eqv_of_check zcring (Ring.env zcring [zofNat p, (mul (mul (conj g) l) (conj (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0)))).a,
              (mul (mul (conj g) m') (ofZ (zofNat m))).a])
            (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 2) (Ring.v 0 * (Ring.v 1 + Ring.v 2)) rfl))))).elim
    · -- `g` has norm `p`
      have h4 := four_nrm g
      rw [hgp] at h4
      have ⟨a, b, c, d, hs⟩ := Four.halve (N := 2 * p) ⟨_, _, _, _, h4.symm.trans
        (nat_eq_of_check (nenv [p]) (4 * Ring.v 0) (2 * (2 * Ring.v 0)) rfl rfl rfl)⟩
      have ⟨a', b', c', d', hs'⟩ := Four.halve (N := p) ⟨a, b, c, d, hs⟩
      exact Four.rep4_of_nat hs'
    · -- `g` is `p` times a unit
      have hp0 := prime_pos hp
      have hd1 : nrm hd = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp0 hp0)
        ((congrArg (· * nrm hd) hgpp).symm.trans (hnorm.trans (Nat.mul_one _).symm))
      have hu : HEqv (mul (conj hd) hd) (ofZ (zofNat 1)) := heqv_trans (conj_mul_self hd) (ofZ_congr (by
        have := normZ_eqv hd; rw [hd1] at this; exact this))
      have hgP : HEqv g (mul (conj hd) (ofZ (zofNat p))) :=
        heqv_trans (heqv_symm (one_mul g)) (heqv_trans (mul_congr (heqv_symm hu) (heqv_refl g))
          (heqv_trans (mul_assoc _ _ _) (mul_congr (heqv_refl _) (heqv_symm hPh))))
      have chain : HEqv (lip (zofNat 1) (zofNat x) (zofNat y) (zofNat 0)) (smulH (zofNat p) (mul hd' (conj hd))) :=
        heqv_trans hAh (heqv_trans (mul_congr (heqv_refl _) (heqv_trans hgP (mul_ofZ _ _))) (mul_smul _ _ _))
      exact (no_two hp ho _ (isometric_trans (isometric_symm hA2) (isometric_trans chain.1 (smulH_a _ _)))).elim

/-- **Lagrange's four-square theorem, through the Hurwitz integers.** -/
theorem four_squares_hur (n : Nat) : ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n :=
  Four.nat_of_rep4 (Four.rep4_of_primes (fun _ hp => rep4_prime_hur hp) n)

end Hur

end Geometry
