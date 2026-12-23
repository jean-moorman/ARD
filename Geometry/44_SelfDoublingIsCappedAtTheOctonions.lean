import Geometry.«43_SelfDoublingIsTheBinaryAppliedToItself»

/-!
# 44 — Self-doubling is capped at the octonions

(Title approved by the author 2026-12-21.)

Concrete facts about the doubling tower of the reals (module 43), computed by the normalizer of
`NumberTheory/Ring.lean` through every level at once. No axioms.

* **Reflection through the tower.** Maps preserving the operations on the nose (`OpsHom`) double
  (`OpsHom.double`) and iterate (`OpsHom.iter`); evaluating ring expressions is such a map
  (`evalHom`), so evaluation commutes with the doubled operations at every level
  (`evalCD_mul`, …). A componentwise check (`checkCD`) proves equalities at every level
  (`eqv_of_checkCD`).
* **Levels 1 and 2 are the complex numbers and the quaternions** of modules 38 and 39: the maps
  `toCpx`, `toQuat` are bijective (`toCpx_ofCpx`, `ofCpx_toCpx`, `toQuat_ofQuat`,
  `ofQuat_toQuat`), reflect and preserve equality, and preserve `1`, sums and products
  (`toCpx_mul`, `toQuat_mul`).
* **Level 3 (octonions): the sum of squares is multiplicative** (`Real.oct_nsq_mul`, the
  eight-square identity), so a product of two elements apart from `0` is apart from `0`
  (`Real.oct_pos_nsq_mul`): no zero divisors. Division holds on both sides, with unique solutions
  (`Real.oct_division`), and so does alternativity (`Real.oct_left_alt`, `Real.oct_right_alt`). It is not associative, with an explicit triple
  (`Real.oct_assoc_counterexample`: `(e₁e₂)e₄ = e₇`, `e₁(e₂e₄) = −e₇`).
* **Level 4 (sedenions) has zero divisors**: `(e₁ + e₁₀)(e₄ − e₁₅) = 0` with both factors apart
  from `0` (`Real.sed_zero_divisor`), so its sum of squares is not multiplicative
  (`Real.sed_not_nsq_mul`); nor is it alternative (`Real.sed_not_alt`). That every later level has zero divisors, and
  that the sum of squares is multiplicative exactly up to level 3, is in module 46 (`Real.zero_div_up`,
  `Real.nsqMul_iff`).
-/

namespace Geometry

open NumberTheory

universe u

/-! ## Maps preserving the operations -/

/-- A map preserving the operations, as equalities. -/
structure OpsHom {α β : Type u} (O : Ops α) (P : Ops β) where
  f : α → β
  map_zero : f O.zero = P.zero
  map_one : f O.one = P.one
  map_add : ∀ a b, f (O.add a b) = P.add (f a) (f b)
  map_mul : ∀ a b, f (O.mul a b) = P.mul (f a) (f b)
  map_neg : ∀ a, f (O.neg a) = P.neg (f a)
  map_conj : ∀ a, f (O.conj a) = P.conj (f a)

namespace OpsHom

variable {α β : Type u} {O : Ops α} {P : Ops β}

/-- A map preserving the operations, applied to both coordinates, preserves the doubled ones. -/
def double (h : OpsHom O P) : OpsHom O.double P.double where
  f x := (h.f x.1, h.f x.2)
  map_zero := by
    show (h.f O.zero, h.f O.zero) = (P.zero, P.zero)
    rw [h.map_zero]
  map_one := by
    show (h.f O.one, h.f O.zero) = (P.one, P.zero)
    rw [h.map_one, h.map_zero]
  map_add a b := by
    show (h.f (O.add a.1 b.1), h.f (O.add a.2 b.2)) =
      (P.add (h.f a.1) (h.f b.1), P.add (h.f a.2) (h.f b.2))
    rw [h.map_add, h.map_add]
  map_neg a := by
    show (h.f (O.neg a.1), h.f (O.neg a.2)) = (P.neg (h.f a.1), P.neg (h.f a.2))
    rw [h.map_neg, h.map_neg]
  map_conj a := by
    show (h.f (O.conj a.1), h.f (O.neg a.2)) = (P.conj (h.f a.1), P.neg (h.f a.2))
    rw [h.map_conj, h.map_neg]
  map_mul a b := by
    show (h.f (O.add (O.mul a.1 b.1) (O.neg (O.mul (O.conj b.2) a.2))),
          h.f (O.add (O.mul b.2 a.1) (O.mul a.2 (O.conj b.1)))) =
         (P.add (P.mul (h.f a.1) (h.f b.1)) (P.neg (P.mul (P.conj (h.f b.2)) (h.f a.2))),
          P.add (P.mul (h.f b.2) (h.f a.1)) (P.mul (h.f a.2) (P.conj (h.f b.1))))
    rw [h.map_add, h.map_add, h.map_neg, h.map_mul, h.map_mul, h.map_mul, h.map_mul,
      h.map_conj, h.map_conj]

/-- A map preserving the operations, at every level of the doubling tower. -/
def iter (h : OpsHom O P) : (n : Nat) → OpsHom (O.iter n) (P.iter n)
  | 0 => h
  | n + 1 => (iter h n).double

end OpsHom

/-! ## Evaluating expressions through the tower -/

/-- Ring expressions with the identity as conjugation. -/
def exprOps : Ops Ring.Expr where
  zero := Ring.Expr.zero
  one := Ring.Expr.one
  add := Ring.Expr.add
  mul := Ring.Expr.mul
  neg := Ring.Expr.neg
  conj e := e

/-- Evaluating expressions in the reals preserves the operations. -/
def evalHom (ρ : Nat → Real) : OpsHom exprOps Real.star.toOps where
  f := Ring.eval Real.cring ρ
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl
  map_conj _ := rfl

/-- The operations of level `n` of the reals' tower are the reals' operations doubled `n`
times. -/
theorem Real.cd_toOps : (n : Nat) → (Real.cd n).toOps = Real.star.toOps.iter n
  | 0 => rfl
  | n + 1 => by
    show (Real.cd n).toOps.double = (Real.star.toOps.iter n).double
    rw [Real.cd_toOps n]

/-- Expressions at level `n`, evaluated componentwise. -/
def evalCD (ρ : Nat → Real) (n : Nat) : CD Ring.Expr n → CD Real n := ((evalHom ρ).iter n).f

theorem evalCD_zero (ρ : Nat → Real) (n : Nat) :
    evalCD ρ n (exprOps.iter n).zero = (Real.cd n).zero := by
  rw [Real.cd_toOps n]; exact ((evalHom ρ).iter n).map_zero

theorem evalCD_one (ρ : Nat → Real) (n : Nat) :
    evalCD ρ n (exprOps.iter n).one = (Real.cd n).one := by
  rw [Real.cd_toOps n]; exact ((evalHom ρ).iter n).map_one

theorem evalCD_add (ρ : Nat → Real) (n : Nat) (X Y : CD Ring.Expr n) :
    evalCD ρ n ((exprOps.iter n).add X Y) = (Real.cd n).add (evalCD ρ n X) (evalCD ρ n Y) := by
  rw [Real.cd_toOps n]; exact ((evalHom ρ).iter n).map_add X Y

theorem evalCD_mul (ρ : Nat → Real) (n : Nat) (X Y : CD Ring.Expr n) :
    evalCD ρ n ((exprOps.iter n).mul X Y) = (Real.cd n).mul (evalCD ρ n X) (evalCD ρ n Y) := by
  rw [Real.cd_toOps n]; exact ((evalHom ρ).iter n).map_mul X Y

theorem evalCD_neg (ρ : Nat → Real) (n : Nat) (X : CD Ring.Expr n) :
    evalCD ρ n ((exprOps.iter n).neg X) = (Real.cd n).neg (evalCD ρ n X) := by
  rw [Real.cd_toOps n]; exact ((evalHom ρ).iter n).map_neg X

theorem evalCD_conj (ρ : Nat → Real) (n : Nat) (X : CD Ring.Expr n) :
    evalCD ρ n ((exprOps.iter n).conj X) = (Real.cd n).conj (evalCD ρ n X) := by
  rw [Real.cd_toOps n]; exact ((evalHom ρ).iter n).map_conj X

/-- Componentwise check of an identity at level `n`. -/
def checkCD : (n : Nat) → CD Ring.Expr n → CD Ring.Expr n → Bool
  | 0, X, Y => Ring.check X Y
  | n + 1, X, Y => checkCD n X.1 Y.1 && checkCD n X.2 Y.2

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

/-- A successful check proves an equality at level `n`, under every assignment. -/
theorem eqv_of_checkCD (ρ : Nat → Real) :
    (n : Nat) → (X Y : CD Ring.Expr n) → checkCD n X Y = true →
      (Real.cd n).eqv (evalCD ρ n X) (evalCD ρ n Y)
  | 0, X, Y, h => Ring.eqv_of_check Real.cring ρ X Y h
  | n + 1, X, Y, h =>
    ⟨eqv_of_checkCD ρ n X.1 Y.1 (bool_and_left h), eqv_of_checkCD ρ n X.2 Y.2 (bool_and_right h)⟩

/-- The element of level `n` with components `g 0, g 1, …`. -/
def ofFn : (n : Nat) → (Nat → Ring.Expr) → CD Ring.Expr n
  | 0, g => g 0
  | n + 1, g => (ofFn n g, ofFn n (fun k => g (k + 2 ^ n)))

/-- The `i`-th unit at level `n`, as an expression. -/
def unitE (n i : Nat) : CD Ring.Expr n :=
  ofFn n (fun k => bif Nat.beq k i then Ring.Expr.one else Ring.Expr.zero)

/-- Variables `s, s + 1, …` as the components at level `n`. -/
def varsE (n s : Nat) : CD Ring.Expr n := ofFn n (fun k => Ring.v (s + k))

/-! ## The sum of squares -/

namespace Real

open NumberTheory.Real

/-- The `i`-th unit at level `n` (components `0` and `1`). -/
def unit (n i : Nat) : CD Real n := evalCD (fun _ => zero) n (unitE n i)

/-- The sum of the squares of the components. -/
def nsq : (n : Nat) → CD Real n → Real
  | 0, x => mul x x
  | n + 1, x => add (nsq n x.1) (nsq n x.2)

theorem nsq_congr : (n : Nat) → {x y : CD Real n} → (cd n).eqv x y → Eqv (nsq n x) (nsq n y)
  | 0, _, _, h => mul_congr h h
  | n + 1, _, _, h => add_congr (nsq_congr n h.1) (nsq_congr n h.2)

theorem nsq_zero : (n : Nat) → Eqv (nsq n (cd n).zero) zero
  | 0 => Ring.CRing.mul_zero Real.cring zero
  | n + 1 => eqv_trans (add_congr (nsq_zero n) (nsq_zero n)) (add_zero zero)

end Real

/-- The sum of squares, as an expression. -/
def nsqE : (n : Nat) → CD Ring.Expr n → Ring.Expr
  | 0, X => Ring.Expr.mul X X
  | n + 1, X => Ring.Expr.add (nsqE n X.1) (nsqE n X.2)

theorem eval_nsqE (ρ : Nat → Real) :
    (n : Nat) → (X : CD Ring.Expr n) → Ring.eval Real.cring ρ (nsqE n X) = Real.nsq n (evalCD ρ n X)
  | 0, _ => rfl
  | n + 1, X => by
    show NumberTheory.Real.add (Ring.eval Real.cring ρ (nsqE n X.1))
        (Ring.eval Real.cring ρ (nsqE n X.2)) =
      NumberTheory.Real.add (Real.nsq n (evalCD ρ n X.1)) (Real.nsq n (evalCD ρ n X.2))
    rw [eval_nsqE ρ n X.1, eval_nsqE ρ n X.2]

theorem eval_mul (ρ : Nat → Real) (a b : Ring.Expr) :
    Ring.eval Real.cring ρ (Ring.Expr.mul a b) =
      NumberTheory.Real.mul (Ring.eval Real.cring ρ a) (Ring.eval Real.cring ρ b) := rfl

namespace Real

open NumberTheory.Real

/-! ## Level 3: the octonions have no zero divisors -/

/-- The components of two octonions, as variables `0`–`15`. -/
def octEnv (x y : CD Real 3) : Nat → Real :=
  Ring.env Real.cring [x.1.1.1, x.1.1.2, x.1.2.1, x.1.2.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2,
    y.1.1.1, y.1.1.2, y.1.2.1, y.1.2.2, y.2.1.1, y.2.1.2, y.2.2.1, y.2.2.2]

set_option maxRecDepth 100000 in
/-- The eight-square identity: the sum of squares of a product of octonions is the product of
the sums of squares. -/
theorem oct_nsq_mul (x y : CD Real 3) :
    Eqv (nsq 3 ((cd 3).mul x y)) (mul (nsq 3 x) (nsq 3 y)) := by
  have h := Ring.eqv_of_check Real.cring (octEnv x y)
    (nsqE 3 ((exprOps.iter 3).mul (varsE 3 0) (varsE 3 8)))
    (Ring.Expr.mul (nsqE 3 (varsE 3 0)) (nsqE 3 (varsE 3 8))) rfl
  rw [eval_mul, eval_nsqE, eval_nsqE, eval_nsqE, evalCD_mul] at h
  exact h

/-- No zero divisors: the product of two octonions apart from `0` is apart from `0`. -/
theorem oct_pos_nsq_mul {x y : CD Real 3} (hx : Pos (nsq 3 x)) (hy : Pos (nsq 3 y)) :
    Pos (nsq 3 ((cd 3).mul x y)) :=
  pos_congr (eqv_symm (oct_nsq_mul x y)) (pos_mul hx hy)

/-! ### Division and alternativity -/

/-- Multiplying every component by a scalar, as an expression. -/
def smulE : (n : Nat) → Ring.Expr → CD Ring.Expr n → CD Ring.Expr n
  | 0, s, x => Ring.Expr.mul s x
  | n+1, s, x => (smulE n s x.1, smulE n s x.2)

/-- Multiplying every component by a real. -/
def smul : (n : Nat) → Real → CD Real n → CD Real n
  | 0, s, x => Real.mul s x
  | n+1, s, x => (smul n s x.1, smul n s x.2)
set_option maxRecDepth 100000 in
/-- `x̄ (x y) = |x|² y`. -/
theorem oct_conj_mul_mul (x y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul ((cd 3).conj x) ((cd 3).mul x y)) (smul 3 (nsq 3 x) y) := by
  have h := eqv_of_checkCD (octEnv x y) 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).conj (varsE 3 0)) ((exprOps.iter 3).mul (varsE 3 0) (varsE 3 8)))
    (smulE 3 (nsqE 3 (varsE 3 0)) (varsE 3 8)) rfl
  rw [evalCD_mul, evalCD_conj, evalCD_mul] at h
  exact h

set_option maxRecDepth 100000 in
/-- `x (x̄ y) = |x|² y`. -/
theorem oct_mul_conj_mul (x y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul x ((cd 3).mul ((cd 3).conj x) y)) (smul 3 (nsq 3 x) y) := by
  have h := eqv_of_checkCD (octEnv x y) 3
    ((exprOps.iter 3).mul (varsE 3 0) ((exprOps.iter 3).mul ((exprOps.iter 3).conj (varsE 3 0)) (varsE 3 8)))
    (smulE 3 (nsqE 3 (varsE 3 0)) (varsE 3 8)) rfl
  rw [evalCD_mul, evalCD_mul, evalCD_conj] at h
  exact h

set_option maxRecDepth 100000 in
/-- **Left alternativity**: `(x x) y = x (x y)`. -/
theorem oct_left_alt (x y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul x x) y) ((cd 3).mul x ((cd 3).mul x y)) := by
  have h := eqv_of_checkCD (octEnv x y) 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).mul (varsE 3 0) (varsE 3 0)) (varsE 3 8))
    ((exprOps.iter 3).mul (varsE 3 0) ((exprOps.iter 3).mul (varsE 3 0) (varsE 3 8))) rfl
  rw [evalCD_mul, evalCD_mul, evalCD_mul, evalCD_mul] at h
  exact h

set_option maxRecDepth 100000 in
/-- `(y x̄) x = |x|² y`. -/
theorem oct_mul_conj (x y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul y ((cd 3).conj x)) x) (smul 3 (nsq 3 x) y) := by
  have h := eqv_of_checkCD (octEnv x y) 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).mul (varsE 3 8) ((exprOps.iter 3).conj (varsE 3 0))) (varsE 3 0))
    (smulE 3 (nsqE 3 (varsE 3 0)) (varsE 3 8)) rfl
  rw [evalCD_mul, evalCD_mul, evalCD_conj] at h
  exact h

set_option maxRecDepth 100000 in
/-- `(y x) x̄ = |x|² y`. -/
theorem oct_mul_conj' (x y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul y x) ((cd 3).conj x)) (smul 3 (nsq 3 x) y) := by
  have h := eqv_of_checkCD (octEnv x y) 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).mul (varsE 3 8) (varsE 3 0)) ((exprOps.iter 3).conj (varsE 3 0)))
    (smulE 3 (nsqE 3 (varsE 3 0)) (varsE 3 8)) rfl
  rw [evalCD_mul, evalCD_mul, evalCD_conj] at h
  exact h

set_option maxRecDepth 100000 in
/-- **Right alternativity**: `(y x) x = y (x x)`. -/
theorem oct_right_alt (x y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul y x) x) ((cd 3).mul y ((cd 3).mul x x)) := by
  have h := eqv_of_checkCD (octEnv x y) 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).mul (varsE 3 8) (varsE 3 0)) (varsE 3 0))
    ((exprOps.iter 3).mul (varsE 3 8) ((exprOps.iter 3).mul (varsE 3 0) (varsE 3 0))) rfl
  rw [evalCD_mul, evalCD_mul, evalCD_mul, evalCD_mul] at h
  exact h

theorem smul_congr : (n : Nat) → {s s' : Real} → {x y : CD Real n} → Eqv s s' → (cd n).eqv x y →
    (cd n).eqv (smul n s x) (smul n s' y)
  | 0, _, _, _, _, hs, h => mul_congr hs h
  | n + 1, _, _, _, _, hs, h => ⟨smul_congr n hs h.1, smul_congr n hs h.2⟩

theorem smul_smul : (n : Nat) → (s t : Real) → (x : CD Real n) → (cd n).eqv (smul n s (smul n t x)) (smul n (mul s t) x)
  | 0, s, t, x => eqv_symm (mul_assoc s t x)
  | n + 1, s, t, x => ⟨smul_smul n s t x.1, smul_smul n s t x.2⟩

theorem one_smul : (n : Nat) → (x : CD Real n) → (cd n).eqv (smul n one x) x
  | 0, x => Ring.CRing.one_mul Real.cring x
  | n + 1, x => ⟨one_smul n x.1, one_smul n x.2⟩

/-- Dividing by `|a|²`: with `|a|² c = 1`, `c (|a|² x) = x`. -/
theorem unsmul {a c : Real} (h : Eqv (mul a c) one) (x : CD Real 3) : (cd 3).eqv (smul 3 c (smul 3 a x)) x :=
  (cd 3).trans (smul_smul 3 c a x) ((cd 3).trans (smul_congr 3 (eqv_trans (mul_comm c a) h) ((cd 3).refl x)) (one_smul 3 x))

/-- **Division in the octonions**: for `a` with `|a|² > 0` and every `b`, each of `a y = b` and `y a = b` has a
solution, and only one. -/
theorem oct_division {a : CD Real 3} (ha : Pos (nsq 3 a)) (b : CD Real 3) :
    (∃ y, (cd 3).eqv ((cd 3).mul a y) b ∧ ∀ z, (cd 3).eqv ((cd 3).mul a z) b → (cd 3).eqv z y) ∧
    (∃ y, (cd 3).eqv ((cd 3).mul y a) b ∧ ∀ z, (cd 3).eqv ((cd 3).mul z a) b → (cd 3).eqv z y) := by
  obtain ⟨c, hc⟩ := exists_inv_of_apart_zero (Or.inr ((pos_iff_lt _).1 ha))
  -- `b = |a|² (c b)`
  have hb : (cd 3).eqv (smul 3 (nsq 3 a) (smul 3 c b)) b :=
    (cd 3).trans (smul_smul 3 _ c b) ((cd 3).trans (smul_congr 3 hc ((cd 3).refl b)) (one_smul 3 b))
  refine ⟨⟨(cd 3).mul ((cd 3).conj a) (smul 3 c b), (cd 3).trans (oct_mul_conj_mul a _) hb, fun z hz => ?_⟩,
    ⟨(cd 3).mul (smul 3 c b) ((cd 3).conj a), (cd 3).trans (oct_mul_conj a _) hb, fun z hz => ?_⟩⟩
  · -- `|a|² z = ā (a z) = ā b = ā (|a|² (c b)) = ā (a (ā (c b))) = |a|² (ā (c b))`
    have e : (cd 3).eqv (smul 3 (nsq 3 a) z) (smul 3 (nsq 3 a) ((cd 3).mul ((cd 3).conj a) (smul 3 c b))) :=
      (cd 3).trans ((cd 3).symm (oct_conj_mul_mul a z)) ((cd 3).trans ((cd 3).mul_congr ((cd 3).refl _)
        ((cd 3).trans hz ((cd 3).symm ((cd 3).trans (oct_mul_conj_mul a _) hb)))) (oct_conj_mul_mul a _))
    exact (cd 3).trans ((cd 3).symm (unsmul hc z)) ((cd 3).trans (smul_congr 3 (eqv_refl c) e) (unsmul hc _))
  · have e : (cd 3).eqv (smul 3 (nsq 3 a) z) (smul 3 (nsq 3 a) ((cd 3).mul (smul 3 c b) ((cd 3).conj a))) :=
      (cd 3).trans ((cd 3).symm (oct_mul_conj' a z)) ((cd 3).trans ((cd 3).mul_congr
        ((cd 3).trans hz ((cd 3).symm ((cd 3).trans (oct_mul_conj a _) hb))) ((cd 3).refl _)) (oct_mul_conj' a _))
    exact (cd 3).trans ((cd 3).symm (unsmul hc z)) ((cd 3).trans (smul_congr 3 (eqv_refl c) e) (unsmul hc _))

/-- An explicit non-associative triple: `(e₁e₂)e₄ = e₇` and `e₁(e₂e₄) = −e₇`. -/
theorem oct_assoc_counterexample :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 4)) (unit 3 7) ∧
    (cd 3).eqv ((cd 3).mul (unit 3 1) ((cd 3).mul (unit 3 2) (unit 3 4)))
      ((cd 3).neg (unit 3 7)) ∧
    ¬ (cd 3).eqv (unit 3 7) ((cd 3).neg (unit 3 7)) := by
  have h1 := eqv_of_checkCD (fun _ => zero) 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).mul (unitE 3 1) (unitE 3 2)) (unitE 3 4))
    (unitE 3 7) rfl
  have h2 := eqv_of_checkCD (fun _ => zero) 3
    ((exprOps.iter 3).mul (unitE 3 1) ((exprOps.iter 3).mul (unitE 3 2) (unitE 3 4)))
    ((exprOps.iter 3).neg (unitE 3 7)) rfl
  rw [evalCD_mul, evalCD_mul] at h1
  rw [evalCD_mul, evalCD_mul, evalCD_neg] at h2
  exact ⟨h1, h2, fun h => one_not_eqv_neg_one h.2.2.2⟩

/-! ## Level 4: the sedenions have zero divisors -/

/-- `(e₁ + e₁₀)(e₄ − e₁₅) = 0`, and both factors are apart from `0` (sum of squares `1 + 1`, computed in the proof). -/
theorem sed_zero_divisor :
    (cd 4).eqv ((cd 4).mul ((cd 4).add (unit 4 1) (unit 4 10))
        ((cd 4).add (unit 4 4) ((cd 4).neg (unit 4 15)))) (cd 4).zero ∧
    Pos (nsq 4 ((cd 4).add (unit 4 1) (unit 4 10))) ∧
    Pos (nsq 4 ((cd 4).add (unit 4 4) ((cd 4).neg (unit 4 15)))) := by
  have h := eqv_of_checkCD (fun _ => zero) 4
    ((exprOps.iter 4).mul ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10))
      ((exprOps.iter 4).add (unitE 4 4) ((exprOps.iter 4).neg (unitE 4 15))))
    (exprOps.iter 4).zero rfl
  rw [evalCD_mul, evalCD_add, evalCD_add, evalCD_neg, evalCD_zero] at h
  have hx := Ring.eqv_of_check Real.cring (fun _ => zero)
    (nsqE 4 ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10)))
    (Ring.Expr.add Ring.Expr.one Ring.Expr.one) rfl
  have hy := Ring.eqv_of_check Real.cring (fun _ => zero)
    (nsqE 4 ((exprOps.iter 4).add (unitE 4 4) ((exprOps.iter 4).neg (unitE 4 15))))
    (Ring.Expr.add Ring.Expr.one Ring.Expr.one) rfl
  rw [eval_nsqE, evalCD_add] at hx
  rw [eval_nsqE, evalCD_add, evalCD_neg] at hy
  exact ⟨h, pos_congr (eqv_symm hx) (pos_add pos_one pos_one),
    pos_congr (eqv_symm hy) (pos_add pos_one pos_one)⟩

/-- At level 4 the sum of squares is not multiplicative. -/
theorem sed_not_nsq_mul :
    ¬ ∀ x y : CD Real 4, Eqv (nsq 4 ((cd 4).mul x y)) (mul (nsq 4 x) (nsq 4 y)) := fun h =>
  let ⟨h0, hx, hy⟩ := sed_zero_divisor
  not_pos_zero (pos_congr (eqv_trans (eqv_symm (h _ _)) (eqv_trans (nsq_congr 4 h0) (nsq_zero 4)))
    (pos_mul hx hy))

/-- For `x = e₁ + e₁₀` and `y = e₄ − e₁₅` at level 4: `x (x y) = 0`, while `(x x) y` is not `0` (it is `−2 y`). -/
theorem sed_alt_witness :
    (cd 4).eqv ((cd 4).mul ((cd 4).add (unit 4 1) (unit 4 10)) ((cd 4).mul ((cd 4).add (unit 4 1) (unit 4 10))
      ((cd 4).add (unit 4 4) ((cd 4).neg (unit 4 15))))) (cd 4).zero ∧
    ¬ (cd 4).eqv ((cd 4).mul ((cd 4).mul ((cd 4).add (unit 4 1) (unit 4 10)) ((cd 4).add (unit 4 1) (unit 4 10)))
      ((cd 4).add (unit 4 4) ((cd 4).neg (unit 4 15)))) (cd 4).zero := by
  have h0 := eqv_of_checkCD (fun _ => zero) 4
    ((exprOps.iter 4).mul ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10))
      ((exprOps.iter 4).mul ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10))
        ((exprOps.iter 4).add (unitE 4 4) ((exprOps.iter 4).neg (unitE 4 15)))))
    (exprOps.iter 4).zero rfl
  have h1 := eqv_of_checkCD (fun _ => zero) 4
    ((exprOps.iter 4).mul ((exprOps.iter 4).mul ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10))
      ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10)))
        ((exprOps.iter 4).add (unitE 4 4) ((exprOps.iter 4).neg (unitE 4 15))))
    ((exprOps.iter 4).add ((exprOps.iter 4).neg ((exprOps.iter 4).add (unitE 4 4) (unitE 4 4)))
      ((exprOps.iter 4).add (unitE 4 15) (unitE 4 15))) rfl
  rw [evalCD_mul, evalCD_mul, evalCD_add, evalCD_add, evalCD_neg, evalCD_zero] at h0
  rw [evalCD_mul, evalCD_mul, evalCD_add, evalCD_add, evalCD_neg] at h1
  refine ⟨h0, fun h => ?_⟩
  -- the component of `e₄`: `−2 = 0`
  have t4 := ((cd 4).trans ((cd 4).symm h1) h).1.2.1.1
  have e2 : Eqv (add one one) zero := eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + 1) (-(-(1 + 1) + (0 + 0))) rfl)
    (eqv_trans (neg_congr t4) (Ring.CRing.neg_zero Real.cring))
  exact not_pos_zero (pos_congr e2 (pos_add pos_one pos_one))

/-- **Level 4 is not alternative**: the left law `(x x) y = x (x y)` fails. -/
theorem sed_not_alt : ¬ ∀ x y : CD Real 4,
    (cd 4).eqv ((cd 4).mul ((cd 4).mul x x) y) ((cd 4).mul x ((cd 4).mul x y)) := fun h =>
  sed_alt_witness.2 ((cd 4).trans (h _ _) sed_alt_witness.1)

/-- The right law `(y x) x = y (x x)` fails too, by conjugation. -/
theorem sed_not_right_alt : ¬ ∀ x y : CD Real 4, (cd 4).eqv ((cd 4).mul ((cd 4).mul y x) x) ((cd 4).mul y ((cd 4).mul x x)) := fun h =>
  sed_not_alt fun x y => by
    have K := h ((cd 4).conj x) ((cd 4).conj y)
    let S := cd 4
    have a : S.eqv (S.conj (S.mul (S.mul (S.conj y) (S.conj x)) (S.conj x))) (S.mul x (S.mul x y)) :=
      S.trans (S.conj_mul _ _) (S.mul_congr (S.conj_conj _) (S.trans (S.conj_mul _ _) (S.mul_congr (S.conj_conj _) (S.conj_conj _))))
    have b : S.eqv (S.conj (S.mul (S.conj y) (S.mul (S.conj x) (S.conj x)))) (S.mul (S.mul x x) y) :=
      S.trans (S.conj_mul _ _) (S.mul_congr (S.trans (S.conj_mul _ _) (S.mul_congr (S.conj_conj _) (S.conj_conj _))) (S.conj_conj _))
    exact S.trans (S.symm b) (S.trans (S.symm (S.conj_congr K)) a)

/-- **Level 4 has no division with unique solutions**: some `x` with positive sum of squares has `x y = x z` for different
`y` and `z`. -/
theorem sed_not_cancel : ∃ x y z : CD Real 4, Pos (nsq 4 x) ∧
    (cd 4).eqv ((cd 4).mul x y) ((cd 4).mul x z) ∧ ¬ (cd 4).eqv y z :=
  let ⟨h, hx, hy⟩ := sed_zero_divisor
  ⟨_, _, (cd 4).zero, hx, (cd 4).trans h ((cd 4).symm ((cd 4).mul_zero _)),
   fun e => not_pos_zero (pos_congr (eqv_trans (nsq_congr 4 e) (nsq_zero 4)) hy)⟩

/-! ## Levels 1 and 2 are the complex numbers and the quaternions -/

/-- Level 1 as complex numbers (module 38). -/
def toCpx (x : CD Real 1) : Cpx := ⟨x.1, x.2⟩

/-- Complex numbers at level 1. -/
def ofCpx (z : Cpx) : CD Real 1 := (z.re, z.im)

theorem toCpx_ofCpx (z : Cpx) : toCpx (ofCpx z) = z := rfl
theorem ofCpx_toCpx (x : CD Real 1) : ofCpx (toCpx x) = x := rfl

theorem toCpx_eqv_iff (x y : CD Real 1) : Cpx.Eqv (toCpx x) (toCpx y) ↔ (cd 1).eqv x y := Iff.rfl

theorem toCpx_one : toCpx (cd 1).one = Cpx.one := rfl

theorem toCpx_add (x y : CD Real 1) : Cpx.Eqv (toCpx ((cd 1).add x y)) (Cpx.add (toCpx x) (toCpx y)) :=
  Cpx.eqv_refl _

theorem toCpx_mul (x y : CD Real 1) :
    Cpx.Eqv (toCpx ((cd 1).mul x y)) (Cpx.mul (toCpx x) (toCpx y)) := by
  open Ring in
  exact ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.1, x.2, y.1, y.2])
      (v 0 * v 2 + -(v 3 * v 1)) (v 0 * v 2 + -(v 1 * v 3)) rfl,
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.1, x.2, y.1, y.2])
      (v 3 * v 0 + v 1 * v 2) (v 0 * v 3 + v 1 * v 2) rfl⟩

/-- Level 2 as quaternions `a + b i + c j + d k` (module 39). -/
def toQuat (x : CD Real 2) : Quat := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩

/-- Quaternions at level 2. -/
def ofQuat (q : Quat) : CD Real 2 := ((q.a, q.b), (q.c, q.d))

theorem toQuat_ofQuat (q : Quat) : toQuat (ofQuat q) = q := rfl
theorem ofQuat_toQuat (x : CD Real 2) : ofQuat (toQuat x) = x := rfl

theorem toQuat_eqv_iff (x y : CD Real 2) :
    Quat.Eqv (toQuat x) (toQuat y) ↔ (cd 2).eqv x y :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

theorem toQuat_one : toQuat (cd 2).one = Quat.one := rfl

theorem toQuat_add (x y : CD Real 2) :
    Quat.Eqv (toQuat ((cd 2).add x y)) (Quat.add (toQuat x) (toQuat y)) :=
  Quat.eqv_refl _

/-- Quadruples of expressions from level-2 expressions. -/
def toQuatE (X : CD Ring.Expr 2) : Quad Ring.Expr := ⟨X.1.1, X.1.2, X.2.1, X.2.2⟩

/-- The doubled product at level 2 is Hamilton's product. -/
theorem toQuat_mul (x y : CD Real 2) :
    Quat.Eqv (toQuat ((cd 2).mul x y)) (Quat.mul (toQuat x) (toQuat y)) := by
  let ρ := Ring.env Real.cring [x.1.1, x.1.2, x.2.1, x.2.2, y.1.1, y.1.2, y.2.1, y.2.2]
  have h := Quat.eqv_of_check ρ
    (toQuatE ((exprOps.iter 2).mul (varsE 2 0) (varsE 2 4)))
    (Quat.mulE (toQuatE (varsE 2 0)) (toQuatE (varsE 2 4))) rfl rfl rfl rfl
  have e : Quat.evalQ ρ (toQuatE ((exprOps.iter 2).mul (varsE 2 0) (varsE 2 4))) =
      toQuat (evalCD ρ 2 ((exprOps.iter 2).mul (varsE 2 0) (varsE 2 4))) := rfl
  rw [e, evalCD_mul] at h
  exact h

end Real

end Geometry
