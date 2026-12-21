import NumberTheory.RealOrder

/-!
# 40 — Radial halving of every base is the dyadic exponential

(Title proposed, to be approved by the author.)

Module 37 addressed the tower points `k/2ⁿ` with natural `k` for the base `φ²`. Here the base is
any real `b ≥ 1` and the numerators are integers. No axioms.

* **The tower of a base** (`Real.tower`): `t₀ = b`, `tₙ₊₁ = √tₙ`. Each level is at least `1`,
  squares to the last (`Real.tower_succ_mul_self`), and for `b > 1` is greater than `1`
  (`Real.one_lt_tower`). For `b = φ²` it is the radial tower of module 36 (`Real.tower_phi_sq`).
* **The inverse of the base** is computed from the bound `½` on its terms (`Real.invOfOneLe`), and
  the tower of `1/b` is the inverse of the tower of `b`, level by level
  (`Real.tower_mul_tower_inv`), because `√c √b = √(c b) = √1`.
* **The dyadic exponential** (`Real.dexp b k n`): the integer `k = k₊ − k₋` (module 20) at level
  `n` goes to `tₙ^{k₊} · (1/tₙ)^{k₋}`. It respects equality of integers (`Real.dexp_congr`), is
  compatible with refining the tower (`Real.dexp_refine`: `2k/2ⁿ⁺¹` and `k/2ⁿ` have the same
  value), turns sums into products (`Real.dexp_add`), sends `0` to `1` and `1` to `b`, is
  positive (`Real.dexp_pos`), and for `b > 1` is strictly increasing in the numerator
  (`Real.dexp_lt_dexp`).
* **Means to means:** if `m + m = k + l`, the value at `m/2ⁿ` is a geometric mean of the values at
  `k/2ⁿ` and `l/2ⁿ` (`Real.mid_dexp`).
* **The normalization `b = φ²`** gives module 37's scale addressing on natural numerators
  (`Real.dexp_phi_sq`).
-/

namespace NumberTheory

open Potentiality Distinction

namespace Real

open SFrac

/-! ## Positivity of factors and computed inverses -/

/-- If `a b > 0` and `b > 0`, then `a > 0`. -/
theorem pos_of_mul_pos_of_pos {a b : Real} (hab : Pos (mul a b)) (hb : Pos b) : Pos a :=
  let ⟨c, hc⟩ := exists_inv_of_apart_zero (Or.inr ((pos_iff_lt _).1 hab))
  have ha : Apart a zero := apart_zero_of_mul_eqv_one (y := mul b c)
    (eqv_trans (eqv_symm (mul_assoc a b c)) hc)
  ha.elim
    (fun hlt =>
      -- a < 0: (−a) b > 0, and a b + (−a) b = 0
      have hna : Pos (neg a) := pos_congr (Ring.CRing.zero_add cring (neg a)) hlt
      (not_pos_zero (pos_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
          (Ring.v 0 * Ring.v 1 + (-Ring.v 0) * Ring.v 1) 0 rfl)
        (pos_add hab (pos_mul hna hb)))).elim)
    (fun hgt => (pos_iff_lt a).2 hgt)

/-- A real at least `1` has terms at least `½` from index `2` on. -/
theorem half_le_abs_seq_of_one_le {t : Real} (h : Le one t) :
    ∀ m, 2 ≤ m → le (dyadic 1) (abs (t.seq m))
  | 0, h2 => absurd h2 (by exact Nat.not_succ_le_zero 1)
  | 1, h2 => absurd h2 (by exact Nat.not_succ_le_self 1)
  | k + 2, _ =>
    -- (t − 1)_{k+1} = t_{k+2} − 1 ≥ −1/2^{k+1} ≥ −1/2
    have h1 : le (SFrac.neg (dyadic (k + 1))) (SFrac.add (t.seq (k + 2)) (SFrac.neg SFrac.one)) :=
      h (k + 1)
    have h2 : le (SFrac.add SFrac.one (SFrac.neg (dyadic (k + 1)))) (t.seq (k + 2)) :=
      le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [t.seq (k + 2), dyadic (k + 1)])
          (1 + -Ring.v 1) (1 + -Ring.v 1) rfl)
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [t.seq (k + 2)])
          (1 + (Ring.v 0 - 1)) (Ring.v 0) rfl)
        (add_le_add_left SFrac.one h1)
    have h3 : le (SFrac.add SFrac.one (SFrac.neg (dyadic 1)))
        (SFrac.add SFrac.one (SFrac.neg (dyadic (k + 1)))) :=
      add_le_add_left SFrac.one (neg_le_neg (dyadic_anti (Nat.succ_le_succ (Nat.zero_le k))))
    le_trans (le_congr (show SFrac.Eqv (SFrac.add SFrac.one (SFrac.neg (dyadic 1))) (dyadic 1)
        from rfl) (SFrac.eqv_refl _) (le_refl _)) (le_trans h3 (le_trans h2 (le_abs _)))

/-- The inverse of a real at least `1`, computed from the bound `½` on its terms. -/
def invOfOneLe (t : Real) (h : Le one t) : Real := invOfBound t 1 2 (half_le_abs_seq_of_one_le h)

theorem mul_invOfOneLe (t : Real) (h : Le one t) : Eqv (mul t (invOfOneLe t h)) one :=
  mul_invOfBound t 1 2 _

theorem pos_of_one_le {t : Real} (h : Le one t) : Pos t :=
  pos_of_pos_of_le pos_one h

/-- The inverse of a real at least `1` is positive. -/
theorem invOfOneLe_pos {t : Real} (h : Le one t) : Pos (invOfOneLe t h) :=
  pos_of_mul_pos_of_pos
    (pos_congr (eqv_symm (eqv_trans (mul_comm _ _) (mul_invOfOneLe t h))) pos_one)
    (pos_of_one_le h)

/-! ## The tower of a base -/

/-- The tower of `b`: `b, √b, √√b, …`. -/
def tower (b : Real) : Nat → Real
  | 0 => b
  | n + 1 => sqrt (tower b n)

theorem tower_zero (b : Real) : tower b 0 = b := rfl

theorem tower_succ (b : Real) (n : Nat) : tower b (n + 1) = sqrt (tower b n) := rfl

theorem tower_nonneg {b : Real} (hb : NonNeg b) : ∀ n, NonNeg (tower b n)
  | 0 => hb
  | _ + 1 => sqrt_nonneg _

/-- Each level squares to the last. -/
theorem tower_succ_mul_self {b : Real} (hb : NonNeg b) (n : Nat) :
    Eqv (mul (tower b (n + 1)) (tower b (n + 1))) (tower b n) :=
  sqrt_mul_self (tower_nonneg hb n)

/-- For `b ≥ 1`, every level is at least `1`. -/
theorem one_le_tower {b : Real} (hb : Le one b) : ∀ n, Le one (tower b n)
  | 0 => hb
  | n + 1 => one_le_sqrt (one_le_tower hb n)

/-- For `b > 1`, every level is greater than `1`. -/
theorem one_lt_tower {b : Real} (hb : Lt one b) : ∀ n, Lt one (tower b n)
  | 0 => hb
  | n + 1 =>
    -- (t' − 1)(t' + 1) = t − 1 > 0 and t' + 1 > 0
    let t' := tower b (n + 1)
    have hb1 : Le one b := le_of_lt' hb
    have hprod : Pos (mul (add t' (neg one)) (add t' one)) :=
      pos_congr (eqv_trans (add_congr (eqv_symm (tower_succ_mul_self
          (nonNeg_of_le nonNeg_one hb1) n)) (eqv_refl _))
        (Ring.eqv_of_check cring (Ring.env cring [t']) (Ring.v 0 * Ring.v 0 - 1)
          ((Ring.v 0 - 1) * (Ring.v 0 + 1)) rfl))
        (one_lt_tower hb n)
    have hsum : Pos (add t' one) :=
      pos_congr (Ring.CRing.add_comm cring one t')
        (pos_add_nonneg pos_one (tower_nonneg (nonNeg_of_le nonNeg_one hb1) (n + 1)))
    pos_of_mul_pos_of_pos hprod hsum

/-- For the base `φ²` the tower is the radial tower of module 36. -/
theorem tower_phi_sq : ∀ n, tower (mul phi phi) n = radial n
  | 0 => rfl
  | n + 1 => congrArg sqrt (tower_phi_sq n)

/-- The tower of `1/b` is the inverse of the tower of `b`, level by level. -/
theorem tower_mul_tower_inv {b : Real} (hb : Le one b) :
    ∀ n, Eqv (mul (tower b n) (tower (invOfOneLe b hb) n)) one
  | 0 => mul_invOfOneLe b hb
  | n + 1 =>
    eqv_trans (eqv_symm (sqrt_mul (tower_nonneg (nonNeg_of_le nonNeg_one hb) n)
        (tower_nonneg (nonNeg_of_pos (invOfOneLe_pos hb)) n)))
      (eqv_trans (sqrt_congr (tower_mul_tower_inv hb n)) sqrt_one)

/-! ## Powers -/

theorem pow_one_eqv : ∀ k, Eqv (pow one k) one
  | 0 => eqv_refl _
  | k + 1 => eqv_trans (mul_congr (pow_one_eqv k) (eqv_refl one)) (mul_one one)

theorem pow_mul_distrib (x y : Real) : ∀ k, Eqv (pow (mul x y) k) (mul (pow x k) (pow y k))
  | 0 => eqv_symm (mul_one one)
  | k + 1 =>
    eqv_trans (mul_congr (pow_mul_distrib x y k) (eqv_refl _))
      (Ring.eqv_of_check cring (Ring.env cring [pow x k, pow y k, x, y])
        ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3))
        ((Ring.v 0 * Ring.v 2) * (Ring.v 1 * Ring.v 3)) rfl)

theorem pow_pos {x : Real} (hx : Pos x) : ∀ k, Pos (pow x k)
  | 0 => pos_one
  | k + 1 => pos_mul (pow_pos hx k) hx

/-- If `x y = 1`, multiplying `x^a y^{a'}` by `x^m y^m` changes nothing. -/
theorem pow_mul_pow_absorb {x y : Real} (hxy : Eqv (mul x y) one) (a a' m : Nat) :
    Eqv (mul (pow x (a + m)) (pow y (a' + m))) (mul (pow x a) (pow y a')) :=
  eqv_trans (mul_congr (pow_add x a m) (pow_add y a' m))
    (eqv_trans (Ring.eqv_of_check cring
        (Ring.env cring [pow x a, pow x m, pow y a', pow y m])
        ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3))
        ((Ring.v 0 * Ring.v 2) * (Ring.v 1 * Ring.v 3)) rfl)
      (eqv_trans (mul_congr (eqv_refl _)
          (eqv_trans (eqv_symm (pow_mul_distrib x y m))
            (eqv_trans (pow_congr hxy m) (pow_one_eqv m))))
        (mul_one _)))

/-- For `x ≥ 1`, every power of `x` is at least `1`. -/
theorem one_le_pow {x : Real} (hx : Le one x) : ∀ k, Le one (pow x k)
  | 0 => le_refl' one
  | k + 1 => le_congr' (mul_one one) (eqv_refl _)
      (mul_le_mul' (one_le_pow hx k) hx nonNeg_one (nonNeg_of_le nonNeg_one hx))

/-- For `x > 1`, every positive power of `x` is greater than `1`. -/
theorem one_lt_pow_succ {x : Real} (hx : Lt one x) (k : Nat) : Lt one (pow x (k + 1)) :=
  -- 1 < x ≤ x^k · x
  lt_of_lt_of_le' hx (le_congr' (Ring.CRing.one_mul cring x) (eqv_refl _)
    (mul_le_mul' (one_le_pow (le_of_lt' hx) k) (le_refl' x) nonNeg_one
      (nonNeg_of_le nonNeg_one (le_of_lt' hx))))

/-! ## The dyadic exponential -/

/-- The dyadic exponential of base `b ≥ 1`: the integer `k = k₊ − k₋` at level `n` goes to
`tₙ^{k₊} · (1/tₙ)^{k₋}`, where `tₙ` is level `n` of the tower of `b`. -/
def dexp (b : Real) (hb : Le one b) (k : Weight) (n : Nat) : Real :=
  mul (pow (tower b n) (k false)) (pow (tower (invOfOneLe b hb) n) (k true))

theorem dexp_def (b : Real) (hb : Le one b) (k : Weight) (n : Nat) :
    dexp b hb k n = mul (pow (tower b n) (k false)) (pow (tower (invOfOneLe b hb) n) (k true)) :=
  rfl

section Dexp

variable {b : Real} (hb : Le one b)

/-- Equal integers have equal values. -/
theorem dexp_congr {k k' : Weight} (h : Isometric k k') (n : Nat) :
    Eqv (dexp b hb k n) (dexp b hb k' n) :=
  let t := tower b n
  let s := tower (invOfOneLe b hb) n
  have hts := tower_mul_tower_inv hb n
  -- both are t^{N} s^{M} with N = k₊ + k'₋ = k'₊ + k₋ and M = k₋ + k'₋
  have e₁ : k false + k' true = k' false + k true :=
    (h : k false + k' true = k true + k' false).trans (Nat.add_comm _ _)
  have e₂ : k true + k' true = k' true + k true := Nat.add_comm _ _
  eqv_trans (eqv_symm (pow_mul_pow_absorb hts (k false) (k true) (k' true)))
    (eqv_trans (Eq.subst (motive := fun N => Eqv (mul (pow t (k false + k' true))
        (pow s (k true + k' true))) (mul (pow t N) (pow s (k true + k' true)))) e₁ (eqv_refl _))
      (eqv_trans (Eq.subst (motive := fun M => Eqv (mul (pow t (k' false + k true))
          (pow s (k true + k' true))) (mul (pow t (k' false + k true)) (pow s M))) e₂ (eqv_refl _))
        (pow_mul_pow_absorb hts (k' false) (k' true) (k true))))

/-- Sums go to products. -/
theorem dexp_add (k l : Weight) (n : Nat) :
    Eqv (dexp b hb (zadd k l) n) (mul (dexp b hb k n) (dexp b hb l n)) :=
  let t := tower b n
  let s := tower (invOfOneLe b hb) n
  eqv_trans (mul_congr (pow_add t (k false) (l false)) (pow_add s (k true) (l true)))
    (Ring.eqv_of_check cring
      (Ring.env cring [pow t (k false), pow t (l false), pow s (k true), pow s (l true)])
      ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3))
      ((Ring.v 0 * Ring.v 2) * (Ring.v 1 * Ring.v 3)) rfl)

/-- Compatible with refining the tower: `2k/2ⁿ⁺¹` and `k/2ⁿ` have the same value. -/
theorem dexp_refine (k : Weight) (n : Nat) :
    Eqv (dexp b hb (zadd k k) (n + 1)) (dexp b hb k n) :=
  mul_congr
    (eqv_trans (pow_add_self (tower b (n + 1)) (k false))
      (pow_congr (tower_succ_mul_self (nonNeg_of_le nonNeg_one hb) n) (k false)))
    (eqv_trans (pow_add_self (tower (invOfOneLe b hb) (n + 1)) (k true))
      (pow_congr (tower_succ_mul_self (nonNeg_of_pos (invOfOneLe_pos hb)) n) (k true)))

/-- `0` goes to `1`. -/
theorem dexp_zero (n : Nat) : Eqv (dexp b hb (zofNat 0) n) one := mul_one one

/-- `1` goes to `b`. -/
theorem dexp_one : Eqv (dexp b hb (zofNat 1) 0) b :=
  eqv_trans (mul_one _) (pow_one b)

/-- The natural `k` at level `n` goes to `tₙᵏ`. -/
theorem dexp_ofNat (k n : Nat) : Eqv (dexp b hb (zofNat k) n) (pow (tower b n) k) := mul_one _

/-- Every value is positive. -/
theorem dexp_pos (k : Weight) (n : Nat) : Pos (dexp b hb k n) :=
  pos_mul (pow_pos (pos_of_one_le (one_le_tower hb n)) _)
    (pow_pos (pos_of_mul_pos_of_pos
      (pos_congr (eqv_symm (eqv_trans (mul_comm _ _) (tower_mul_tower_inv hb n))) pos_one)
      (pos_of_one_le (one_le_tower hb n))) _)

/-- For `b > 1`, the value grows strictly with the numerator. -/
theorem dexp_lt_dexp (hb' : Lt one b) (k : Weight) (m n : Nat) :
    Lt (dexp b hb k n) (dexp b hb (zadd k (zofNat (m + 1))) n) :=
  -- dexp (k + m + 1) = dexp k · t^{m+1}, and dexp k > 0, t^{m+1} > 1
  have hm : Lt one (dexp b hb (zofNat (m + 1)) n) :=
    lt_congr' (eqv_refl _) (eqv_symm (dexp_ofNat hb (m + 1) n))
      (one_lt_pow_succ (one_lt_tower hb' n) m)
  let D := dexp b hb k n
  let X := dexp b hb (zofNat (m + 1)) n
  lt_congr' (eqv_refl _) (eqv_symm (dexp_add hb k (zofNat (m + 1)) n))
    (pos_congr (Ring.eqv_of_check cring (Ring.env cring [D, X])
        (Ring.v 0 * (Ring.v 1 - 1)) (Ring.v 0 * Ring.v 1 - Ring.v 0) rfl)
      (pos_mul (dexp_pos hb k n) hm))

/-- Means to means: if `m + m = k + l`, the value at `m/2ⁿ` is a geometric mean of the values at
`k/2ⁿ` and `l/2ⁿ`. -/
theorem mid_dexp {k l m : Weight} (h : Isometric (zadd m m) (zadd k l)) (n : Nat) :
    Mid Eqv mul (dexp b hb k n) (dexp b hb l n) (dexp b hb m n) :=
  eqv_trans (eqv_symm (dexp_add hb m m n))
    (eqv_trans (dexp_congr hb h n) (dexp_add hb k l n))

end Dexp

/-- `φ² ≥ 1`. -/
theorem one_le_phi_sq : Le one (mul phi phi) :=
  nonNeg_congr (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [phi]) (Ring.v 0)
      ((Ring.v 0 + 1) - 1) rfl) (add_congr (eqv_symm phi_mul_self) (eqv_refl _))) phi_nonneg

/-- For the base `φ²`, the dyadic exponential at natural numerators is module 37's scale
addressing. -/
theorem dexp_phi_sq (k n : Nat) :
    Eqv (dexp (mul phi phi) one_le_phi_sq (zofNat k) n) (scaleDyad k n) :=
  eqv_trans (dexp_ofNat one_le_phi_sq k n)
    (Eq.subst (motive := fun t => Eqv (pow (tower (mul phi phi) n) k) (pow t k))
      (tower_phi_sq n) (eqv_refl _))

end Real

end NumberTheory
