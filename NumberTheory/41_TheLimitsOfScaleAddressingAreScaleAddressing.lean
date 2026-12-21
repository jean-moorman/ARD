import NumberTheory.«40_RadialHalvingOfEveryBaseIsTheDyadicExponential»

/-!
# 41 — The limits of scale addressing are scale addressing

(Title proposed, to be approved by the author.)

Stage 2 of the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`: the dyadic exponential of module 40 extends to
all reals. No axioms.

* **Closeness** `Real.Close x y e`: `x − y ≤ e` and `y − x ≤ e` for a rational `e`, with its
  calculus (symmetry, transitivity, sums), and the bridges to module 35's distance
  (`Real.close_of_distLe`, `Real.distLe_of_close`). Reals that are close at every dyadic precision
  are equal (`Real.eqv_of_close_dyadic`).
* **Bernoulli's bound on the tower:** `tₙ − 1 ≤ (b − 1)/2ⁿ` (`Real.tower_sub_one_le`), from
  `(t' − 1)(t' + 1) = t − 1` and `t' + 1 ≥ 2`.
* **Powers:** for `x ≥ 1`, `xʲ − 1 ≤ j (x − 1) xʲ` (`Real.pow_sub_one_le`).
* **Lipschitz bound at one level:** raising the numerator by `j` at level `N` raises the value by
  at most `(j/2ᴺ)(b − 1)` times the new value (`Real.dexp_add_sub_le`), and never lowers it
  (`Real.dexp_le_dexp_add`).

(In progress: the extension to all reals; see `NEXT_SESSION.md`.)
-/

namespace NumberTheory

open Potentiality Distinction

namespace SFrac

theorem neg_le_sub_of_le {a e c : SFrac} (h : le a (add e c)) : le (neg c) (add e (neg a)) :=
  le_of_sub_nonneg (le_congr (eqv_refl _)
    (Ring.eqv_of_check cring (Ring.env cring [a, e, c])
      ((Ring.v 1 + Ring.v 2) - Ring.v 0) ((Ring.v 1 - Ring.v 0) - -Ring.v 2) rfl)
    (sub_nonneg_of_le h))

theorem le_add_of_neg_le_sub {a e c : SFrac} (h : le (neg c) (add e (neg a))) : le a (add e c) :=
  le_of_sub_nonneg (le_congr (eqv_refl _)
    (Ring.eqv_of_check cring (Ring.env cring [a, e, c])
      ((Ring.v 1 - Ring.v 0) - -Ring.v 2) ((Ring.v 1 + Ring.v 2) - Ring.v 0) rfl)
    (sub_nonneg_of_le h))

end SFrac

namespace Real

open SFrac

/-! ## Closeness -/

/-- `x` and `y` are within the rational `e` of each other: `x − y ≤ e` and `y − x ≤ e`. -/
def Close (x y : Real) (e : SFrac) : Prop :=
  Le (add x (neg y)) (ofRat e) ∧ Le (add y (neg x)) (ofRat e)

theorem close_def (x y : Real) (e : SFrac) :
    Close x y e = (Le (add x (neg y)) (ofRat e) ∧ Le (add y (neg x)) (ofRat e)) := rfl

theorem close_symm {x y : Real} {e : SFrac} (h : Close x y e) : Close y x e := ⟨h.2, h.1⟩

theorem close_congr {x x' y y' : Real} {e : SFrac} (hx : Eqv x x') (hy : Eqv y y')
    (h : Close x y e) : Close x' y' e :=
  ⟨le_congr' (add_congr hx (neg_congr hy)) (eqv_refl _) h.1,
   le_congr' (add_congr hy (neg_congr hx)) (eqv_refl _) h.2⟩

theorem close_mono {x y : Real} {e e' : SFrac} (h : Close x y e) (he : le e e') : Close x y e' :=
  ⟨le_trans' h.1 ((le_ofRat_iff e e').2 he), le_trans' h.2 ((le_ofRat_iff e e').2 he)⟩

theorem close_trans {x y z : Real} {e e' : SFrac} (h₁ : Close x y e) (h₂ : Close y z e') :
    Close x z (SFrac.add e e') :=
  ⟨le_congr' (Ring.eqv_of_check cring (Ring.env cring [x, y, z])
      ((Ring.v 0 - Ring.v 1) + (Ring.v 1 - Ring.v 2)) (Ring.v 0 - Ring.v 2) rfl)
      (eqv_symm (ofRat_add e e')) (add_le_add' h₁.1 h₂.1),
   le_congr' (Ring.eqv_of_check cring (Ring.env cring [x, y, z])
      ((Ring.v 2 - Ring.v 1) + (Ring.v 1 - Ring.v 0)) (Ring.v 2 - Ring.v 0) rfl)
      (eqv_symm (ofRat_add e' e)) (add_le_add' h₂.2 h₁.2) |> fun h =>
      le_congr' (eqv_refl _) ((ofRat_eqv_iff _ _).2 (SFrac.add_comm e' e)) h⟩

theorem close_of_eqv' {x y : Real} {e : SFrac} (h : Eqv x y) (he : le SFrac.zero e) :
    Close x y e :=
  have h0 : Le zero (ofRat e) := (le_ofRat_iff _ _).2 he
  ⟨le_trans' (le_of_eqv (eqv_trans (add_congr h (eqv_refl _)) (add_neg y))) h0,
   le_trans' (le_of_eqv (eqv_trans (add_congr (eqv_symm h) (eqv_refl _)) (add_neg x))) h0⟩

theorem close_add {x x' y y' : Real} {e e' : SFrac} (h₁ : Close x x' e) (h₂ : Close y y' e') :
    Close (add x y) (add x' y') (SFrac.add e e') :=
  ⟨le_congr' (Ring.eqv_of_check cring (Ring.env cring [x, x', y, y'])
      ((Ring.v 0 - Ring.v 1) + (Ring.v 2 - Ring.v 3)) ((Ring.v 0 + Ring.v 2) - (Ring.v 1 + Ring.v 3))
      rfl) (eqv_symm (ofRat_add e e')) (add_le_add' h₁.1 h₂.1),
   le_congr' (Ring.eqv_of_check cring (Ring.env cring [x, x', y, y'])
      ((Ring.v 1 - Ring.v 0) + (Ring.v 3 - Ring.v 2)) ((Ring.v 1 + Ring.v 3) - (Ring.v 0 + Ring.v 2))
      rfl) (eqv_symm (ofRat_add e e')) (add_le_add' h₁.2 h₂.2)⟩

/-! ## Bridges to the distance of module 35 -/

/-- One side of a distance bound, as an inequality of reals. -/
theorem le_of_distLe_side {x y : Real} {e : SFrac}
    (h : ∀ k, le (SFrac.add (x.seq k) (SFrac.neg (y.seq k)))
      (SFrac.add e (SFrac.add (dyadic k) (dyadic k)))) :
    Le (add x (neg y)) (ofRat e) := fun k =>
  -- at index k the term is e − (x_{k+2} − y_{k+2}), and x_{k+2} − y_{k+2} ≤ e + d_{k+1} ≤ e + d_k
  SFrac.neg_le_sub_of_le (le_trans (h (k + 2))
    (add_le_add_left e (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (k + 1))) (SFrac.eqv_refl _)
      (dyadic_anti (Nat.le_succ k)))))

/-- A distance bound gives closeness. -/
theorem close_of_distLe {x y : Real} {e : SFrac} (h : DistLe x y e) : Close x y e :=
  ⟨le_of_distLe_side fun k => le_trans (le_abs _) (h k),
   le_of_distLe_side fun k => le_trans (le_abs _)
     (le_congr (dist_comm _ _) (SFrac.eqv_refl _) (h k))⟩

/-- `5 · d = d + d + d + d + d`. -/
theorem five_mul_eqv (d : SFrac) :
    SFrac.Eqv (SFrac.mul (ofNat 5) d) (SFrac.add (SFrac.add (SFrac.add (SFrac.add d d) d) d) d) :=
  SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_symm (eval_numeral (Ring.env SFrac.cring [d]) 5))
      (SFrac.eqv_refl _))
    (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [d]) (5 * Ring.v 0)
      ((((Ring.v 0 + Ring.v 0) + Ring.v 0) + Ring.v 0) + Ring.v 0) rfl)

/-- One side of closeness, read on the terms with slack `5/2ᵏ`. -/
theorem seq_sub_le_of_le {x y : Real} {e : SFrac} (h : Le (add x (neg y)) (ofRat e)) (k : Nat) :
    le (SFrac.add (x.seq k) (SFrac.neg (y.seq k)))
      (SFrac.add e (SFrac.mul (ofNat 5) (dyadic k))) :=
  let d := dyadic k
  let d₂ := dyadic (k + 2)
  let xk := x.seq k
  let yk := y.seq k
  let x' := x.seq (k + 2)
  let y' := y.seq (k + 2)
  have hk : le (SFrac.add x' (SFrac.neg y')) (SFrac.add e d) := SFrac.le_add_of_neg_le_sub (h k)
  have hx : le xk (SFrac.add (SFrac.add d d₂) x') := seq_le_add x k (k + 2)
  have hy : le (SFrac.neg yk) (SFrac.add (SFrac.add d₂ d) (SFrac.neg y')) :=
    le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [d₂, d, yk])
        ((Ring.v 0 + Ring.v 1) + -((Ring.v 0 + Ring.v 1) + Ring.v 2)) (-Ring.v 2) rfl)
      (SFrac.eqv_refl _)
      (add_le_add_left (SFrac.add d₂ d) (neg_le_neg (seq_le_add y (k + 2) k)))
  have hd : le d₂ d := dyadic_anti (Nat.le_add_right k 2)
  -- x_k − y_k ≤ (x' − y') + (d + d₂ + d₂ + d) ≤ (e + d) + (d + d + d + d)
  have h1 : le (SFrac.add xk (SFrac.neg yk))
      (SFrac.add (SFrac.add x' (SFrac.neg y')) (SFrac.add (SFrac.add d d₂) (SFrac.add d₂ d))) :=
    le_congr (SFrac.eqv_refl _)
      (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [d, d₂, x', y'])
        (((Ring.v 0 + Ring.v 1) + Ring.v 2) + ((Ring.v 1 + Ring.v 0) + -Ring.v 3))
        ((Ring.v 2 + -Ring.v 3) + ((Ring.v 0 + Ring.v 1) + (Ring.v 1 + Ring.v 0))) rfl)
      (add_le_add hx hy)
  have h2 := add_le_add hk (add_le_add (add_le_add (le_refl d) hd) (add_le_add hd (le_refl d)))
  le_trans h1 (le_trans h2 (le_congr (SFrac.eqv_refl _)
    (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [e, d])
        (Ring.v 0 + ((((Ring.v 1 + Ring.v 1) + Ring.v 1) + Ring.v 1) + Ring.v 1))
        ((Ring.v 0 + Ring.v 1) + ((Ring.v 1 + Ring.v 1) + (Ring.v 1 + Ring.v 1))) rfl
        |> SFrac.eqv_symm)
      (SFrac.add_congr (SFrac.eqv_refl e) (SFrac.eqv_symm (five_mul_eqv d))))
    (le_refl _)))

/-- Closeness gives a distance bound. -/
theorem distLe_of_close {x y : Real} {e : SFrac} (h : Close x y e) : DistLe x y e :=
  distLe_of_slack 5 fun k => abs_le (seq_sub_le_of_le h.1 k)
    (le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x.seq k, y.seq k])
      (Ring.v 1 - Ring.v 0) (-(Ring.v 0 - Ring.v 1)) rfl) (SFrac.eqv_refl _)
      (seq_sub_le_of_le h.2 k))

/-- A positive real exceeds some dyadic. -/
theorem exists_dyadic_lt_of_pos {z : Real} (h : Pos z) : ∃ k, Lt (ofRat (dyadic k)) z :=
  let ⟨j, N, hj⟩ := pos_eventually h
  -- (z − d_{j+1})_m = z_{m+1} − d_{j+1} ≥ d_j − d_{j+1} = d_{j+1} for m ≥ N
  ⟨j + 1, pos_of_eventually (j := j + 1) (N := N) fun m hm =>
    le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dyadic (j + 1)])
        ((Ring.v 0 + Ring.v 0) - Ring.v 0) (Ring.v 0) rfl)
      (SFrac.eqv_refl _)
      (add_le_add_right (SFrac.neg (dyadic (j + 1)))
        (le_congr (SFrac.eqv_symm (dyadic_add_dyadic j)) (SFrac.eqv_refl _)
          (hj (m + 1) (Nat.le_succ_of_le hm))))⟩

/-- Reals that are close at every dyadic precision are equal. -/
theorem eqv_of_close_dyadic {x y : Real} (h : ∀ k, Close x y (dyadic k)) : Eqv x y :=
  have side : ∀ {u v : Real}, (∀ k, Le (add u (neg v)) (ofRat (dyadic k))) → Le u v :=
    fun hk => le_of_not_lt fun hlt =>
      let ⟨k, hk'⟩ := exists_dyadic_lt_of_pos hlt
      not_lt_of_le (hk k) hk'
  le_antisymm' (side fun k => (h k).1) (side fun k => (h k).2)

/-! ## Estimates at one level of the tower -/

/-- `x + x ≤ y + y` gives `x ≤ y`. -/
theorem le_of_add_self_le {x y : Real} (h : Le (add x x) (add y y)) : Le x y :=
  le_of_not_lt fun hlt =>
    not_lt_of_le h (pos_congr (Ring.eqv_of_check cring (Ring.env cring [x, y])
      ((Ring.v 0 - Ring.v 1) + (Ring.v 0 - Ring.v 1)) ((Ring.v 0 + Ring.v 0) - (Ring.v 1 + Ring.v 1))
      rfl) (pos_add hlt hlt))

/-- `ofRat (1/2ⁿ) = ofRat (1/2ⁿ⁺¹) + ofRat (1/2ⁿ⁺¹)`. -/
theorem ofRat_dyadic_eqv (n : Nat) :
    Eqv (ofRat (dyadic n)) (add (ofRat (dyadic (n + 1))) (ofRat (dyadic (n + 1)))) :=
  eqv_trans ((ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (dyadic_add_dyadic n))) (ofRat_add _ _)

/-- `ofRat (1/2⁰) = 1`. -/
theorem ofRat_dyadic_zero : Eqv (ofRat (dyadic 0)) one := (ofRat_eqv_iff _ _).2 rfl

/-- Bernoulli's bound on the tower: `tₙ − 1 ≤ (b − 1)/2ⁿ`. -/
theorem tower_sub_one_le {b : Real} (hb : Le one b) :
    ∀ n, Le (add (tower b n) (neg one)) (mul (add b (neg one)) (ofRat (dyadic n)))
  | 0 => le_of_eqv (eqv_symm (eqv_trans (mul_congr (eqv_refl _) ofRat_dyadic_zero) (mul_one _)))
  | n + 1 =>
    let t := tower b n
    let t' := tower b (n + 1)
    let B := add b (neg one)
    let d := ofRat (dyadic (n + 1))
    have ht' : Le one t' := one_le_tower hb (n + 1)
    have hs : NonNeg (add t' (neg one)) := ht'
    -- 2(t' − 1) ≤ (t' − 1)(t' + 1) = t − 1 ≤ B (d + d)
    have h1 : Le (mul (add t' (neg one)) (add one one)) (mul (add t' (neg one)) (add t' one)) :=
      mul_le_mul_of_nonNeg_left (add_le_add_right' one ht') hs
    have h2 : Eqv (mul (add t' (neg one)) (add t' one)) (add t (neg one)) :=
      eqv_trans (Ring.eqv_of_check cring (Ring.env cring [t'])
          ((Ring.v 0 - 1) * (Ring.v 0 + 1)) (Ring.v 0 * Ring.v 0 - 1) rfl)
        (add_congr (tower_succ_mul_self (nonNeg_of_le nonNeg_one hb) n) (eqv_refl _))
    have h3 : Le (add t (neg one)) (mul B (add d d)) :=
      le_congr' (eqv_refl _) (mul_congr (eqv_refl B) (ofRat_dyadic_eqv n)) (tower_sub_one_le hb n)
    le_of_add_self_le (le_congr'
      (Ring.eqv_of_check cring (Ring.env cring [t'])
        ((Ring.v 0 - 1) * (1 + 1)) ((Ring.v 0 - 1) + (Ring.v 0 - 1)) rfl)
      (Ring.eqv_of_check cring (Ring.env cring [B, d])
        (Ring.v 0 * (Ring.v 1 + Ring.v 1)) (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) rfl)
      (le_trans' h1 (le_trans' (le_of_eqv h2) h3)))

/-- The natural `j` as a real. -/
def natR (j : Nat) : Real := ofRat (SFrac.ofNat j)

theorem natR_zero : Eqv (natR 0) zero := (ofRat_eqv_iff _ _).2 rfl

theorem natR_succ (j : Nat) : Eqv (natR (j + 1)) (add (natR j) one) :=
  eqv_trans ((ofRat_eqv_iff _ _).2 (SFrac.ofNat_add j 1)) (ofRat_add _ _)

theorem natR_nonneg (j : Nat) : NonNeg (natR j) := nonNeg_ofRat (SFrac.ofNat_nonneg j)

/-- For `x ≥ 1`: `xʲ − 1 ≤ j (x − 1) xʲ`. -/
theorem pow_sub_one_le {x : Real} (hx : Le one x) :
    ∀ j, Le (add (pow x j) (neg one)) (mul (mul (natR j) (add x (neg one))) (pow x j))
  | 0 => le_of_eqv (eqv_trans (add_neg one) (eqv_symm (eqv_trans
      (mul_congr (mul_congr natR_zero (eqv_refl _)) (eqv_refl _))
      (Ring.eqv_of_check cring (Ring.env cring [x, pow x 0]) ((0 * (Ring.v 0 - 1)) * Ring.v 1) 0
        rfl))))
  | j + 1 =>
    let p := pow x j
    let J := natR j
    have hp1 : Le one (pow x (j + 1)) := one_le_pow hx (j + 1)
    have hx0 : NonNeg x := nonNeg_of_le nonNeg_one hx
    have hs : NonNeg (add x (neg one)) := hx
    -- x^{j+1} − 1 = (xʲ − 1) x + (x − 1) ≤ J (x − 1) xʲ x + (x − 1) x^{j+1}
    have h1 : Le (mul x (add p (neg one))) (mul x (mul (mul J (add x (neg one))) p)) :=
      mul_le_mul_of_nonNeg_left (pow_sub_one_le hx j) hx0
    have h2 : Le (mul (add x (neg one)) one) (mul (add x (neg one)) (pow x (j + 1))) :=
      mul_le_mul_of_nonNeg_left hp1 hs
    le_congr'
      (Ring.eqv_of_check cring (Ring.env cring [x, p])
        (Ring.v 0 * (Ring.v 1 - 1) + (Ring.v 0 - 1) * 1) (Ring.v 1 * Ring.v 0 - 1) rfl)
      (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [x, p, J])
          (Ring.v 0 * ((Ring.v 2 * (Ring.v 0 - 1)) * Ring.v 1) + (Ring.v 0 - 1) * (Ring.v 1 * Ring.v 0))
          (((Ring.v 2 + 1) * (Ring.v 0 - 1)) * (Ring.v 1 * Ring.v 0)) rfl)
        (mul_congr (mul_congr (eqv_symm (natR_succ j)) (eqv_refl _)) (eqv_refl _)))
      (add_le_add' h1 h2)

section Level

variable {b : Real} (hb : Le one b)

/-- At one level, raising the numerator does not lower the value. -/
theorem dexp_le_dexp_add (k : Weight) (j N : Nat) :
    Le (dexp b hb k N) (dexp b hb (zadd k (zofNat j)) N) :=
  le_congr' (mul_one _) (eqv_symm (eqv_trans (dexp_add hb k (zofNat j) N)
      (mul_congr (eqv_refl _) (dexp_ofNat hb j N))))
    (mul_le_mul_of_nonNeg_left (one_le_pow (one_le_tower hb N) j)
      (nonNeg_of_pos (dexp_pos hb k N)))

/-- The Lipschitz estimate for abstract reals: if `D' = D tʲ` with `t ≥ 1` and `t − 1 ≤ B d`, then
`D' − D ≤ (j d) B D'`. -/
theorem sub_le_of_mul_pow {D D' t B d : Real} {j : Nat} (ht : Le one t)
    (htB : Le (add t (neg one)) (mul B d)) (hD : NonNeg D) (hD'0 : NonNeg D')
    (hD' : Eqv D' (mul D (pow t j))) :
    Le (add D' (neg D)) (mul (mul (mul (natR j) d) B) D') :=
  have e₁ : Eqv (mul D (add (pow t j) (neg one))) (add D' (neg D)) :=
    eqv_trans (Ring.eqv_of_check cring (Ring.env cring [D, pow t j])
        (Ring.v 0 * (Ring.v 1 - 1)) (Ring.v 0 * Ring.v 1 - Ring.v 0) rfl)
      (add_congr (eqv_symm hD') (eqv_refl _))
  have h1 : Le (mul D (add (pow t j) (neg one)))
      (mul D (mul (mul (natR j) (add t (neg one))) (pow t j))) :=
    mul_le_mul_of_nonNeg_left (pow_sub_one_le ht j) hD
  have e₂ : Eqv (mul D (mul (mul (natR j) (add t (neg one))) (pow t j)))
      (mul (mul (natR j) D') (add t (neg one))) :=
    eqv_trans (Ring.eqv_of_check cring (Ring.env cring [D, natR j, add t (neg one), pow t j])
        (Ring.v 0 * ((Ring.v 1 * Ring.v 2) * Ring.v 3)) ((Ring.v 1 * (Ring.v 0 * Ring.v 3)) * Ring.v 2)
        rfl)
      (mul_congr (mul_congr (eqv_refl (natR j)) (eqv_symm hD')) (eqv_refl _))
  have h2 : Le (mul (mul (natR j) D') (add t (neg one))) (mul (mul (natR j) D') (mul B d)) :=
    mul_le_mul_of_nonNeg_left htB (nonNeg_mul (natR_nonneg j) hD'0)
  have e₃ : Eqv (mul (mul (natR j) D') (mul B d)) (mul (mul (mul (natR j) d) B) D') :=
    Ring.eqv_of_check cring (Ring.env cring [natR j, D', B, d])
      ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3)) (((Ring.v 0 * Ring.v 3) * Ring.v 2) * Ring.v 1)
      rfl
  have h2' : Le (mul D (mul (mul (natR j) (add t (neg one))) (pow t j)))
      (mul (mul (natR j) D') (mul B d)) :=
    le_congr' (eqv_symm e₂) (eqv_refl (mul (mul (natR j) D') (mul B d))) h2
  have h3 : Le (mul D (add (pow t j) (neg one))) (mul (mul (natR j) D') (mul B d)) :=
    le_trans' h1 h2'
  le_congr' e₁ e₃ h3

/-- Lipschitz bound at one level: raising the numerator by `j` raises the value by at most
`j/2ᴺ · (b − 1)` times the new value. -/
theorem dexp_add_sub_le (k : Weight) (j N : Nat) :
    Le (add (dexp b hb (zadd k (zofNat j)) N) (neg (dexp b hb k N)))
      (mul (mul (mul (natR j) (ofRat (dyadic N))) (add b (neg one)))
        (dexp b hb (zadd k (zofNat j)) N)) :=
  sub_le_of_mul_pow (one_le_tower hb N) (tower_sub_one_le hb N)
    (nonNeg_of_pos (dexp_pos hb k N)) (nonNeg_of_pos (dexp_pos hb _ N))
    (eqv_trans (dexp_add hb k (zofNat j) N) (mul_congr (eqv_refl _) (dexp_ofNat hb j N)))

end Level

end Real

end NumberTheory
