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

/-! ## Refinement and comparison at one level -/

/-- Doubling `j` times: `k ↦ 2ʲ k`. -/
def refineW (k : Weight) : Nat → Weight
  | 0 => k
  | j + 1 => zadd (refineW k j) (refineW k j)

/-- Refining `j` times does not change the value. -/
theorem dexp_refineW (k : Weight) (n : Nat) :
    ∀ j, Eqv (dexp b hb (refineW k j) (n + j)) (dexp b hb k n)
  | 0 => eqv_refl _
  | j + 1 => eqv_trans (dexp_refine hb (refineW k j) (n + j)) (dexp_refineW k n j)

/-- Refining `j` times does not change the tower point. -/
theorem dyad_refineW (k : Weight) (n : Nat) :
    ∀ j, SFrac.Eqv (dyad (refineW k j) (n + j)) (dyad k n)
  | 0 => SFrac.eqv_refl _
  | j + 1 => SFrac.eqv_trans (SFrac.eqv_symm (dyad_eqv_double (refineW k j) (n + j)))
      (dyad_refineW k n j)

/-- An integer above another exceeds it by a natural. -/
theorem exists_nat_of_zle {K k : Weight} (h : zle K k) : ∃ j, Isometric k (zadd K (zofNat j)) :=
  let ⟨j, hj⟩ := Nat.le.dest h
  ⟨j, show k false + (K true + 0) = k true + (K false + j) from
    hj.symm.trans ((congrArg (· + j) (Nat.add_comm (K false) (k true))).trans
      (Nat.add_assoc (k true) (K false) j))⟩

/-- At one level, the difference of two tower points `k + j` and `k` is `j/2ᴺ`. -/
theorem dyad_sub_eqv {K k : Weight} {j : Nat} (h : Isometric k (zadd K (zofNat j))) (N : Nat) :
    SFrac.Eqv (SFrac.add (dyad k N) (SFrac.neg (dyad K N))) (SFrac.mul (ofNat j) (dyadic N)) :=
  have hk : SFrac.Eqv (dyad k N) (SFrac.mul (SFrac.add (ofInt K) (ofNat j)) (dyadic N)) :=
    SFrac.eqv_trans (dyad_eqv_mul k N) (SFrac.mul_congr
      (SFrac.eqv_trans ((ofInt_eqv_iff _ _).2 h) (ofInt_zadd K (zofNat j))) (SFrac.eqv_refl _))
  SFrac.eqv_trans (SFrac.add_congr hk (SFrac.neg_congr (dyad_eqv_mul K N)))
    (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [ofInt K, ofNat j, dyadic N])
      ((Ring.v 0 + Ring.v 1) * Ring.v 2 - Ring.v 0 * Ring.v 2) (Ring.v 1 * Ring.v 2) rfl)

/-- The natural `j` times `1/2ᴺ`, as a real. -/
theorem natR_mul_dyadic (j N : Nat) :
    Eqv (mul (natR j) (ofRat (dyadic N))) (ofRat (SFrac.mul (ofNat j) (dyadic N))) :=
  eqv_symm (ofRat_mul _ _)

/-- `X − Y ≤ 0` gives `X ≤ Y`. -/
theorem le_of_sub_le_zero {X Y : Real} (h : Le (add X (neg Y)) zero) : Le X Y :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [X, Y]) (0 - (Ring.v 0 - Ring.v 1))
    (Ring.v 1 - Ring.v 0) rfl) h

/-- A nonpositive real times a nonnegative real is nonpositive. -/
theorem mul_nonpos_of {P Q : Real} (hP : Le P zero) (hQ : NonNeg Q) : Le (mul P Q) zero :=
  le_congr' (Ring.CRing.mul_comm cring Q P) (Ring.CRing.mul_zero cring Q)
    (mul_le_mul_of_nonNeg_left hP hQ)

/-- At one level the dyadic exponential is monotone in the tower point. -/
theorem dexp_le_of_dyad_le {K k : Weight} {N : Nat} (hle : le (dyad K N) (dyad k N)) :
    Le (dexp b hb K N) (dexp b hb k N) :=
  (zle_total K k).elim
    (fun hz =>
      let ⟨j, hj⟩ := exists_nat_of_zle hz
      le_congr' (eqv_refl _) (eqv_symm (dexp_congr hb hj N)) (dexp_le_dexp_add hb K j N))
    (fun hz =>
      -- K = k + j with j/2ᴺ = dyad K − dyad k ≤ 0, so dexp K − dexp k ≤ 0
      let ⟨j, hj⟩ := exists_nat_of_zle hz
      have hjd : Le (mul (natR j) (ofRat (dyadic N))) zero :=
        le_congr' (eqv_symm (eqv_trans (natR_mul_dyadic j N)
            ((ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (dyad_sub_eqv hj N))))) (eqv_refl _)
          ((le_ofRat_iff _ _).2 (le_congr (SFrac.eqv_refl _) (SFrac.add_neg _)
            (add_le_add_right (SFrac.neg (dyad k N)) hle)))
      have hB : NonNeg (add b (neg one)) := hb
      have hprod : Le (mul (mul (mul (natR j) (ofRat (dyadic N))) (add b (neg one)))
          (dexp b hb (zadd k (zofNat j)) N)) zero :=
        mul_nonpos_of (mul_nonpos_of hjd hB) (nonNeg_of_pos (dexp_pos hb _ N))
      le_of_sub_le_zero (le_trans' (le_congr' (add_congr (eqv_symm (dexp_congr hb hj N))
          (eqv_refl _)) (eqv_refl _) (dexp_add_sub_le hb k j N)) hprod))

/-- One-sided estimate behind closeness at one level. -/
theorem dexp_sub_le_of_zle {K k : Weight} {N : Nat} (hz : zle K k) {U : Real} {e C : SFrac}
    (hU : Le (dexp b hb k N) U) (he : le (SFrac.add (dyad k N) (SFrac.neg (dyad K N))) e)
    (hC : Le (mul (add b (neg one)) U) (ofRat C)) :
    Le (add (dexp b hb k N) (neg (dexp b hb K N))) (ofRat (SFrac.mul e C)) :=
  let ⟨j, hj⟩ := exists_nat_of_zle hz
  have hB : NonNeg (add b (neg one)) := hb
  have hjd : Le (mul (natR j) (ofRat (dyadic N))) (ofRat e) :=
    le_congr' (eqv_symm (eqv_trans (natR_mul_dyadic j N)
        ((ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (dyad_sub_eqv hj N))))) (eqv_refl _)
      ((le_ofRat_iff _ _).2 he)
  have hBU : Le (mul (add b (neg one)) (dexp b hb k N)) (ofRat C) :=
    le_trans' (mul_le_mul_of_nonNeg_left hU hB) hC
  have hmain := dexp_add_sub_le hb K j N
  -- (j d)(B) D' ≤ e · C
  have hprod : Le (mul (mul (natR j) (ofRat (dyadic N))) (mul (add b (neg one)) (dexp b hb k N)))
      (mul (ofRat e) (ofRat C)) :=
    mul_le_mul' hjd hBU (nonNeg_mul (natR_nonneg j) (nonNeg_ofRat (dyadic_nonneg N)))
      (nonNeg_of_le (nonNeg_mul hB (nonNeg_of_pos (dexp_pos hb k N))) hBU)
  le_congr' (add_congr (dexp_congr hb (isometric_symm hj) N) (eqv_refl _))
    (eqv_symm (ofRat_mul e C))
    (le_trans' (le_congr' (eqv_refl _)
      (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [natR j, ofRat (dyadic N),
          add b (neg one), dexp b hb (zadd K (zofNat j)) N])
          (((Ring.v 0 * Ring.v 1) * Ring.v 2) * Ring.v 3) ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3))
          rfl)
        (mul_congr (eqv_refl _) (mul_congr (eqv_refl _) (dexp_congr hb (isometric_symm hj) N))))
      hmain) hprod)

/-- `X ≤ Y` gives `X − Y ≤ 0`. -/
theorem sub_le_zero_of_le {X Y : Real} (h : Le X Y) : Le (add X (neg Y)) zero :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [X, Y]) (Ring.v 1 - Ring.v 0)
    (0 - (Ring.v 0 - Ring.v 1)) rfl) h

/-- Closeness at one level of the tower. -/
theorem close_dexp {K k : Weight} {N : Nat} {U : Real} {e C : SFrac}
    (hK : Le (dexp b hb K N) U) (hk : Le (dexp b hb k N) U)
    (he₁ : le (SFrac.add (dyad k N) (SFrac.neg (dyad K N))) e)
    (he₂ : le (SFrac.add (dyad K N) (SFrac.neg (dyad k N))) e)
    (hC : Le (mul (add b (neg one)) U) (ofRat C)) (heC : le SFrac.zero (SFrac.mul e C)) :
    Close (dexp b hb K N) (dexp b hb k N) (SFrac.mul e C) :=
  have h0 : Le zero (ofRat (SFrac.mul e C)) := (le_ofRat_iff _ _).2 heC
  (zle_total K k).elim
    (fun hz =>
      let ⟨j, hj⟩ := exists_nat_of_zle hz
      ⟨le_trans' (sub_le_zero_of_le (le_congr' (eqv_refl _) (eqv_symm (dexp_congr hb hj N))
          (dexp_le_dexp_add hb K j N))) h0,
       dexp_sub_le_of_zle hb hz hk he₁ hC⟩)
    (fun hz =>
      let ⟨j, hj⟩ := exists_nat_of_zle hz
      ⟨dexp_sub_le_of_zle hb hz hK he₂ hC,
       le_trans' (sub_le_zero_of_le (le_congr' (eqv_refl _) (eqv_symm (dexp_congr hb hj N))
          (dexp_le_dexp_add hb k j N))) h0⟩)

/-- Powers of nonnegative reals are nonnegative. -/
theorem pow_nonneg {x : Real} (hx : NonNeg x) : ∀ M, NonNeg (pow x M)
  | 0 => nonNeg_one
  | M + 1 => nonNeg_mul (pow_nonneg hx M) hx

/-- Powers of nonnegative reals are monotone in the base. -/
theorem pow_le_pow_of_le {x y : Real} (hx : NonNeg x) (h : Le x y) : ∀ M, Le (pow x M) (pow y M)
  | 0 => le_refl' one
  | M + 1 => mul_le_mul' (pow_le_pow_of_le hx h M) h
      (pow_nonneg hx M)
      (nonNeg_of_le hx h)

/-- The tower point `M` at level `N` has the value `bᴹ`. -/
theorem dexp_refine_ofNat (M N : Nat) :
    Eqv (dexp b hb (refineW (zofNat M) N) N) (pow b M) :=
  Eq.subst (motive := fun L => Eqv (dexp b hb (refineW (zofNat M) N) L) (pow b M))
    (Nat.zero_add N) (eqv_trans (dexp_refineW hb (zofNat M) 0 N) (dexp_ofNat hb M 0))

/-- A tower point at most `M` has a value at most `bᴹ`. -/
theorem dexp_le_pow {k : Weight} {N M : Nat} (h : le (dyad k N) (ofNat M)) :
    Le (dexp b hb k N) (pow b M) :=
  have hd : SFrac.Eqv (dyad (refineW (zofNat M) N) N) (ofNat M) :=
    Eq.subst (motive := fun L => SFrac.Eqv (dyad (refineW (zofNat M) N) L) (ofNat M))
      (Nat.zero_add N) (dyad_refineW (zofNat M) 0 N)
  le_congr' (eqv_refl _) (dexp_refine_ofNat hb M N)
    (dexp_le_of_dyad_le hb (le_congr (SFrac.eqv_refl _) (SFrac.eqv_symm hd) h))

end Level

/-- A real whose terms are at most `c` is at most `c`. -/
theorem le_ofRat_of_seq_le {x : Real} {c : SFrac} (h : ∀ n, le (x.seq n) c) : Le x (ofRat c) :=
  fun n => le_trans (SFrac.neg_nonpos (dyadic_nonneg n))
    (sub_nonneg_of_le (h (n + 1)))

/-- Every real is at most its natural bound. -/
theorem le_natR_bound (x : Real) : Le x (natR (bound x)) :=
  le_ofRat_of_seq_le fun n => le_trans (le_abs _) (abs_le_bound x n)

theorem natR_pow (B : Nat) : ∀ M, Eqv (pow (natR B) M) (natR (B ^ M))
  | 0 => (ofRat_eqv_iff _ _).2 rfl
  | M + 1 => eqv_trans (mul_congr (natR_pow B M) (eqv_refl _))
      (eqv_trans (eqv_symm (ofRat_mul _ _)) ((ofRat_eqv_iff _ _).2
        (SFrac.eqv_symm (SFrac.ofNat_mul (B ^ M) B))))

/-- `n ≤ 2ⁿ`. -/
theorem le_two_pow : ∀ n, n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => Nat.le_trans (Nat.add_le_add (le_two_pow n) (two_pow_pos n))
      (Nat.le_of_eq (Nat.mul_two (2 ^ n)).symm)

/-! ## Approximants and the extension -/

/-- The numerator of the `n`-th approximant of `x`: a point of level `n + 2` within `1/2ⁿ⁺²` of
`x_{n+2}`, computed by division (module 33). -/
def apxW (x : Real) (n : Nat) : Weight := nearDyad (x.seq (n + 2)) (n + 2)

/-- The `n`-th approximant of `x`, a tower point of level `n + 2`. -/
def apx (x : Real) (n : Nat) : SFrac := dyad (apxW x n) (n + 2)

theorem apx_def (x : Real) (n : Nat) : apx x n = dyad (apxW x n) (n + 2) := rfl

theorem dist_seq_apx (x : Real) (n : Nat) : le (dist (x.seq (n + 2)) (apx x n)) (dyadic (n + 2)) :=
  dist_nearDyad_le _ _

/-- Two approximants are within `1/2ᵐ⁺¹ + 1/2ⁿ⁺¹`. -/
theorem dist_apx_apx (x : Real) (m n : Nat) :
    le (dist (apx x m) (apx x n)) (SFrac.add (dyadic (m + 1)) (dyadic (n + 1))) :=
  let a := apx x m
  let c := apx x n
  let xm := x.seq (m + 2)
  let xn := x.seq (n + 2)
  have h1 : le (dist a xm) (dyadic (m + 2)) :=
    le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_seq_apx x m)
  have h2 : le (dist xm xn) (SFrac.add (dyadic (m + 2)) (dyadic (n + 2))) := x.reg (m + 2) (n + 2)
  have h3 : le (dist xn c) (dyadic (n + 2)) := dist_seq_apx x n
  le_trans (dist_triangle a xm c) (le_trans (add_le_add h1 (le_trans (dist_triangle xm xn c)
    (add_le_add h2 h3))) (le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [dyadic (m + 2), dyadic (n + 2)])
          ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 1))
          (Ring.v 0 + ((Ring.v 0 + Ring.v 1) + Ring.v 1)) rfl |> SFrac.eqv_symm)
        (SFrac.add_congr (dyadic_add_dyadic (m + 1)) (dyadic_add_dyadic (n + 1))))
      (le_refl _)))

/-- The approximants of `x` are at most `bound x + 1`. -/
theorem apx_le_bound (x : Real) (n : Nat) : le (apx x n) (ofNat (bound x + 1)) :=
  le_trans (le_add_of_dist_le (le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_seq_apx x n)))
    (le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (SFrac.add_comm _ _) (SFrac.eqv_symm (SFrac.ofNat_add (bound x) 1)))
      (add_le_add (dyadic_anti (Nat.zero_le (n + 2))) (le_trans (le_abs _) (abs_le_bound x (n + 2)))))

section Extension

variable {b : Real} (hb : Le one b)

/-- The value of the `n`-th approximant. -/
def apxVal (x : Real) (n : Nat) : Real := dexp b hb (apxW x n) (n + 2)

/-- The exponent bound `M = bound x + 1`. -/
def expBound (x : Real) : Nat := bound x + 1

/-- The Lipschitz constant, a natural: `(bound b)^(M+1)`. -/
def lipC (x : Real) : Nat := bound b ^ (expBound x + 1)

theorem apxVal_le (x : Real) (n : Nat) : Le (apxVal hb x n) (pow b (expBound x)) :=
  dexp_le_pow hb (apx_le_bound x n)

theorem sub_one_le_self (y : Real) : Le (add y (neg one)) y :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [y]) 1 (Ring.v 0 - (Ring.v 0 - 1)) rfl)
    nonNeg_one

include hb in
theorem lipC_bound (x : Real) :
    Le (mul (add b (neg one)) (pow b (expBound x))) (ofRat (ofNat (lipC (b := b) x))) :=
  have hB : NonNeg (add b (neg one)) := hb
  have hb0 : NonNeg b := nonNeg_of_le nonNeg_one hb
  have h1 : Le (add b (neg one)) (natR (bound b)) := le_trans' (sub_one_le_self b) (le_natR_bound b)
  have h2 : Le (pow b (expBound x)) (natR (bound b ^ expBound x)) :=
    le_congr' (eqv_refl _) (natR_pow _ _) (pow_le_pow_of_le hb0 (le_natR_bound b) _)
  le_congr' (eqv_refl _)
    (eqv_trans (Ring.CRing.mul_comm cring _ _) (eqv_trans (eqv_symm (ofRat_mul _ _))
      ((ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (SFrac.ofNat_mul _ _)))))
    (mul_le_mul' h1 h2 hB (natR_nonneg _))

/-- Approximants `m ≤ m + i` have close values. -/
theorem close_apxVal_add (x : Real) (m i : Nat) :
    Close (apxVal hb x m) (apxVal hb x (m + i))
      (SFrac.mul (SFrac.add (dyadic (m + 1)) (dyadic (m + i + 1))) (ofNat (lipC (b := b) x))) :=
  let K := refineW (apxW x m) i
  let N := m + i + 2
  have eN : m + 2 + i = N := Nat.add_right_comm m 2 i
  have hY : Eqv (apxVal hb x m) (dexp b hb K N) :=
    Eq.subst (motive := fun L => Eqv (apxVal hb x m) (dexp b hb K L)) eN
      (eqv_symm (dexp_refineW hb (apxW x m) (m + 2) i))
  have hd : SFrac.Eqv (dyad K N) (apx x m) :=
    Eq.subst (motive := fun L => SFrac.Eqv (dyad K L) (apx x m)) eN
      (dyad_refineW (apxW x m) (m + 2) i)
  have hD := dist_apx_apx x m (m + i)
  have he₁ : le (SFrac.add (dyad (apxW x (m + i)) N) (SFrac.neg (dyad K N)))
      (SFrac.add (dyadic (m + 1)) (dyadic (m + i + 1))) :=
    le_trans (le_congr (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.neg_congr (SFrac.eqv_symm hd)))
      (SFrac.eqv_refl _) (le_abs _)) (le_congr (dist_comm _ _) (SFrac.eqv_refl _) hD)
  have he₂ : le (SFrac.add (dyad K N) (SFrac.neg (dyad (apxW x (m + i)) N)))
      (SFrac.add (dyadic (m + 1)) (dyadic (m + i + 1))) :=
    le_trans (le_congr (SFrac.add_congr (SFrac.eqv_symm hd) (SFrac.eqv_refl _))
      (SFrac.eqv_refl _) (le_abs _)) hD
  have heC : le SFrac.zero
      (SFrac.mul (SFrac.add (dyadic (m + 1)) (dyadic (m + i + 1))) (ofNat (lipC (b := b) x))) :=
    SFrac.mul_nonneg (dyadic_add_nonneg _ _) (ofNat_nonneg _)
  close_congr (eqv_symm hY) (eqv_refl _)
    (close_dexp hb (le_congr' hY (eqv_refl _) (apxVal_le hb x m)) (apxVal_le hb x (m + i))
      he₁ he₂ (lipC_bound hb x) heC)

/-- Approximants `m ≤ n` have close values. -/
theorem close_apxVal (x : Real) {m n : Nat} (h : m ≤ n) :
    Close (apxVal hb x m) (apxVal hb x n)
      (SFrac.mul (SFrac.add (dyadic (m + 1)) (dyadic (n + 1))) (ofNat (lipC (b := b) x))) :=
  let ⟨i, hi⟩ := Nat.le.dest h
  Eq.subst (motive := fun n => Close (apxVal hb x m) (apxVal hb x n)
      (SFrac.mul (SFrac.add (dyadic (m + 1)) (dyadic (n + 1))) (ofNat (lipC (b := b) x))))
    hi (close_apxVal_add hb x m i)

/-- `(1/2ᵐ⁺ˢ⁺¹ + 1/2ⁿ⁺ˢ⁺¹) C ≤ 1/2ᵐ + 1/2ⁿ` when `C ≤ 2ˢ`. -/
theorem mul_lip_le {C S : Nat} (hS : C ≤ 2 ^ S) (m n : Nat) :
    le (SFrac.mul (SFrac.add (dyadic (m + S + 1)) (dyadic (n + S + 1))) (ofNat C))
      (SFrac.add (dyadic m) (dyadic n)) :=
  have piece : ∀ k, le (SFrac.mul (dyadic (k + S + 1)) (ofNat C)) (dyadic k) := fun k =>
    le_trans (le_congr (SFrac.eqv_refl _) (SFrac.mul_comm _ _)
        (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ (k + S))) (ofNat_nonneg C)))
      (mul_dyadic_le hS k)
  le_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring
      (Ring.env SFrac.cring [dyadic (m + S + 1), dyadic (n + S + 1), ofNat C])
      ((Ring.v 0 + Ring.v 1) * Ring.v 2) (Ring.v 0 * Ring.v 2 + Ring.v 1 * Ring.v 2) rfl))
    (SFrac.eqv_refl _) (add_le_add (piece m) (piece n))

/-- The values of the approximants, shifted so as to be regular along the tower. -/
def expSeq (x : Real) (n : Nat) : Real := apxVal hb x (n + lipC (b := b) x)

theorem expSeq_close (x : Real) (m n : Nat) :
    Close (expSeq hb x m) (expSeq hb x n) (SFrac.add (dyadic m) (dyadic n)) :=
  have hS : lipC (b := b) x ≤ 2 ^ lipC (b := b) x := le_two_pow _
  (Nat.le_total m n).elim
    (fun h => close_mono (close_apxVal hb x (Nat.add_le_add_right h _)) (mul_lip_le hS m n))
    (fun h => close_symm (close_mono (close_apxVal hb x (Nat.add_le_add_right h _))
      (le_congr (SFrac.eqv_refl _) (SFrac.add_comm _ _) (mul_lip_le hS n m))))

theorem expSeq_reg (x : Real) : IsRegSeq (expSeq hb x) := fun m n =>
  distLe_of_close (expSeq_close hb x m n)

/-- **Scale addressing on all reals**, for a base `b ≥ 1`: the limit of the values of the
approximants of `x`. -/
def expR (x : Real) : Real := lim (expSeq hb x) (expSeq_reg hb x)

theorem expR_def (x : Real) : expR hb x = lim (expSeq hb x) (expSeq_reg hb x) := rfl

theorem tendsto_expR (x : Real) : Tendsto (expSeq hb x) (expR hb x) := tendsto_lim _ _

end Extension

/-! ## Vanishing slack -/

/-- If `u − v ≤ e + c/2ⁿ` for every `n`, then `u − v ≤ e`. -/
theorem le_of_le_add_slack {u v : Real} {e : SFrac} (c : Nat)
    (h : ∀ n, Le (add u (neg v)) (ofRat (SFrac.add e (SFrac.mul (ofNat c) (dyadic n))))) :
    Le (add u (neg v)) (ofRat e) :=
  le_of_not_lt fun hlt =>
    let ⟨k, hk⟩ := exists_dyadic_lt_of_pos hlt
    have hn : le (SFrac.mul (ofNat c) (dyadic (k + c))) (dyadic k) := mul_dyadic_le (le_two_pow c) k
    have hle : Le (add u (neg v)) (ofRat (SFrac.add e (dyadic k))) :=
      le_trans' (h (k + c)) ((le_ofRat_iff _ _).2 (add_le_add_left e hn))
    have hlt' : Lt (ofRat (SFrac.add e (dyadic k))) (add u (neg v)) :=
      pos_congr (eqv_trans (Ring.eqv_of_check cring
          (Ring.env cring [add u (neg v), ofRat e, ofRat (dyadic k)])
          ((Ring.v 0 - Ring.v 1) - Ring.v 2) (Ring.v 0 - (Ring.v 1 + Ring.v 2)) rfl)
        (add_congr (eqv_refl _) (neg_congr (eqv_symm (ofRat_add e (dyadic k)))))) hk
    not_lt_of_le hle hlt'

/-- Closeness up to a vanishing slack is closeness. -/
theorem close_of_close_slack {u v : Real} {e : SFrac} (c : Nat)
    (h : ∀ n, Close u v (SFrac.add e (SFrac.mul (ofNat c) (dyadic n)))) : Close u v e :=
  ⟨le_of_le_add_slack c fun n => (h n).1, le_of_le_add_slack c fun n => (h n).2⟩

end Real

end NumberTheory
