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

* **The extension.** A real `x` has approximants at the tower's levels (`Real.apx`: a point of
  level `n + 2` within `1/2ⁿ⁺²` of `x_{n+2}`), whose values (`Real.apxVal`) are close by the
  Lipschitz bound and refinement; shifted by a computed natural (`Real.lipC`) they form a regular
  sequence (`Real.expSeq`), and **scale addressing on all reals** (`Real.expR b hb x`) is its limit
  (module 35). No choice: every index is computed.
* **Laws.** For every base `b ≥ 1`, `E = Real.expR b hb`:
  - respects equality (`Real.expR_congr`), and agrees with the dyadic exponential at the tower's
    points (`Real.expR_dyad`); `E(0) = 1`, `E(1) = b`, `E(1/2ᵏ)` is level `k` of the tower;
  - **turns sums into products** (`Real.expR_add`), hence carries arithmetic means to geometric
    means on all reals (`Real.mid_expR`);
  - is positive (`Real.expR_pos`, above `(1/b)ᴹ`) and bounded (`Real.expR_le_pow`);
  - a general Lipschitz bound (`Real.close_expR_dexp`);
  - for `b > 1`, is **strictly increasing** (`Real.expR_lt`, through `E(z) > 1` for `z > 0`) and
    hence **injective** up to equality (`Real.eqv_of_expR_eqv`, by tightness).
* **The normalization `φ²`** gives module 37's scale addressing at the tower's points
  (`Real.expR_phi_sq_dyad`).

The logarithm (the map back, onto the positive reals) is module 42.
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

/-- Reals within `c/2ᵐ` for every `m` are equal. -/
theorem eqv_of_close_mul {u v : Real} (c : Nat)
    (h : ∀ m, Close u v (SFrac.mul (ofNat c) (dyadic m))) : Eqv u v :=
  eqv_of_close_dyadic fun k => close_mono (h (k + c)) (mul_dyadic_le (le_two_pow c) k)

/-- `ofNat (c + 1) · d = d · c + d`. -/
theorem ofNat_succ_mul (c : Nat) (d : SFrac) :
    SFrac.Eqv (SFrac.add (SFrac.mul d (ofNat c)) d) (SFrac.mul (ofNat (c + 1)) d) :=
  SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [d, ofNat c])
      (Ring.v 0 * Ring.v 1 + Ring.v 0) ((Ring.v 1 + 1) * Ring.v 0) rfl)
    (SFrac.mul_congr (SFrac.eqv_symm (SFrac.ofNat_add c 1)) (SFrac.eqv_refl _))

section Laws

variable {b : Real} (hb : Le one b)

/-- Each approximant's value is within `C/2ᵐ⁺¹` of the limit. -/
theorem close_apxVal_expR (x : Real) (m : Nat) :
    Close (apxVal hb x m) (expR hb x) (SFrac.mul (dyadic (m + 1)) (ofNat (lipC (b := b) x))) :=
  let C := lipC (b := b) x
  close_of_close_slack (C + 1) fun n =>
    have h1 := close_apxVal hb x (m := m) (n := n + m + C)
      (Nat.le_trans (Nat.le_add_left m n) (Nat.le_add_right _ _))
    have h2 : Close (expSeq hb x (n + m)) (expR hb x) (dyadic (n + m)) :=
      close_of_distLe (tendsto_expR hb x (n + m))
    close_mono (close_trans h1 h2)
      (le_congr (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [dyadic (m + 1), dyadic (n + m + C + 1), ofNat C, dyadic (n + m)])
          (Ring.v 0 * Ring.v 2 + (Ring.v 1 * Ring.v 2 + Ring.v 3))
          ((Ring.v 0 + Ring.v 1) * Ring.v 2 + Ring.v 3) rfl)
        (SFrac.add_congr (SFrac.eqv_refl _) (ofNat_succ_mul C (dyadic n)))
        (add_le_add_left _ (add_le_add
          (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_trans (Nat.le_add_right n m)
            (Nat.le_trans (Nat.le_add_right _ C) (Nat.le_succ _)))) (ofNat_nonneg C))
          (dyadic_anti (Nat.le_add_right n m)))))

include hb in
/-- The general Lipschitz constant: `(b − 1) bᴹ ≤ (bound b)^{M+1}`. -/
theorem lip_bound (M : Nat) :
    Le (mul (add b (neg one)) (pow b M)) (ofRat (ofNat (bound b ^ (M + 1)))) :=
  have hB : NonNeg (add b (neg one)) := hb
  have hb0 : NonNeg b := nonNeg_of_le nonNeg_one hb
  have h1 : Le (add b (neg one)) (natR (bound b)) := le_trans' (sub_one_le_self b) (le_natR_bound b)
  have h2 : Le (pow b M) (natR (bound b ^ M)) :=
    le_congr' (eqv_refl _) (natR_pow _ _) (pow_le_pow_of_le hb0 (le_natR_bound b) _)
  le_congr' (eqv_refl _)
    (eqv_trans (Ring.CRing.mul_comm cring _ _) (eqv_trans (eqv_symm (ofRat_mul _ _))
      ((ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (SFrac.ofNat_mul _ _)))))
    (mul_le_mul' h1 h2 hB (natR_nonneg _))

include hb in
/-- For `b ≥ 1`, powers of `b` grow with the exponent. -/
theorem pow_le_pow_add (M j : Nat) : Le (pow b M) (pow b (M + j)) :=
  le_congr' (mul_one _) (eqv_symm (pow_add b M j))
    (mul_le_mul_of_nonNeg_left (one_le_pow hb j) (pow_nonneg (nonNeg_of_le nonNeg_one hb) M))

/-- Closeness of the dyadic exponential at tower points of different levels. -/
theorem close_dexp_dexp {K k : Weight} {N₁ N₂ : Nat} {U : Real} {e C : SFrac}
    (hK : Le (dexp b hb K N₁) U) (hk : Le (dexp b hb k N₂) U)
    (he₁ : le (SFrac.add (dyad k N₂) (SFrac.neg (dyad K N₁))) e)
    (he₂ : le (SFrac.add (dyad K N₁) (SFrac.neg (dyad k N₂))) e)
    (hC : Le (mul (add b (neg one)) U) (ofRat C)) (heC : le SFrac.zero (SFrac.mul e C)) :
    Close (dexp b hb K N₁) (dexp b hb k N₂) (SFrac.mul e C) :=
  let K' := refineW K N₂
  let k' := refineW k N₁
  let N := N₁ + N₂
  have eN : N₂ + N₁ = N := Nat.add_comm N₂ N₁
  have hKv : Eqv (dexp b hb K' N) (dexp b hb K N₁) := dexp_refineW hb K N₁ N₂
  have hkv : Eqv (dexp b hb k' N) (dexp b hb k N₂) :=
    Eq.subst (motive := fun L => Eqv (dexp b hb k' L) (dexp b hb k N₂)) eN
      (dexp_refineW hb k N₂ N₁)
  have hKd : SFrac.Eqv (dyad K' N) (dyad K N₁) := dyad_refineW K N₁ N₂
  have hkd : SFrac.Eqv (dyad k' N) (dyad k N₂) :=
    Eq.subst (motive := fun L => SFrac.Eqv (dyad k' L) (dyad k N₂)) eN (dyad_refineW k N₂ N₁)
  close_congr hKv hkv
    (close_dexp hb (le_congr' (eqv_symm hKv) (eqv_refl _) hK)
      (le_congr' (eqv_symm hkv) (eqv_refl _) hk)
      (le_congr (SFrac.add_congr (SFrac.eqv_symm hkd) (SFrac.neg_congr (SFrac.eqv_symm hKd)))
        (SFrac.eqv_refl _) he₁)
      (le_congr (SFrac.add_congr (SFrac.eqv_symm hKd) (SFrac.neg_congr (SFrac.eqv_symm hkd)))
        (SFrac.eqv_refl _) he₂) hC heC)

/-- Two-sided bounds from a distance bound. -/
theorem sub_le_of_dist_le {a c e : SFrac} (h : le (dist a c) e) :
    le (SFrac.add a (SFrac.neg c)) e ∧ le (SFrac.add c (SFrac.neg a)) e :=
  ⟨le_trans (le_abs _) h, le_trans (le_abs _) (le_congr (dist_comm _ _) (SFrac.eqv_refl _) h)⟩

/-- Equal reals have close approximants: `|apx x m − apx y m| ≤ 1/2ᵐ`. -/
theorem dist_apx_of_eqv {x y : Real} (h : Eqv x y) (m : Nat) :
    le (dist (apx x m) (apx y m)) (dyadic m) :=
  let xm := x.seq (m + 2)
  let ym := y.seq (m + 2)
  let d := dyadic (m + 2)
  have h1 : le (dist (apx x m) xm) d := le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_seq_apx x m)
  have h2 : le (dist xm ym) (SFrac.add d d) := close_of_eqv h (m + 2)
  have h3 : le (dist ym (apx y m)) d := dist_seq_apx y m
  le_trans (dist_triangle _ xm _) (le_trans (add_le_add h1 (le_trans (dist_triangle xm ym _)
    (add_le_add h2 h3))) (le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [d])
          ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) (Ring.v 0 + ((Ring.v 0 + Ring.v 0) + Ring.v 0))
          rfl |> SFrac.eqv_symm)
        (SFrac.eqv_trans (SFrac.add_congr (dyadic_add_dyadic (m + 1)) (dyadic_add_dyadic (m + 1)))
          (dyadic_add_dyadic m)))
      (le_refl _)))

/-- **Scale addressing respects equality.** -/
theorem expR_congr {x y : Real} (h : Eqv x y) : Eqv (expR hb x) (expR hb y) :=
  let Cx := lipC (b := b) x
  let Cy := lipC (b := b) y
  let M := expBound x + expBound y
  let C' := bound b ^ (M + 1)
  eqv_of_close_mul (Cx + C' + Cy) fun m =>
    have hU₁ : Le (apxVal hb x m) (pow b M) :=
      le_trans' (apxVal_le hb x m) (pow_le_pow_add hb _ _)
    have hU₂ : Le (apxVal hb y m) (pow b M) :=
      le_trans' (apxVal_le hb y m)
        (le_congr' (eqv_refl _) (Eq.subst (motive := fun L => Eqv (pow b (expBound y + expBound x))
          (pow b L)) (Nat.add_comm _ _) (eqv_refl _)) (pow_le_pow_add hb _ _))
    have hd := sub_le_of_dist_le (dist_apx_of_eqv h m)
    have hmid : Close (apxVal hb x m) (apxVal hb y m) (SFrac.mul (dyadic m) (ofNat C')) :=
      close_dexp hb hU₁ hU₂ hd.2 hd.1 (lip_bound hb M)
        (SFrac.mul_nonneg (dyadic_nonneg m) (ofNat_nonneg _))
    have hx := close_symm (close_apxVal_expR hb x m)
    have hy := close_apxVal_expR hb y m
    close_mono (close_trans (close_trans hx hmid) hy)
      (le_congr (SFrac.eqv_refl _)
        (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
            (Ring.env SFrac.cring [dyadic m, ofNat Cx, ofNat C', ofNat Cy])
            (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 2 + Ring.v 0 * Ring.v 3)
            ((Ring.v 1 + Ring.v 2 + Ring.v 3) * Ring.v 0) rfl)
          (SFrac.mul_congr (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.ofNat_add (Cx + C') Cy)
            (SFrac.add_congr (SFrac.ofNat_add Cx C') (SFrac.eqv_refl _)))) (SFrac.eqv_refl _)))
        (add_le_add (add_le_add
          (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ m)) (ofNat_nonneg Cx))
          (le_refl _))
          (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ m)) (ofNat_nonneg Cy))))

/-- `d·C + d·C' = ofNat (C + C') · d`. -/
theorem ofNat_add_mul (C C' : Nat) (d : SFrac) :
    SFrac.Eqv (SFrac.add (SFrac.mul d (ofNat C)) (SFrac.mul d (ofNat C')))
      (SFrac.mul (ofNat (C + C')) d) :=
  SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [d, ofNat C, ofNat C'])
      (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 2) ((Ring.v 1 + Ring.v 2) * Ring.v 0) rfl)
    (SFrac.mul_congr (SFrac.eqv_symm (SFrac.ofNat_add C C')) (SFrac.eqv_refl _))

/-- **Lipschitz bound for scale addressing.** If the terms of `x` stay within `e + 1/2ⁿ` of the
tower point `p = K/2ᴺ ≤ Mₚ`, then `E(x)` is within `e · C'` of `E(p)`. -/
theorem close_expR_dexp (x : Real) {K : Weight} {N Mp : Nat} {e : SFrac}
    (hx : ∀ n, le (dist (x.seq n) (dyad K N)) (SFrac.add e (dyadic n)))
    (hp : le (dyad K N) (ofNat Mp)) :
    Close (expR hb x) (dexp b hb K N) (SFrac.mul e (ofNat (bound b ^ (expBound x + Mp + 1)))) :=
  let M := expBound x + Mp
  let C' := bound b ^ (M + 1)
  let C := lipC (b := b) x
  close_of_close_slack (C + C') fun m =>
    let q := dyadic (m + 2)
    have h1 : Close (expR hb x) (apxVal hb x m) (SFrac.mul (dyadic (m + 1)) (ofNat C)) :=
      close_symm (close_apxVal_expR hb x m)
    have hd : le (dist (apx x m) (dyad K N)) (SFrac.add q (SFrac.add e q)) :=
      le_trans (dist_triangle _ (x.seq (m + 2)) _)
        (add_le_add (le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_seq_apx x m)) (hx (m + 2)))
    have hsub := sub_le_of_dist_le hd
    have hU₁ : Le (apxVal hb x m) (pow b M) :=
      le_trans' (apxVal_le hb x m) (pow_le_pow_add hb _ _)
    have hU₂ : Le (dexp b hb K N) (pow b M) :=
      le_trans' (dexp_le_pow hb hp)
        (le_congr' (eqv_refl _) (Eq.subst (motive := fun L => Eqv (pow b (Mp + expBound x))
          (pow b L)) (Nat.add_comm _ _) (eqv_refl _)) (pow_le_pow_add hb _ _))
    have he0 : le SFrac.zero (SFrac.add q (SFrac.add e q)) :=
      le_trans (dist_nonneg _ _) hd
    have h2 : Close (apxVal hb x m) (dexp b hb K N)
        (SFrac.mul (SFrac.add q (SFrac.add e q)) (ofNat C')) :=
      close_dexp_dexp hb hU₁ hU₂ hsub.2 hsub.1 (lip_bound hb M)
        (SFrac.mul_nonneg he0 (ofNat_nonneg _))
    have hqq : le (SFrac.add q q) (dyadic m) :=
      le_congr (SFrac.eqv_symm (dyadic_add_dyadic (m + 1))) (SFrac.eqv_refl _)
        (dyadic_anti (Nat.le_succ m))
    close_mono (close_trans h1 h2)
      (le_congr (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [dyadic (m + 1), ofNat C, q, e, ofNat C'])
          (Ring.v 3 * Ring.v 4 + (Ring.v 0 * Ring.v 1 + (Ring.v 2 + Ring.v 2) * Ring.v 4))
          (Ring.v 0 * Ring.v 1 + (Ring.v 2 + (Ring.v 3 + Ring.v 2)) * Ring.v 4) rfl)
        (SFrac.add_congr (SFrac.eqv_refl _) (ofNat_add_mul C C' (dyadic m)))
        (add_le_add_left _ (add_le_add
          (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ m)) (ofNat_nonneg C))
          (SFrac.mul_le_mul_of_nonneg_right hqq (ofNat_nonneg C')))))

/-- **Scale addressing agrees with the dyadic exponential at the tower's points.** -/
theorem expR_dyad (K : Weight) (N : Nat) : Eqv (expR hb (ofRat (dyad K N))) (dexp b hb K N) :=
  let p := dyad K N
  have h := close_expR_dexp hb (ofRat p) (e := SFrac.zero) (Mp := bound (ofRat p))
    (fun n => le_congr (SFrac.eqv_symm (dist_self p)) (SFrac.eqv_symm (SFrac.zero_add _))
      (dyadic_nonneg n))
    (le_trans (le_abs _) (abs_le_bound (ofRat p) 0))
  eqv_of_close_dyadic fun k => close_mono h
    (le_congr (SFrac.eqv_symm (SFrac.zero_mul _)) (SFrac.eqv_refl _) (dyadic_nonneg k))

/-- Scale addressing is at most `b^M` with `M = bound x + 1`. -/
theorem expR_le_pow (x : Real) : Le (expR hb x) (pow b (expBound x)) :=
  let C := lipC (b := b) x
  le_of_sub_le_zero (le_of_le_add_slack (e := SFrac.zero) C fun n =>
    le_trans' (le_congr' (Ring.eqv_of_check cring
        (Ring.env cring [expR hb x, apxVal hb x n, pow b (expBound x)])
        ((Ring.v 0 - Ring.v 1) + (Ring.v 1 - Ring.v 2)) (Ring.v 0 - Ring.v 2) rfl)
      (eqv_symm (ofRat_add _ _))
      (add_le_add' (close_apxVal_expR hb x n).2 (sub_le_zero_of_le (apxVal_le hb x n))))
    ((le_ofRat_iff _ _).2 (le_congr (SFrac.eqv_symm (SFrac.add_zero _))
      (SFrac.eqv_trans (SFrac.eqv_symm (SFrac.zero_add _)) (SFrac.add_congr (SFrac.eqv_refl _)
        (SFrac.mul_comm _ _)))
      (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ n)) (ofNat_nonneg C)))))

/-- Monotonicity across levels of the tower. -/
theorem dexp_le_dexp_of_dyad_le {K k : Weight} {N₁ N₂ : Nat} (h : le (dyad K N₁) (dyad k N₂)) :
    Le (dexp b hb K N₁) (dexp b hb k N₂) :=
  let K' := refineW K N₂
  let k' := refineW k N₁
  let N := N₁ + N₂
  have eN : N₂ + N₁ = N := Nat.add_comm N₂ N₁
  have hKv : Eqv (dexp b hb K' N) (dexp b hb K N₁) := dexp_refineW hb K N₁ N₂
  have hkv : Eqv (dexp b hb k' N) (dexp b hb k N₂) :=
    Eq.subst (motive := fun L => Eqv (dexp b hb k' L) (dexp b hb k N₂)) eN
      (dexp_refineW hb k N₂ N₁)
  have hKd : SFrac.Eqv (dyad K' N) (dyad K N₁) := dyad_refineW K N₁ N₂
  have hkd : SFrac.Eqv (dyad k' N) (dyad k N₂) :=
    Eq.subst (motive := fun L => SFrac.Eqv (dyad k' L) (dyad k N₂)) eN (dyad_refineW k N₂ N₁)
  le_congr' hKv hkv (dexp_le_of_dyad_le hb (le_congr (SFrac.eqv_symm hKd) (SFrac.eqv_symm hkd) h))

/-- The approximants of `x` are at least `−(bound x + 1)`. -/
theorem neg_bound_le_apx (x : Real) (n : Nat) : le (dyad (zneg (zofNat (expBound x))) 0) (apx x n) :=
  let x' := x.seq (n + 2)
  let a := apx x n
  have h1 : le (SFrac.add x' (SFrac.neg a)) (dyadic (n + 2)) :=
    (sub_le_of_dist_le (dist_seq_apx x n)).1
  have h2 : le (SFrac.neg x') (ofNat (bound x)) :=
    le_trans (neg_le_abs _) (abs_le_bound x (n + 2))
  have h3 : le (SFrac.neg a) (ofNat (expBound x)) :=
    le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x', a])
        ((Ring.v 0 - Ring.v 1) + -Ring.v 0) (-Ring.v 1) rfl)
      (SFrac.eqv_trans (SFrac.add_comm _ _) (SFrac.eqv_symm (SFrac.ofNat_add (bound x) 1)))
      (add_le_add h1 h2 |> fun h => le_trans h
        (add_le_add_right _ (dyadic_anti (Nat.zero_le (n + 2)))))
  le_congr (SFrac.eqv_refl _) (SFrac.neg_neg a) (neg_le_neg h3)

/-- **Scale addressing is positive**: `E(x) ≥ (1/b)^M > 0`. -/
theorem expR_ge (x : Real) : Le (dexp b hb (zneg (zofNat (expBound x))) 0) (expR hb x) :=
  let L := dexp b hb (zneg (zofNat (expBound x))) 0
  let C := lipC (b := b) x
  le_of_sub_le_zero (le_of_le_add_slack (e := SFrac.zero) C fun n =>
    le_trans' (le_congr' (Ring.eqv_of_check cring
        (Ring.env cring [L, apxVal hb x n, expR hb x])
        ((Ring.v 0 - Ring.v 1) + (Ring.v 1 - Ring.v 2)) (Ring.v 0 - Ring.v 2) rfl)
      (eqv_symm (ofRat_add _ _))
      (add_le_add' (sub_le_zero_of_le (dexp_le_dexp_of_dyad_le hb (neg_bound_le_apx x n)))
        (close_apxVal_expR hb x n).1))
    ((le_ofRat_iff _ _).2 (le_congr (SFrac.eqv_symm (SFrac.zero_add _))
      (SFrac.eqv_trans (SFrac.eqv_symm (SFrac.zero_add _)) (SFrac.add_congr (SFrac.eqv_refl _)
        (SFrac.mul_comm _ _)))
      (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ n)) (ofNat_nonneg C)))))

theorem expR_pos (x : Real) : Pos (expR hb x) :=
  pos_of_pos_of_le (dexp_pos hb _ 0) (expR_ge hb x)

end Laws

/-- Closeness of products of nonnegative bounded reals. -/
theorem close_mul_of_nonNeg {a a' c c' : Real} {e e' A B : SFrac}
    (h₁ : Close a a' e) (h₂ : Close c c' e') (ha : NonNeg a) (hc' : NonNeg c')
    (hA : Le a (ofRat A)) (hB : Le c' (ofRat B)) (he : le SFrac.zero e) (he' : le SFrac.zero e') :
    Close (mul a c) (mul a' c') (SFrac.add (SFrac.mul A e') (SFrac.mul e B)) :=
  have hE : NonNeg (ofRat e) := nonNeg_ofRat he
  have hE' : NonNeg (ofRat e') := nonNeg_ofRat he'
  have eR : Eqv (add (mul (ofRat A) (ofRat e')) (mul (ofRat e) (ofRat B)))
      (ofRat (SFrac.add (SFrac.mul A e') (SFrac.mul e B))) :=
    eqv_symm (eqv_trans (ofRat_add _ _) (add_congr (ofRat_mul _ _) (ofRat_mul _ _)))
  -- a(c − c') ≤ a e' ≤ A e'   and   c'(a − a') ≤ c' e ≤ B e
  have p₁ : Le (mul a (add c (neg c'))) (mul (ofRat A) (ofRat e')) :=
    le_trans' (mul_le_mul_of_nonNeg_left h₂.1 ha) (mul_le_mul' hA (le_refl' _) ha hE')
  have p₂ : Le (mul c' (add a (neg a'))) (mul (ofRat e) (ofRat B)) :=
    le_trans' (mul_le_mul_of_nonNeg_left h₁.1 hc')
      (le_congr' (Ring.CRing.mul_comm cring (ofRat e) c') (eqv_refl _)
        (mul_le_mul_of_nonNeg_left hB hE))
  have q₁ : Le (mul a (add c' (neg c))) (mul (ofRat A) (ofRat e')) :=
    le_trans' (mul_le_mul_of_nonNeg_left h₂.2 ha) (mul_le_mul' hA (le_refl' _) ha hE')
  have q₂ : Le (mul c' (add a' (neg a))) (mul (ofRat e) (ofRat B)) :=
    le_trans' (mul_le_mul_of_nonNeg_left h₁.2 hc')
      (le_congr' (Ring.CRing.mul_comm cring (ofRat e) c') (eqv_refl _)
        (mul_le_mul_of_nonNeg_left hB hE))
  ⟨le_congr' (Ring.eqv_of_check cring (Ring.env cring [a, a', c, c'])
      (Ring.v 0 * (Ring.v 2 - Ring.v 3) + Ring.v 3 * (Ring.v 0 - Ring.v 1))
      (Ring.v 0 * Ring.v 2 - Ring.v 1 * Ring.v 3) rfl) eR (add_le_add' p₁ p₂),
   le_congr' (Ring.eqv_of_check cring (Ring.env cring [a, a', c, c'])
      (Ring.v 0 * (Ring.v 3 - Ring.v 2) + Ring.v 3 * (Ring.v 1 - Ring.v 0))
      (Ring.v 1 * Ring.v 3 - Ring.v 0 * Ring.v 2) rfl) eR (add_le_add' q₁ q₂)⟩

/-- At one level, tower points add as their numerators. -/
theorem dyad_zadd (k l : Weight) (N : Nat) :
    SFrac.Eqv (dyad (zadd k l) N) (SFrac.add (dyad k N) (dyad l N)) :=
  SFrac.eqv_trans (dyad_eqv_mul _ N)
    (SFrac.eqv_trans (SFrac.mul_congr (ofInt_zadd k l) (SFrac.eqv_refl _))
      (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [ofInt k, ofInt l, dyadic N])
          ((Ring.v 0 + Ring.v 1) * Ring.v 2) (Ring.v 0 * Ring.v 2 + Ring.v 1 * Ring.v 2) rfl)
        (SFrac.add_congr (SFrac.eqv_symm (dyad_eqv_mul k N))
          (SFrac.eqv_symm (dyad_eqv_mul l N)))))

/-- A term of `x` and an approximant are within `1/2ⁿ⁺¹ + 1/2ᵐ⁺¹`. -/
theorem dist_seq_succ_apx (x : Real) (m n : Nat) :
    le (dist (x.seq (n + 1)) (apx x m))
      (SFrac.add (dyadic (n + 1)) (SFrac.add (dyadic (m + 2)) (dyadic (m + 2)))) :=
  le_trans (dist_triangle _ (x.seq (m + 2)) _)
    (le_congr (SFrac.eqv_refl _) (SFrac.add_assoc _ _ _)
      (add_le_add (x.reg (n + 1) (m + 2)) (dist_seq_apx x m)))

section Product

variable {b : Real} (hb : Le one b)

/-- **Scale addressing turns sums into products.** -/
theorem expR_add (x y : Real) : Eqv (expR hb (add x y)) (mul (expR hb x) (expR hb y)) :=
  let Mx := expBound x
  let My := expBound y
  let C1 := bound b ^ (expBound (add x y) + (Mx + My) + 1)
  let A := bound b ^ Mx
  let Bc := bound b ^ My
  let Cx := lipC (b := b) x
  let Cy := lipC (b := b) y
  eqv_of_close_mul (C1 + A * Cy + Cx * Bc) fun m =>
    let K := zadd (apxW x m) (apxW y m)
    let N := m + 2
    let ax := apx x m
    let ay := apx y m
    have hK : SFrac.Eqv (dyad K N) (SFrac.add ax ay) := dyad_zadd _ _ N
    have hdist : ∀ n, le (dist ((add x y).seq n) (dyad K N)) (SFrac.add (dyadic m) (dyadic n)) :=
      fun n =>
        let q := dyadic (m + 2)
        let r := dyadic (n + 1)
        le_trans (le_congr (dist_congr (SFrac.eqv_refl _) (SFrac.eqv_symm hK)) (SFrac.eqv_refl _)
          (dist_add_add _ _ _ _ |> fun h => le_trans h
            (add_le_add (dist_seq_succ_apx x m n) (dist_seq_succ_apx y m n))))
          (le_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [r, q])
              ((Ring.v 0 + (Ring.v 1 + Ring.v 1)) + (Ring.v 0 + (Ring.v 1 + Ring.v 1)))
              ((Ring.v 1 + Ring.v 1 + (Ring.v 1 + Ring.v 1)) + (Ring.v 0 + Ring.v 0)) rfl))
            (SFrac.eqv_refl _)
            (add_le_add (le_congr (SFrac.eqv_symm (SFrac.add_congr (dyadic_add_dyadic (m + 1))
                (dyadic_add_dyadic (m + 1)))) (SFrac.eqv_refl _)
                (le_congr (SFrac.eqv_symm (dyadic_add_dyadic m)) (SFrac.eqv_refl _) (le_refl _)))
              (le_congr (SFrac.eqv_symm (dyadic_add_dyadic n)) (SFrac.eqv_refl _) (le_refl _))))
    have hp : le (dyad K N) (ofNat (Mx + My)) :=
      le_congr (SFrac.eqv_symm hK) (SFrac.eqv_symm (SFrac.ofNat_add Mx My))
        (add_le_add (apx_le_bound x m) (apx_le_bound y m))
    have hG := close_expR_dexp hb (add x y) hdist hp
    have hprod : Eqv (dexp b hb K N) (mul (apxVal hb x m) (apxVal hb y m)) := dexp_add hb _ _ N
    have hA : Le (apxVal hb x m) (ofRat (ofNat A)) :=
      le_trans' (apxVal_le hb x m)
        (le_congr' (eqv_refl _) (natR_pow _ _)
          (pow_le_pow_of_le (nonNeg_of_le nonNeg_one hb) (le_natR_bound b) Mx))
    have hB : Le (expR hb y) (ofRat (ofNat Bc)) :=
      le_trans' (expR_le_pow hb y)
        (le_congr' (eqv_refl _) (natR_pow _ _)
          (pow_le_pow_of_le (nonNeg_of_le nonNeg_one hb) (le_natR_bound b) My))
    have hP := close_mul_of_nonNeg (close_apxVal_expR hb x m) (close_apxVal_expR hb y m)
      (nonNeg_of_pos (dexp_pos hb _ _)) (nonNeg_of_pos (expR_pos hb y)) hA hB
      (SFrac.mul_nonneg (dyadic_nonneg _) (ofNat_nonneg _))
      (SFrac.mul_nonneg (dyadic_nonneg _) (ofNat_nonneg _))
    let dm := dyadic m
    let d1 := dyadic (m + 1)
    let Kc := SFrac.add (SFrac.mul (ofNat A) (ofNat Cy)) (SFrac.mul (ofNat Cx) (ofNat Bc))
    have hKc : le SFrac.zero Kc :=
      SFrac.le_trans (SFrac.le_refl _) (le_congr (SFrac.zero_add _) (SFrac.eqv_refl _)
        (add_le_add (SFrac.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
          (SFrac.mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))))
    close_mono (close_trans (close_congr (eqv_refl _) hprod hG) hP)
      (le_congr (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [dm, d1, ofNat C1, ofNat A, ofNat Cy, ofNat Cx, ofNat Bc])
          (Ring.v 0 * Ring.v 2 + Ring.v 1 * (Ring.v 3 * Ring.v 4 + Ring.v 5 * Ring.v 6))
          (Ring.v 0 * Ring.v 2 + (Ring.v 3 * (Ring.v 1 * Ring.v 4) + (Ring.v 1 * Ring.v 5) * Ring.v 6))
          rfl)
        (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
            (Ring.env SFrac.cring [dm, ofNat C1, ofNat A, ofNat Cy, ofNat Cx, ofNat Bc])
            (Ring.v 0 * Ring.v 1 + Ring.v 0 * (Ring.v 2 * Ring.v 3 + Ring.v 4 * Ring.v 5))
            ((Ring.v 1 + Ring.v 2 * Ring.v 3 + Ring.v 4 * Ring.v 5) * Ring.v 0) rfl)
          (SFrac.mul_congr (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.ofNat_add (C1 + A * Cy) (Cx * Bc))
            (SFrac.add_congr (SFrac.eqv_trans (SFrac.ofNat_add C1 (A * Cy))
              (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.ofNat_mul A Cy)))
              (SFrac.ofNat_mul Cx Bc)))) (SFrac.eqv_refl _)))
        (add_le_add_left _ (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ m)) hKc
          |> fun h => le_congr (SFrac.mul_comm _ _) (SFrac.mul_comm _ _) h |>
            fun h => le_congr (SFrac.mul_comm _ _) (SFrac.mul_comm _ _) h)))

/-- For `w ≥ 0`, `E(w) ≥ 1`. -/
theorem one_le_expR (w : Real) (hw : NonNeg w) : Le one (expR hb w) :=
  let M := expBound w
  let C' := bound b ^ (M + 1)
  let C := lipC (b := b) w
  have hone : Eqv (dexp b hb (zofNat 0) 0) one := dexp_zero hb 0
  have hU₀ : Le (dexp b hb (zofNat 0) 0) (pow b M) :=
    le_congr' (eqv_symm hone) (eqv_refl _) (one_le_pow hb M)
  have h0 : SFrac.Eqv (dyad (zofNat 0) 0) SFrac.zero := rfl
  -- in both cases `1 − E(apx) ≤ C'/2ᵐ⁺¹`
  have side : ∀ m, Le (add one (neg (apxVal hb w m)))
      (ofRat (SFrac.mul (dyadic (m + 1)) (ofNat C'))) := fun m =>
    let a := apx w m
    let w' := w.seq (m + 2)
    let d₂ := dyadic (m + 2)
    (SFrac.le_total SFrac.zero a).elim
      (fun hpos =>
        le_trans' (sub_le_zero_of_le (le_congr' hone (eqv_refl _)
            (dexp_le_dexp_of_dyad_le hb (le_congr (SFrac.eqv_symm h0) (SFrac.eqv_refl _) hpos))))
          ((le_ofRat_iff _ _).2 (SFrac.mul_nonneg (dyadic_nonneg _) (ofNat_nonneg _))))
      (fun hneg =>
        -- a ≥ w' − d₂ ≥ −d₂ − d₂ = −d_{m+1}
        have h1 : le (SFrac.add w' (SFrac.neg a)) d₂ := (sub_le_of_dist_le (dist_seq_apx w m)).1
        have h2 : le (SFrac.neg w') d₂ :=
          le_congr (SFrac.eqv_refl _) (SFrac.neg_neg d₂) (neg_le_neg (hw (m + 2)))
        have hlow : le (SFrac.neg a) (dyadic (m + 1)) :=
          le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [w', a])
              ((Ring.v 0 - Ring.v 1) + -Ring.v 0) (-Ring.v 1) rfl)
            (dyadic_add_dyadic (m + 1)) (add_le_add h1 h2)
        have ea : SFrac.Eqv a (SFrac.add a (SFrac.neg (dyad (zofNat 0) 0))) :=
          SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [a])
              (Ring.v 0) (Ring.v 0 - 0) rfl)
            (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.neg_congr (SFrac.eqv_symm h0)))
        have ena : SFrac.Eqv (SFrac.neg a) (SFrac.add (dyad (zofNat 0) 0) (SFrac.neg a)) :=
          SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [a])
              (-Ring.v 0) (0 + -Ring.v 0) rfl)
            (SFrac.add_congr (SFrac.eqv_symm h0) (SFrac.eqv_refl _))
        have hd₁ : le (SFrac.add a (SFrac.neg (dyad (zofNat 0) 0))) (dyadic (m + 1)) :=
          le_trans (le_congr ea (SFrac.eqv_refl _) hneg) (dyadic_nonneg _)
        have hd₂ : le (SFrac.add (dyad (zofNat 0) 0) (SFrac.neg a)) (dyadic (m + 1)) :=
          le_congr ena (SFrac.eqv_refl _) hlow
        have hc := close_dexp_dexp hb (k := apxW w m) (N₂ := m + 2) hU₀ (apxVal_le hb w m)
          hd₁ hd₂ (lip_bound hb M) (SFrac.mul_nonneg (dyadic_nonneg _) (ofNat_nonneg _))
        le_congr' (add_congr hone (eqv_refl _)) (eqv_refl _) hc.1)
  le_of_sub_le_zero (le_of_le_add_slack (e := SFrac.zero) (C' + C) fun m =>
    le_trans' (le_congr' (Ring.eqv_of_check cring
        (Ring.env cring [one, apxVal hb w m, expR hb w])
        ((Ring.v 0 - Ring.v 1) + (Ring.v 1 - Ring.v 2)) (Ring.v 0 - Ring.v 2) rfl)
      (eqv_symm (ofRat_add _ _))
      (add_le_add' (side m) (close_apxVal_expR hb w m).1))
    ((le_ofRat_iff _ _).2 (le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (ofNat_add_mul C' C (dyadic m)) (SFrac.eqv_symm (SFrac.zero_add _)))
      (add_le_add (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ m)) (ofNat_nonneg C'))
        (SFrac.mul_le_mul_of_nonneg_right (dyadic_anti (Nat.le_succ m)) (ofNat_nonneg C))))))

/-- `E(1/2ᵏ)` is level `k` of the tower of `b`. -/
theorem expR_dyadic (k : Nat) : Eqv (expR hb (ofRat (dyadic k))) (tower b k) :=
  Eq.subst (motive := fun q => Eqv (expR hb (ofRat q)) (tower b k)) (dyadic_eq_dyad k).symm
    (eqv_trans (expR_dyad hb (zofNat 1) k) (eqv_trans (dexp_ofNat hb 1 k) (pow_one _)))

/-- `E(0) = 1`. -/
theorem expR_zero : Eqv (expR hb zero) one :=
  eqv_trans (expR_congr hb ((ofRat_eqv_iff SFrac.zero (dyad (zofNat 0) 0)).2 rfl))
    (eqv_trans (expR_dyad hb (zofNat 0) 0)
    (dexp_zero hb 0))

/-- `E(1) = b`. -/
theorem expR_one : Eqv (expR hb one) b :=
  eqv_trans (expR_congr hb ((ofRat_eqv_iff SFrac.one (dyad (zofNat 1) 0)).2 rfl))
    (eqv_trans (expR_dyad hb (zofNat 1) 0)
    (dexp_one hb))

/-- **Means to means on all reals:** an arithmetic mean goes to a geometric mean. -/
theorem mid_expR {a c m : Real} (h : Mid Eqv add a c m) :
    Mid Eqv mul (expR hb a) (expR hb c) (expR hb m) :=
  eqv_trans (eqv_symm (expR_add hb m m)) (eqv_trans (expR_congr hb h) (expR_add hb a c))

/-- For `b > 1` and `z > 0`, `E(z) > 1`. -/
theorem one_lt_expR (hb' : Lt one b) (z : Real) (hz : Pos z) : Lt one (expR hb z) :=
  let ⟨k, hk⟩ := exists_dyadic_lt_of_pos hz
  let w := add z (neg (ofRat (dyadic k)))
  have hw : NonNeg w := nonNeg_of_pos hk
  have ez : Eqv z (add (ofRat (dyadic k)) w) :=
    Ring.eqv_of_check cring (Ring.env cring [z, ofRat (dyadic k)]) (Ring.v 0)
      (Ring.v 1 + (Ring.v 0 - Ring.v 1)) rfl
  have e1 : Eqv (expR hb z) (mul (tower b k) (expR hb w)) :=
    eqv_trans (expR_congr hb ez) (eqv_trans (expR_add hb _ _)
      (mul_congr (expR_dyadic hb k) (eqv_refl _)))
  have hle : Le (tower b k) (mul (tower b k) (expR hb w)) :=
    le_congr' (mul_one _) (eqv_refl _)
      (mul_le_mul_of_nonNeg_left (one_le_expR hb w hw) (tower_nonneg (nonNeg_of_le nonNeg_one hb) k))
  lt_of_lt_of_le' (one_lt_tower hb' k) (le_congr' (eqv_refl _) (eqv_symm e1) hle)

/-- **For `b > 1`, scale addressing is strictly increasing.** -/
theorem expR_lt (hb' : Lt one b) {x y : Real} (h : Lt x y) : Lt (expR hb x) (expR hb y) :=
  let z := add y (neg x)
  have ey : Eqv y (add x z) :=
    Ring.eqv_of_check cring (Ring.env cring [x, y]) (Ring.v 1) (Ring.v 0 + (Ring.v 1 - Ring.v 0)) rfl
  have e : Eqv (expR hb y) (mul (expR hb x) (expR hb z)) :=
    eqv_trans (expR_congr hb ey) (expR_add hb x z)
  pos_congr (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [expR hb x, expR hb z])
      (Ring.v 0 * (Ring.v 1 - 1)) (Ring.v 0 * Ring.v 1 - Ring.v 0) rfl)
      (add_congr (eqv_symm e) (eqv_refl _)))
    (pos_mul (expR_pos hb x) (one_lt_expR hb hb' z h))

/-- **For `b > 1`, scale addressing is injective**, by tightness of apartness. -/
theorem eqv_of_expR_eqv (hb' : Lt one b) {x y : Real} (h : Eqv (expR hb x) (expR hb y)) :
    Eqv x y :=
  eqv_of_not_apart fun ha => not_apart_of_eqv h
    (ha.elim (fun hlt => Or.inl (expR_lt hb hb' hlt)) (fun hgt => Or.inr (expR_lt hb hb' hgt)))

end Product

/-- **The normalization `φ²`:** at the tower's points, scale addressing on all reals is module 37's
scale addressing. -/
theorem expR_phi_sq_dyad (k n : Nat) :
    Eqv (expR one_le_phi_sq (ofRat (dyad (zofNat k) n))) (scaleDyad k n) :=
  eqv_trans (expR_dyad one_le_phi_sq (zofNat k) n) (dexp_phi_sq k n)

end Real

end NumberTheory
