import NumberTheory.«32_HalvingSelfRelationIsTheDyadicTower»

/-!
# 33 — The limits of the halving tower are the reals

A real number is a sequence of rationals that is *regular* along the halving tower:
`|xₘ − xₙ| ≤ 1/2ᵐ + 1/2ⁿ` (`Real`). Two reals are equal when, for every `k`, their terms are
eventually within `1/2ᵏ` (`Real.Eqv`); this is an equivalence (`Real.eqv_refl`, `Real.eqv_symm`,
`Real.eqv_trans`) and agrees with Bishop's form `|xₙ − yₙ| ≤ 2/2ⁿ` for all `n`
(`Real.eqv_of_close`, `Real.close_of_eqv`). The reals are a setoid, not a quotient.

* **The limits of the tower.** Every real is equal to a real whose `n`-th term lies on level
  `n + 2` of the tower (`Real.towerSeq`, `Real.towerSeq_eqv`, `Real.towerSeq_atLevel`): the
  tower point within `1/2ⁿ⁺²` of `xₙ₊₂` is computed by division, truncating toward zero
  (`SFrac.nearDyad`), not chosen.
* **The rationals embed faithfully** as constant sequences (`Real.ofRat`, `Real.ofRat_eqv_iff`).
* **Addition and negation** respect equality and satisfy the laws of an abelian group
  (`Real.add_congr`, `Real.neg_congr`, `Real.add_comm`, `Real.add_assoc`, `Real.add_zero`,
  `Real.add_neg`).
* **Multiplication.** Every real has a computed natural bound `B(x)`, the absolute value of the
  numerator of `x₀` plus `2`, with `|xₙ| ≤ B(x)`
  (`Real.bound`, `Real.abs_le_bound`); the product reads both sequences that much further along,
  `(x y)ₙ = x_{n+s} y_{n+s}` with `s` the sum of the bounds (`Real.mul`). It respects equality and
  makes the reals a commutative ring up to equality (`Real.mul_congr`, `Real.mul_comm`,
  `Real.mul_assoc`, `Real.mul_one`, `Real.mul_add`, `Real.zero_ne_one`), and the embedding of the
  rationals respects sums and products (`Real.ofRat_add`, `Real.ofRat_mul`).
* **Dedekind cuts.** A cut is a pair of properties of the rationals, below and above (`Cut`).
  Every real gives a cut (`Real.toCut`): `q` lies below `x` if `q + 1/2ⁿ < xₙ` for some `n`, above
  if `xₙ + 1/2ⁿ < q`. Locatedness uses only the computed order of the rationals, so no choice is
  needed; equal reals have the same cut (`Real.below_of_eqv`, `Real.above_of_eqv`). The converse
  direction, from a cut to computed approximations, would need locatedness as data.

No choice is used: every modulus is the fixed one of the tower. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

namespace SFrac

local infix:50 " ≈q " => Eqv

/-! ## Distance and the dyadic bounds -/

/-- The distance `|a − b|`. -/
def dist (a b : SFrac) : SFrac := abs (add a (neg b))

theorem dist_def (a b : SFrac) : dist a b = abs (add a (neg b)) := rfl

theorem dist_nonneg (a b : SFrac) : le zero (dist a b) := abs_nonneg _

theorem abs_zero : abs zero ≈q zero := abs_unique (le_refl zero) (Or.inl (eqv_refl _))

theorem dist_self (a : SFrac) : dist a a ≈q zero := eqv_trans (abs_congr (add_neg a)) abs_zero

theorem dist_comm (a b : SFrac) : dist a b ≈q dist b a :=
  eqv_trans (eqv_symm (abs_neg _)) (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
    (-(Ring.v 0 - Ring.v 1)) (Ring.v 1 - Ring.v 0) rfl))

theorem dist_congr {a a' b b' : SFrac} (ha : a ≈q a') (hb : b ≈q b') : dist a b ≈q dist a' b' :=
  abs_congr (add_congr ha (neg_congr hb))

/-- The triangle inequality for distances. -/
theorem dist_triangle (a b c : SFrac) : le (dist a c) (add (dist a b) (dist b c)) :=
  le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b, c])
    ((Ring.v 0 - Ring.v 1) + (Ring.v 1 - Ring.v 2)) (Ring.v 0 - Ring.v 2) rfl)) (eqv_refl _)
    (abs_add_le _ _)

theorem dist_add_add (a b c d : SFrac) :
    le (dist (add a b) (add c d)) (add (dist a c) (dist b d)) :=
  le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b, c, d])
    ((Ring.v 0 - Ring.v 2) + (Ring.v 1 - Ring.v 3)) ((Ring.v 0 + Ring.v 1) - (Ring.v 2 + Ring.v 3))
    rfl)) (eqv_refl _) (abs_add_le _ _)

theorem dist_neg (a b : SFrac) : dist (neg a) (neg b) ≈q dist a b :=
  eqv_trans (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
    (-Ring.v 0 - -Ring.v 1) (-(Ring.v 0 - Ring.v 1)) rfl)) (abs_neg _)

theorem abs_eqv_zero {x : SFrac} (h : abs x ≈q zero) : x ≈q zero :=
  (abs_cases x).elim (fun hx => eqv_trans (eqv_symm hx) h)
    (fun hx => eqv_trans (eqv_symm (neg_neg x))
      (eqv_trans (neg_congr (eqv_trans (eqv_symm hx) h)) neg_zero))

theorem eqv_of_dist_eqv_zero {a b : SFrac} (h : dist a b ≈q zero) : a ≈q b :=
  eqv_trans (eqv_symm (sub_add_cancel a b))
    (eqv_trans (add_congr (abs_eqv_zero h) (eqv_refl b)) (zero_add b))

theorem dyadic_succ_lt (n : Nat) : lt (dyadic (n + 1)) (dyadic n) :=
  lt_congr (eqv_refl _) (dyadic_add_dyadic n) (lt_add_of_pos _ (dyadic_pos _))

theorem dyadic_anti {m n : Nat} (h : m ≤ n) : le (dyadic n) (dyadic m) := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (le_of_lt (dyadic_succ_lt _)) ih

/-- Four times `1/2ⁿ`. -/
def four (n : Nat) : SFrac := add (add (dyadic n) (dyadic n)) (add (dyadic n) (dyadic n))

theorem four_succ_succ (k : Nat) : four (k + 2) ≈q dyadic k :=
  eqv_trans (add_congr (dyadic_add_dyadic (k + 1)) (dyadic_add_dyadic (k + 1)))
    (dyadic_add_dyadic k)

theorem four_anti {m n : Nat} (h : m ≤ n) : le (four n) (four m) :=
  have d := dyadic_anti h
  add_le_add (add_le_add d d) (add_le_add d d)

theorem two_le_four (n : Nat) : le (add (dyadic n) (dyadic n)) (four n) :=
  le_add_of_nonneg _ (le_congr (add_zero zero) (eqv_refl _)
    (add_le_add (dyadic_nonneg n) (dyadic_nonneg n)))

/-- A nonnegative rational below every `1/2ᵏ` is zero. -/
theorem eqv_zero_of_le_dyadic {a : SFrac} (h0 : le zero a) (h : ∀ k, le a (dyadic k)) :
    a ≈q zero :=
  match lt_or_le zero a with
  | Or.inr h' => le_antisymm h' h0
  | Or.inl hpos => absurd (lt_of_le_of_lt (dyadic_le hpos)
      (lt_of_le_of_lt (h (a.den + 1)) (dyadic_succ_lt a.den))) (lt_irrefl _)

theorem sub_le_of_le_add {a b c : SFrac} (h : le a (add b c)) : le (add a (neg b)) c :=
  le_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [b, c])
    ((Ring.v 0 + Ring.v 1) - Ring.v 0) (Ring.v 1) rfl) (add_le_add_right (neg b) h)

/-- If `a ≤ b + 1/2ʲ` for every `j`, then `a ≤ b`. -/
theorem le_of_le_add_dyadic {a b : SFrac} (h : ∀ j, le a (add b (dyadic j))) : le a b :=
  match lt_or_le b a with
  | Or.inr h' => h'
  | Or.inl hlt =>
    let ε := add a (neg b)
    absurd (lt_of_le_of_lt (dyadic_le (sub_pos_of_lt hlt))
      (lt_of_le_of_lt (sub_le_of_le_add (h (ε.den + 1))) (dyadic_succ_lt ε.den))) (lt_irrefl _)

/-! ## A near point of a level, computed -/

/-- The quotient of `m · 2ⁿ` by `d`, computed. -/
def nearNat (m d : Nat) (hd : 0 < d) (n : Nat) : Nat := (divModAux d hd (m * 2 ^ n)).1.1

/-- The numerator of a point of level `n` within `1/2ⁿ` of `±m / d`: the quotient of `m · 2ⁿ` by
`d`, with the sign (truncation toward zero, not the nearest point). -/
def nearW (d : Nat) (hd : 0 < d) (n : Nat) : Bool × Nat → Weight
  | (false, m) => zofNat (nearNat m d hd n)
  | (true, m) => zneg (zofNat (nearNat m d hd n))

/-- The numerator of a point of level `n` within `1/2ⁿ` of `p`, computed. -/
def nearDyad (p : SFrac) (n : Nat) : Weight := nearW p.den p.den_pos n (sm p)

/-- `p` lies within `1/2ⁿ` of the computed point `nearDyad p n / 2ⁿ`. -/
theorem dist_nearDyad_le (p : SFrac) (n : Nat) :
    le (dist p (dyad (nearDyad p n) n)) (dyadic n) := by
  have e := eqv_signMag p
  show le (abs (add p (neg (dyad (nearW p.den p.den_pos n (sm p)) n)))) (dyadic n)
  generalize sm p = s at e ⊢
  obtain ⟨b, m⟩ := s
  have hb := le_dyadic_of_divMod p.den_pos (divModAux p.den p.den_pos (m * 2 ^ n)).2.1
    (divModAux p.den p.den_pos (m * 2 ^ n)).2.2
  cases b with
  | false => exact le_congr (abs_congr (add_congr (eqv_symm e) (eqv_refl _))) (eqv_refl _) hb
  | true =>
    refine le_congr ?_ (eqv_refl _) hb
    let a : SFrac := ⟨zofNat m, p.den, p.den_pos⟩
    let c : SFrac := dyad (zofNat (nearNat m p.den p.den_pos n)) n
    have ring : add (neg a) (neg (neg c)) ≈q neg (add a (neg c)) :=
      Ring.eqv_of_check cring (Ring.env cring [a, c]) (-Ring.v 0 - -Ring.v 1)
        (-(Ring.v 0 - Ring.v 1)) rfl
    exact eqv_trans (eqv_symm (abs_neg _))
      (abs_congr (eqv_trans (eqv_symm ring) (add_congr (eqv_symm e) (eqv_refl _))))

/-! ## Multiplication and bounds -/

theorem sub_nonneg_of_le {a b : SFrac} (h : le a b) : le zero (add b (neg a)) :=
  le_congr (add_neg a) (eqv_refl _) (add_le_add_right (neg a) h)

theorem le_of_sub_nonneg {a b : SFrac} (h : le zero (add b (neg a))) : le a b :=
  le_congr (zero_add a) (sub_add_cancel b a) (add_le_add_right a h)

theorem mul_le_mul_of_nonneg_right {a a' b : SFrac} (h : le a a') (hb : le zero b) :
    le (mul a b) (mul a' b) :=
  le_of_sub_nonneg (le_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [a, a', b])
    ((Ring.v 1 - Ring.v 0) * Ring.v 2) (Ring.v 1 * Ring.v 2 - Ring.v 0 * Ring.v 2) rfl)
    (mul_nonneg (sub_nonneg_of_le h) hb))

theorem mul_le_mul_nonneg {a a' b b' : SFrac} (h₁ : le a a') (h₂ : le b b') (ha : le zero a)
    (hb' : le zero b') : le (mul a b) (mul a' b') :=
  le_trans (le_congr (mul_comm b a) (mul_comm b' a) (mul_le_mul_of_nonneg_right h₂ ha))
    (mul_le_mul_of_nonneg_right h₁ hb')

/-- The distance between two products, bounded by the distances between the factors. -/
theorem dist_mul_le {p q p' q' B C : SFrac} (hp : le (abs p) B) (hq' : le (abs q') C) :
    le (dist (mul p q) (mul p' q')) (add (mul B (dist q q')) (mul C (dist p p'))) :=
  le_trans (le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [p, q, p', q'])
      (Ring.v 0 * (Ring.v 1 - Ring.v 3) + Ring.v 3 * (Ring.v 0 - Ring.v 2))
      (Ring.v 0 * Ring.v 1 - Ring.v 2 * Ring.v 3) rfl)) (eqv_refl _) (abs_add_le _ _))
    (add_le_add
      (le_congr (eqv_symm (abs_mul _ _)) (eqv_refl _)
        (mul_le_mul_nonneg hp (le_refl _) (abs_nonneg _) (dist_nonneg _ _)))
      (le_congr (eqv_symm (abs_mul _ _)) (eqv_refl _)
        (mul_le_mul_nonneg hq' (le_refl _) (abs_nonneg _) (dist_nonneg _ _))))

/-- A natural number as a rational. -/
def ofNat (n : Nat) : SFrac := ofInt (zofNat n)

theorem ofNat_nonneg (n : Nat) : le zero (ofNat n) := (le_zero_iff _).2 (Nat.zero_le _)

theorem ofNat_add (a b : Nat) : ofNat (a + b) ≈q add (ofNat a) (ofNat b) :=
  have h : ofNat (a + b) ≈q ofInt (zadd (zofNat a) (zofNat b)) :=
    isometric_scale (isometric_of_eq rfl rfl) 1
  eqv_trans h (ofInt_zadd _ _)

theorem ofNat_mul (a b : Nat) : ofNat (a * b) ≈q mul (ofNat a) (ofNat b) :=
  eqv_symm (eqv_trans (eqv_of_eq (q := ofInt (zmul (zofNat a) (zofNat b))) (fun _ => rfl) rfl)
    (isometric_scale (zofNat_mul a b) 1))

/-- If `c ≤ 2ˢ`, then `c / 2ⁿ⁺ˢ ≤ 1 / 2ⁿ`. -/
theorem mul_dyadic_le {c s : Nat} (hc : c ≤ 2 ^ s) (n : Nat) :
    le (mul (ofNat c) (dyadic (n + s))) (dyadic n) := by
  show (c * 1 + 0 * 0) * 2 ^ n + 0 * (1 * 2 ^ (n + s)) ≤
    1 * (1 * 2 ^ (n + s)) + (c * 0 + 0 * 1) * 2 ^ n
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul, Nat.add_zero,
    Nat.add_zero, Nat.add_zero, Nat.one_mul, Nat.one_mul, ← two_pow_add n s, Nat.mul_comm c]
  exact Nat.mul_le_mul_left _ hc

/-- `c · 4/2ⁿ ≤ 4/2ᴺ` once `n ≥ N + c`. -/
theorem mul_four_le {c n N : Nat} (h : N + c ≤ n) : le (mul (ofNat c) (four n)) (four N) :=
  have hd : le (mul (ofNat c) (dyadic n)) (dyadic N) :=
    le_trans (mul_le_mul_nonneg (le_refl _) (dyadic_anti h) (ofNat_nonneg c) (dyadic_nonneg _))
      (mul_dyadic_le (le_two_pow c) N)
  le_congr (eqv_symm (Ring.eqv_of_check cring (Ring.env cring [ofNat c, dyadic n])
      (Ring.v 0 * ((Ring.v 1 + Ring.v 1) + (Ring.v 1 + Ring.v 1)))
      ((Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1))
      rfl)) (eqv_refl _) (add_le_add (add_le_add hd hd) (add_le_add hd hd))

/-! ## Room below a strict inequality -/

theorem lt_of_lt_of_lt {a b c : SFrac} (h₁ : lt a b) (h₂ : lt b c) : lt a c :=
  lt_of_lt_of_le h₁ (le_of_lt h₂)

theorem lt_of_add_lt_add_right {a b : SFrac} (c : SFrac) (h : lt (add a c) (add b c)) : lt a b :=
  fun h' => h (add_le_add_right c h')

theorem le_add_of_dist_le {a b c : SFrac} (h : le (dist a b) c) : le a (add c b) :=
  le_add_of_sub_le (le_trans (le_abs _) h)

/-- A strict inequality leaves room for some `1/2ʲ`. -/
theorem exists_room {a b : SFrac} (h : lt a b) : ∃ j, lt (add a (dyadic j)) b :=
  let ε := add b (neg a)
  ⟨ε.den + 1, lt_of_lt_of_le (add_lt_add_left a (dyadic_succ_lt ε.den))
    (le_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [a, b])
      (Ring.v 0 + (Ring.v 1 - Ring.v 0)) (Ring.v 1) rfl)
      (add_le_add_left a (dyadic_le (sub_pos_of_lt h))))⟩

end SFrac

/-! ## The reals -/

open SFrac in
/-- A real number: a sequence of rationals regular along the halving tower,
`|xₘ − xₙ| ≤ 1/2ᵐ + 1/2ⁿ`. -/
structure Real where
  seq : Nat → SFrac
  reg : ∀ m n, le (dist (seq m) (seq n)) (add (dyadic m) (dyadic n))

namespace Real

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

/-- Equality of reals: for every `k`, the terms are eventually within `1/2ᵏ`. -/
def Eqv (x y : Real) : Prop := ∀ k, ∃ N, ∀ n, N ≤ n → le (dist (x.seq n) (y.seq n)) (dyadic k)

theorem eqv_def (x y : Real) :
    Eqv x y = ∀ k, ∃ N, ∀ n, N ≤ n → le (dist (x.seq n) (y.seq n)) (dyadic k) := rfl

theorem eqv_refl (x : Real) : Eqv x x := fun k =>
  ⟨0, fun _ _ => le_congr (eqv_symm (dist_self _)) (SFrac.eqv_refl _) (dyadic_nonneg k)⟩

theorem eqv_symm {x y : Real} (h : Eqv x y) : Eqv y x := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => le_congr (dist_comm _ _) (SFrac.eqv_refl _) (hN n hn)⟩

theorem eqv_trans {x y z : Real} (h₁ : Eqv x y) (h₂ : Eqv y z) : Eqv x z := fun k =>
  let ⟨N₁, hN₁⟩ := h₁ (k + 1)
  let ⟨N₂, hN₂⟩ := h₂ (k + 1)
  ⟨N₁ + N₂, fun n hn => le_trans (dist_triangle _ (y.seq n) _)
    (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic k)
      (add_le_add (hN₁ n (Nat.le_trans (Nat.le_add_right _ _) hn))
        (hN₂ n (Nat.le_trans (Nat.le_add_left _ _) hn))))⟩

/-- Terms equal at every index give equal reals. -/
theorem eqv_of_pointwise {x y : Real} (h : ∀ n, x.seq n ≈q y.seq n) : Eqv x y := fun k =>
  ⟨0, fun n _ => le_congr (SFrac.eqv_symm (SFrac.eqv_trans (dist_congr (h n) (SFrac.eqv_refl _))
    (dist_self _))) (SFrac.eqv_refl _) (dyadic_nonneg k)⟩

/-- Terms within `4/2ⁿ` at every index give equal reals. -/
theorem eqv_of_close4 {x y : Real} (h : ∀ n, le (dist (x.seq n) (y.seq n)) (four n)) :
    Eqv x y := fun k =>
  ⟨k + 2, fun n hn => le_trans (h n) (le_congr (SFrac.eqv_refl _) (four_succ_succ k)
    (four_anti hn))⟩

/-- Bishop's form implies equality: `|xₙ − yₙ| ≤ 2/2ⁿ` for all `n`. -/
theorem eqv_of_close {x y : Real}
    (h : ∀ n, le (dist (x.seq n) (y.seq n)) (add (dyadic n) (dyadic n))) : Eqv x y :=
  eqv_of_close4 fun n => le_trans (h n) (two_le_four n)

/-- Equality implies Bishop's form: `|xₙ − yₙ| ≤ 2/2ⁿ` for all `n`. -/
theorem close_of_eqv {x y : Real} (h : Eqv x y) (n : Nat) :
    le (dist (x.seq n) (y.seq n)) (add (dyadic n) (dyadic n)) :=
  le_of_le_add_dyadic fun j =>
    let ⟨N, hN⟩ := h (j + 2)
    let m := N + (j + 2)
    have hm : le (dyadic m) (dyadic (j + 2)) := dyadic_anti (Nat.le_add_left _ _)
    have h1 := x.reg n m
    have h2 := hN m (Nat.le_add_right _ _)
    have h3 := y.reg m n
    -- |xₙ − yₙ| ≤ (dₙ + dₘ) + d_{j+2} + (dₘ + dₙ) ≤ 2dₙ + 3d_{j+2} ≤ 2dₙ + dⱼ
    have tri : le (dist (x.seq n) (y.seq n))
        (add (add (dist (x.seq n) (x.seq m)) (dist (x.seq m) (y.seq m)))
          (dist (y.seq m) (y.seq n))) :=
      le_trans (dist_triangle _ (y.seq m) _)
        (add_le_add_right _ (dist_triangle _ (x.seq m) _))
    let D := dyadic n
    let E := dyadic (j + 2)
    have bound : le (add (add (add D (dyadic m)) E) (add (dyadic m) D))
        (add (add D D) (add (add E E) E)) :=
      le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [D, E])
          (((Ring.v 0 + Ring.v 1) + Ring.v 1) + (Ring.v 1 + Ring.v 0))
          ((Ring.v 0 + Ring.v 0) + ((Ring.v 1 + Ring.v 1) + Ring.v 1)) rfl)
        (add_le_add (add_le_add (add_le_add (le_refl D) hm) (le_refl E))
          (add_le_add hm (le_refl D)))
    have three : le (add (add E E) E) (dyadic j) :=
      le_trans (le_add_of_nonneg _ (dyadic_nonneg (j + 2)))
        (le_congr (Ring.eqv_of_check cring (Ring.env cring [E])
            ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0))
            (((Ring.v 0 + Ring.v 0) + Ring.v 0) + Ring.v 0)
            rfl) (four_succ_succ j) (le_refl (four (j + 2))))
    le_trans tri (le_trans (add_le_add (add_le_add h1 h2) h3)
      (le_trans bound (add_le_add_left _ three)))

/-! ## The rationals embed -/

/-- A rational as a constant sequence. -/
def ofRat (p : SFrac) : Real :=
  ⟨fun _ => p, fun m n => le_congr (SFrac.eqv_symm (SFrac.eqv_trans (dist_self p)
    (SFrac.eqv_refl _))) (SFrac.eqv_refl _) (le_congr (add_zero zero) (SFrac.eqv_refl _)
      (add_le_add (dyadic_nonneg m) (dyadic_nonneg n)))⟩

/-- The rationals embed faithfully. -/
theorem ofRat_eqv_iff (p q : SFrac) : Eqv (ofRat p) (ofRat q) ↔ p ≈q q :=
  ⟨fun h => eqv_of_dist_eqv_zero (eqv_zero_of_le_dyadic (dist_nonneg _ _) fun k =>
      let ⟨N, hN⟩ := h k
      hN N (Nat.le_refl _)),
   fun h => eqv_of_pointwise fun _ => h⟩

/-! ## The limits of the halving tower -/

/-- The tower sequence of a real: its `n`-th term is the computed point of level `n + 2` within
`1/2ⁿ⁺²` of `x_{n+2}` (`SFrac.nearDyad`). -/
def towerSeq (x : Real) : Real :=
  ⟨fun n => dyad (nearDyad (x.seq (n + 2)) (n + 2)) (n + 2), fun m n => by
    let ym := dyad (nearDyad (x.seq (m + 2)) (m + 2)) (m + 2)
    let yn := dyad (nearDyad (x.seq (n + 2)) (n + 2)) (n + 2)
    have h1 : le (dist ym (x.seq (m + 2))) (dyadic (m + 2)) :=
      le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_nearDyad_le _ _)
    have h2 := x.reg (m + 2) (n + 2)
    have h3 : le (dist (x.seq (n + 2)) yn) (dyadic (n + 2)) := dist_nearDyad_le _ _
    have tri : le (dist ym yn)
        (add (dist ym (x.seq (m + 2))) (add (dist (x.seq (m + 2)) (x.seq (n + 2)))
          (dist (x.seq (n + 2)) yn))) :=
      le_trans (dist_triangle _ (x.seq (m + 2)) _) (add_le_add_left _ (dist_triangle _ _ _))
    let A := dyadic (m + 2)
    let B := dyadic (n + 2)
    have e : add A (add (add A B) B) ≈q add (add A A) (add B B) :=
      Ring.eqv_of_check cring (Ring.env cring [A, B])
        (Ring.v 0 + ((Ring.v 0 + Ring.v 1) + Ring.v 1))
        ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 1)) rfl
    exact le_trans tri (le_trans (add_le_add h1 (add_le_add h2 h3))
      (le_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _)
        (add_le_add (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (m + 1))) (SFrac.eqv_refl _)
            (le_of_lt (dyadic_succ_lt m)))
          (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (n + 1))) (SFrac.eqv_refl _)
            (le_of_lt (dyadic_succ_lt n))))))⟩

/-- Every term of the tower sequence lies on the tower, at level `n + 2`. -/
theorem towerSeq_atLevel (x : Real) (n : Nat) : AtLevel (n + 2) ((towerSeq x).seq n) :=
  atLevel_dyad _ _

/-- Every real is the limit of its tower sequence. -/
theorem towerSeq_eqv (x : Real) : Eqv (towerSeq x) x :=
  eqv_of_close4 fun n =>
    have h1 : le (dist ((towerSeq x).seq n) (x.seq (n + 2))) (dyadic (n + 2)) :=
      le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_nearDyad_le _ _)
    have h2 := x.reg (n + 2) n
    let D := dyadic n
    have a2 : le (dyadic (n + 2)) D := dyadic_anti (Nat.le_add_right n 2)
    have three_le_four : le (add D (add D D)) (four n) :=
      le_trans (le_add_of_nonneg _ (dyadic_nonneg n))
        (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [D])
          ((Ring.v 0 + (Ring.v 0 + Ring.v 0)) + Ring.v 0)
          ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) rfl) (le_refl _))
    le_trans (dist_triangle _ (x.seq (n + 2)) _)
      (le_trans (add_le_add h1 h2)
        (le_trans (add_le_add a2 (add_le_add a2 (le_refl D))) three_le_four))

/-! ## Addition and negation -/

/-- The sum of two reals: `(x + y)ₙ = x_{n+1} + y_{n+1}`. -/
def add (x y : Real) : Real :=
  ⟨fun n => SFrac.add (x.seq (n + 1)) (y.seq (n + 1)), fun m n =>
    le_trans (dist_add_add _ _ _ _)
      (le_trans (add_le_add (x.reg (m + 1) (n + 1)) (y.reg (m + 1) (n + 1)))
        (le_congr (SFrac.eqv_refl _)
          (SFrac.eqv_trans (Ring.eqv_of_check cring
              (Ring.env cring [dyadic (m + 1), dyadic (n + 1)])
              ((Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 1))
              ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 1)) rfl)
            (SFrac.add_congr (dyadic_add_dyadic m) (dyadic_add_dyadic n)))
          (le_refl _)))⟩

/-- The negative of a real. -/
def neg (x : Real) : Real :=
  ⟨fun n => SFrac.neg (x.seq n), fun m n =>
    le_congr (SFrac.eqv_symm (dist_neg _ _)) (SFrac.eqv_refl _) (x.reg m n)⟩

/-- Zero. -/
def zero : Real := ofRat SFrac.zero

theorem add_congr {x x' y y' : Real} (hx : Eqv x x') (hy : Eqv y y') :
    Eqv (add x y) (add x' y') := fun k =>
  let ⟨N₁, h₁⟩ := hx (k + 1)
  let ⟨N₂, h₂⟩ := hy (k + 1)
  ⟨N₁ + N₂, fun n hn => le_trans (dist_add_add _ _ _ _)
    (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic k)
      (add_le_add (h₁ (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn)))
        (h₂ (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn)))))⟩

theorem neg_congr {x y : Real} (h : Eqv x y) : Eqv (neg x) (neg y) := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => le_congr (SFrac.eqv_symm (dist_neg _ _)) (SFrac.eqv_refl _) (hN n hn)⟩

theorem add_comm (x y : Real) : Eqv (add x y) (add y x) :=
  eqv_of_pointwise fun _ => SFrac.add_comm _ _

theorem add_neg (x : Real) : Eqv (add x (neg x)) zero :=
  eqv_of_pointwise fun _ => SFrac.add_neg _

theorem add_zero (x : Real) : Eqv (add x zero) x :=
  eqv_of_close4 fun n =>
    le_trans (le_congr (dist_congr (SFrac.eqv_symm (SFrac.add_zero _)) (SFrac.eqv_refl _))
      (SFrac.eqv_refl _) (x.reg (n + 1) n))
      (le_trans (add_le_add (dyadic_anti (Nat.le_succ n)) (le_refl _)) (two_le_four n))

theorem add_assoc (x y z : Real) : Eqv (add (add x y) z) (add x (add y z)) :=
  eqv_of_close4 fun n =>
    have e : SFrac.add (SFrac.add (SFrac.add (x.seq (n + 2)) (y.seq (n + 2))) (z.seq (n + 1)))
        (SFrac.neg (SFrac.add (x.seq (n + 1)) (SFrac.add (y.seq (n + 2)) (z.seq (n + 2))))) ≈q
        SFrac.add (SFrac.add (x.seq (n + 2)) (SFrac.neg (x.seq (n + 1))))
          (SFrac.add (z.seq (n + 1)) (SFrac.neg (z.seq (n + 2)))) :=
      Ring.eqv_of_check cring
        (Ring.env cring [x.seq (n + 2), y.seq (n + 2), z.seq (n + 1), x.seq (n + 1), z.seq (n + 2)])
        (((Ring.v 0 + Ring.v 1) + Ring.v 2) - (Ring.v 3 + (Ring.v 1 + Ring.v 4)))
        ((Ring.v 0 - Ring.v 3) + (Ring.v 2 - Ring.v 4)) rfl
    have a1 : le (dyadic (n + 1)) (dyadic n) := dyadic_anti (Nat.le_succ n)
    have a2 : le (dyadic (n + 2)) (dyadic n) := dyadic_anti (Nat.le_add_right n 2)
    le_trans (le_congr (abs_congr (SFrac.eqv_symm e)) (SFrac.eqv_refl _) (abs_add_le _ _))
      (add_le_add (le_trans (x.reg (n + 2) (n + 1)) (add_le_add a2 a1))
        (le_trans (z.reg (n + 1) (n + 2)) (add_le_add a1 a2)))

/-! ## Multiplication -/

theorem four_nonneg (n : Nat) : le SFrac.zero (four n) :=
  le_trans (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
    (add_le_add (dyadic_nonneg n) (dyadic_nonneg n))) (two_le_four n)

theorem dyadic_add_nonneg (m n : Nat) : le SFrac.zero (SFrac.add (dyadic m) (dyadic n)) :=
  le_congr (SFrac.add_zero _) (SFrac.eqv_refl _) (add_le_add (dyadic_nonneg m) (dyadic_nonneg n))

/-- Terms of equal reals at indices `≥ n` are within `4/2ⁿ`. -/
theorem dist_le_four {x y : Real} (h : Eqv x y) {i j n : Nat} (hi : n ≤ i) (hj : n ≤ j) :
    le (dist (x.seq i) (y.seq j)) (four n) :=
  le_trans (dist_triangle _ (x.seq j) _)
    (add_le_add (le_trans (x.reg i j) (add_le_add (dyadic_anti hi) (dyadic_anti hj)))
      (le_trans (close_of_eqv h j) (add_le_add (dyadic_anti hj) (dyadic_anti hj))))

/-- Reals whose terms are within a constant times `4/2ⁿ` are equal. -/
theorem eqv_of_const_four {u v : Real} (c : Nat)
    (h : ∀ n, le (dist (u.seq n) (v.seq n)) (SFrac.mul (ofNat c) (four n))) : Eqv u v := fun k =>
  ⟨(k + 2) + c, fun n hn => le_trans (h n)
    (le_congr (SFrac.eqv_refl _) (four_succ_succ k) (mul_four_le hn))⟩

/-- A natural bound for a real: the absolute value of the numerator of `x₀`, plus `2`. -/
def bound (x : Real) : Nat := (sm (x.seq 0)).2 + 2

theorem bound_def (x : Real) : bound x = (sm (x.seq 0)).2 + 2 := rfl

/-- Every term of a real lies within its bound. -/
theorem abs_le_bound (x : Real) (n : Nat) : le (abs (x.seq n)) (ofNat (bound x)) :=
  have h0 : le (abs (x.seq 0)) (ofNat (sm (x.seq 0)).2) := le_ofNat_num (abs (x.seq 0))
  have d0 : dyadic 0 ≈q SFrac.one := rfl
  have hd : le (dist (x.seq n) (x.seq 0)) (SFrac.add SFrac.one SFrac.one) :=
    le_trans (x.reg n 0) (le_congr (SFrac.eqv_refl _) (SFrac.add_congr d0 d0)
      (add_le_add (dyadic_anti (Nat.zero_le n)) (le_refl _)))
  have tri : le (abs (x.seq n)) (SFrac.add (abs (x.seq 0)) (dist (x.seq n) (x.seq 0))) :=
    le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [x.seq 0, x.seq n])
      (Ring.v 0 + (Ring.v 1 - Ring.v 0)) (Ring.v 1) rfl)) (SFrac.eqv_refl _) (abs_add_le _ _)
  have two : ofNat 2 ≈q SFrac.add SFrac.one SFrac.one := rfl
  le_trans tri (le_congr (SFrac.eqv_refl _) (SFrac.eqv_symm (SFrac.eqv_trans (ofNat_add _ 2)
    (SFrac.add_congr (SFrac.eqv_refl _) two))) (add_le_add h0 hd))

/-- How far along both sequences a product reads. -/
def mulShift (x y : Real) : Nat := bound x + bound y

/-- The product of two reals: `(x y)ₙ = x_{n+s} y_{n+s}` with `s` the sum of the bounds. -/
def mul (x y : Real) : Real :=
  ⟨fun n => SFrac.mul (x.seq (n + mulShift x y)) (y.seq (n + mulShift x y)), fun m n => by
    let s := mulShift x y
    let Bx := ofNat (bound x)
    let By := ofNat (bound y)
    let A := dyadic (m + s)
    let A' := dyadic (n + s)
    have key := dist_mul_le (q := y.seq (m + s)) (p' := x.seq (n + s))
      (abs_le_bound x (m + s)) (abs_le_bound y (n + s))
    have h1 : le (SFrac.mul Bx (dist (y.seq (m + s)) (y.seq (n + s))))
        (SFrac.mul Bx (SFrac.add A A')) :=
      mul_le_mul_nonneg (le_refl _) (y.reg _ _) (ofNat_nonneg _) (dyadic_add_nonneg _ _)
    have h2 : le (SFrac.mul By (dist (x.seq (m + s)) (x.seq (n + s))))
        (SFrac.mul By (SFrac.add A A')) :=
      mul_le_mul_nonneg (le_refl _) (x.reg _ _) (ofNat_nonneg _) (dyadic_add_nonneg _ _)
    have e : SFrac.add (SFrac.mul Bx (SFrac.add A A')) (SFrac.mul By (SFrac.add A A')) ≈q
        SFrac.add (SFrac.mul (ofNat s) A) (SFrac.mul (ofNat s) A') :=
      SFrac.eqv_trans (Ring.eqv_of_check cring (Ring.env cring [Bx, By, A, A'])
          (Ring.v 0 * (Ring.v 2 + Ring.v 3) + Ring.v 1 * (Ring.v 2 + Ring.v 3))
          ((Ring.v 0 + Ring.v 1) * Ring.v 2 + (Ring.v 0 + Ring.v 1) * Ring.v 3) rfl)
        (SFrac.add_congr (SFrac.mul_congr (SFrac.eqv_symm (ofNat_add _ _)) (SFrac.eqv_refl _))
          (SFrac.mul_congr (SFrac.eqv_symm (ofNat_add _ _)) (SFrac.eqv_refl _)))
    exact le_trans key (le_trans (add_le_add h1 h2) (le_congr (SFrac.eqv_symm e)
      (SFrac.eqv_refl _) (add_le_add (mul_dyadic_le (le_two_pow s) m)
        (mul_dyadic_le (le_two_pow s) n))))⟩

/-- One. -/
def one : Real := ofRat SFrac.one

theorem mul_congr {x x' y y' : Real} (hx : Eqv x x') (hy : Eqv y y') :
    Eqv (mul x y) (mul x' y') :=
  eqv_of_const_four (bound x + bound y') fun n =>
    have key := dist_mul_le (q := y.seq (n + mulShift x y)) (p' := x'.seq (n + mulShift x' y'))
      (abs_le_bound x _) (abs_le_bound y' _)
    have hq := dist_le_four hy (Nat.le_add_right n (mulShift x y))
      (Nat.le_add_right n (mulShift x' y'))
    have hp := dist_le_four hx (Nat.le_add_right n (mulShift x y))
      (Nat.le_add_right n (mulShift x' y'))
    le_trans key (le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.mul_congr (ofNat_add _ _) (SFrac.eqv_refl _))
        (Ring.eqv_of_check cring (Ring.env cring [ofNat (bound x), ofNat (bound y'), four n])
          ((Ring.v 0 + Ring.v 1) * Ring.v 2) (Ring.v 0 * Ring.v 2 + Ring.v 1 * Ring.v 2) rfl)))
      (add_le_add (mul_le_mul_nonneg (le_refl _) hq (ofNat_nonneg _) (four_nonneg n))
        (mul_le_mul_nonneg (le_refl _) hp (ofNat_nonneg _) (four_nonneg n))))

theorem mul_comm (x y : Real) : Eqv (mul x y) (mul y x) :=
  eqv_of_pointwise fun n => by
    show SFrac.mul (x.seq (n + (bound x + bound y))) (y.seq (n + (bound x + bound y))) ≈q
      SFrac.mul (y.seq (n + (bound y + bound x))) (x.seq (n + (bound y + bound x)))
    rw [Nat.add_comm (bound y) (bound x)]
    exact SFrac.mul_comm _ _

theorem mul_one (x : Real) : Eqv (mul x one) x :=
  eqv_of_close4 fun n =>
    le_trans (le_congr (dist_congr (SFrac.eqv_symm (SFrac.mul_one _)) (SFrac.eqv_refl _))
      (SFrac.eqv_refl _) (x.reg (n + mulShift x one) n))
      (le_trans (add_le_add (dyadic_anti (Nat.le_add_right n _)) (le_refl _)) (two_le_four n))

theorem mul_assoc (x y z : Real) : Eqv (mul (mul x y) z) (mul x (mul y z)) := by
  let Bx := ofNat (bound x)
  let By := ofNat (bound y)
  let Bz := ofNat (bound z)
  refine eqv_of_const_four (bound x * bound y + bound x * bound z + bound y * bound z) fun n => ?_
  let t := mulShift (mul x y) z
  let s₁ := mulShift x y
  let t' := mulShift x (mul y z)
  let s₂ := mulShift y z
  let a := n + t + s₁
  let b := n + t
  let c := n + t'
  let e := n + t' + s₂
  have ha : n ≤ a := Nat.le_trans (Nat.le_add_right n t) (Nat.le_add_right _ _)
  have hb : n ≤ b := Nat.le_add_right n t
  have hc : n ≤ c := Nat.le_add_right n t'
  have he : n ≤ e := Nat.le_trans (Nat.le_add_right n t') (Nat.le_add_right _ _)
  have reassoc : dist ((mul (mul x y) z).seq n) ((mul x (mul y z)).seq n) ≈q
      dist (SFrac.mul (x.seq a) (SFrac.mul (y.seq a) (z.seq b)))
        (SFrac.mul (x.seq c) (SFrac.mul (y.seq e) (z.seq e))) :=
    dist_congr (SFrac.mul_assoc _ _ _) (SFrac.eqv_refl _)
  have hyz : le (abs (SFrac.mul (y.seq e) (z.seq e))) (SFrac.mul By Bz) :=
    le_congr (SFrac.eqv_symm (abs_mul _ _)) (SFrac.eqv_refl _)
      (mul_le_mul_nonneg (abs_le_bound y e) (abs_le_bound z e) (abs_nonneg _) (ofNat_nonneg _))
  have outer := dist_mul_le (q := SFrac.mul (y.seq a) (z.seq b)) (p' := x.seq c)
    (abs_le_bound x a) hyz
  have inner := dist_mul_le (q := z.seq b) (p' := y.seq e) (abs_le_bound y a) (abs_le_bound z e)
  let F := four n
  have dz := dist_le_four (eqv_refl z) hb he
  have dy := dist_le_four (eqv_refl y) ha he
  have dx := dist_le_four (eqv_refl x) ha hc
  have hinner : le (dist (SFrac.mul (y.seq a) (z.seq b)) (SFrac.mul (y.seq e) (z.seq e)))
      (SFrac.add (SFrac.mul By F) (SFrac.mul Bz F)) :=
    le_trans inner (add_le_add (mul_le_mul_nonneg (le_refl _) dz (ofNat_nonneg _) (four_nonneg n))
      (mul_le_mul_nonneg (le_refl _) dy (ofNat_nonneg _) (four_nonneg n)))
  have nonnegI : le SFrac.zero (SFrac.add (SFrac.mul By F) (SFrac.mul Bz F)) :=
    le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
      (add_le_add (mul_nonneg (ofNat_nonneg _) (four_nonneg n))
        (mul_nonneg (ofNat_nonneg _) (four_nonneg n)))
  have total : le (dist (SFrac.mul (x.seq a) (SFrac.mul (y.seq a) (z.seq b)))
      (SFrac.mul (x.seq c) (SFrac.mul (y.seq e) (z.seq e))))
      (SFrac.add (SFrac.mul Bx (SFrac.add (SFrac.mul By F) (SFrac.mul Bz F)))
        (SFrac.mul (SFrac.mul By Bz) F)) :=
    le_trans outer (add_le_add (mul_le_mul_nonneg (le_refl _) hinner (ofNat_nonneg _) nonnegI)
      (mul_le_mul_nonneg (le_refl _) dx (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
        (four_nonneg n)))
  have econst : ofNat (bound x * bound y + bound x * bound z + bound y * bound z) ≈q
      SFrac.add (SFrac.add (SFrac.mul Bx By) (SFrac.mul Bx Bz)) (SFrac.mul By Bz) :=
    SFrac.eqv_trans (ofNat_add _ _) (SFrac.add_congr (SFrac.eqv_trans (ofNat_add _ _)
      (SFrac.add_congr (ofNat_mul _ _) (ofNat_mul _ _))) (ofNat_mul _ _))
  have ering : SFrac.add (SFrac.mul Bx (SFrac.add (SFrac.mul By F) (SFrac.mul Bz F)))
      (SFrac.mul (SFrac.mul By Bz) F) ≈q
      SFrac.mul (SFrac.add (SFrac.add (SFrac.mul Bx By) (SFrac.mul Bx Bz)) (SFrac.mul By Bz)) F :=
    Ring.eqv_of_check cring (Ring.env cring [Bx, By, Bz, F])
      (Ring.v 0 * (Ring.v 1 * Ring.v 3 + Ring.v 2 * Ring.v 3) + (Ring.v 1 * Ring.v 2) * Ring.v 3)
      (((Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 2) + Ring.v 1 * Ring.v 2) * Ring.v 3) rfl
  exact le_congr (SFrac.eqv_symm reassoc)
    (SFrac.eqv_trans ering (SFrac.mul_congr (SFrac.eqv_symm econst) (SFrac.eqv_refl _))) total

theorem mul_add (x y z : Real) : Eqv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  let Bx := ofNat (bound x)
  let By := ofNat (bound y)
  let Bz := ofNat (bound z)
  refine eqv_of_const_four (bound x + bound y + (bound x + bound z)) fun n => ?_
  let a := n + mulShift x (add y z)
  let b := n + 1 + mulShift x y
  let c := n + 1 + mulShift x z
  have ha : n ≤ a := Nat.le_add_right n _
  have ha1 : n ≤ a + 1 := Nat.le_succ_of_le ha
  have hb : n ≤ b := Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _)
  have hc : n ≤ c := Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _)
  let F := four n
  have split : le (dist ((mul x (add y z)).seq n) ((add (mul x y) (mul x z)).seq n))
      (SFrac.add (dist (SFrac.mul (x.seq a) (y.seq (a + 1))) (SFrac.mul (x.seq b) (y.seq b)))
        (dist (SFrac.mul (x.seq a) (z.seq (a + 1))) (SFrac.mul (x.seq c) (z.seq c)))) :=
    le_congr (abs_congr (Ring.eqv_of_check cring
      (Ring.env cring [x.seq a, y.seq (a + 1), z.seq (a + 1), x.seq b, y.seq b, x.seq c, z.seq c])
      ((Ring.v 0 * Ring.v 1 - Ring.v 3 * Ring.v 4) + (Ring.v 0 * Ring.v 2 - Ring.v 5 * Ring.v 6))
      (Ring.v 0 * (Ring.v 1 + Ring.v 2) - (Ring.v 3 * Ring.v 4 + Ring.v 5 * Ring.v 6)) rfl))
      (SFrac.eqv_refl _) (abs_add_le _ _)
  have hy := dist_mul_le (q := y.seq (a + 1)) (p' := x.seq b) (abs_le_bound x a) (abs_le_bound y b)
  have hz := dist_mul_le (q := z.seq (a + 1)) (p' := x.seq c) (abs_le_bound x a) (abs_le_bound z c)
  have by1 : le (SFrac.add (SFrac.mul Bx (dist (y.seq (a + 1)) (y.seq b)))
      (SFrac.mul By (dist (x.seq a) (x.seq b)))) (SFrac.add (SFrac.mul Bx F) (SFrac.mul By F)) :=
    add_le_add (mul_le_mul_nonneg (le_refl _) (dist_le_four (eqv_refl y) ha1 hb) (ofNat_nonneg _)
      (four_nonneg n)) (mul_le_mul_nonneg (le_refl _) (dist_le_four (eqv_refl x) ha hb)
      (ofNat_nonneg _) (four_nonneg n))
  have bz1 : le (SFrac.add (SFrac.mul Bx (dist (z.seq (a + 1)) (z.seq c)))
      (SFrac.mul Bz (dist (x.seq a) (x.seq c)))) (SFrac.add (SFrac.mul Bx F) (SFrac.mul Bz F)) :=
    add_le_add (mul_le_mul_nonneg (le_refl _) (dist_le_four (eqv_refl z) ha1 hc) (ofNat_nonneg _)
      (four_nonneg n)) (mul_le_mul_nonneg (le_refl _) (dist_le_four (eqv_refl x) ha hc)
      (ofNat_nonneg _) (four_nonneg n))
  have econst : ofNat (bound x + bound y + (bound x + bound z)) ≈q
      SFrac.add (SFrac.add Bx By) (SFrac.add Bx Bz) :=
    SFrac.eqv_trans (ofNat_add _ _) (SFrac.add_congr (ofNat_add _ _) (ofNat_add _ _))
  have ering : SFrac.add (SFrac.add (SFrac.mul Bx F) (SFrac.mul By F))
      (SFrac.add (SFrac.mul Bx F) (SFrac.mul Bz F)) ≈q
      SFrac.mul (SFrac.add (SFrac.add Bx By) (SFrac.add Bx Bz)) F :=
    Ring.eqv_of_check cring (Ring.env cring [Bx, By, Bz, F])
      ((Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 3) + (Ring.v 0 * Ring.v 3 + Ring.v 2 * Ring.v 3))
      (((Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 2)) * Ring.v 3) rfl
  exact le_trans split (le_trans (add_le_add (le_trans hy by1) (le_trans hz bz1))
    (le_congr (SFrac.eqv_refl _) (SFrac.eqv_trans ering
      (SFrac.mul_congr (SFrac.eqv_symm econst) (SFrac.eqv_refl _))) (le_refl _)))

theorem zero_ne_one : ¬ Eqv zero one := fun h => SFrac.zero_ne_one ((ofRat_eqv_iff _ _).1 h)

/-- The embedding of the rationals respects sums and products. -/
theorem ofRat_add (p q : SFrac) : Eqv (ofRat (SFrac.add p q)) (add (ofRat p) (ofRat q)) :=
  eqv_of_pointwise fun _ => SFrac.eqv_refl _

theorem ofRat_mul (p q : SFrac) : Eqv (ofRat (SFrac.mul p q)) (mul (ofRat p) (ofRat q)) :=
  eqv_of_pointwise fun _ => SFrac.eqv_refl _

/-- The reals, as a commutative ring up to equality: the normalizer applies to them. -/
def cring : Ring.CRing Real where
  eqv := Eqv
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  refl := eqv_refl
  symm := eqv_symm
  trans := eqv_trans
  add_congr := add_congr
  mul_congr := mul_congr
  neg_congr := neg_congr
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add

/-! ## Dedekind cuts -/

end Real

open SFrac in
/-- A Dedekind cut: two properties of the rationals, the rationals below and the rationals above.
Both respect equality and are inhabited, the lower one is open upward and closed downward, the
upper one the reverse, no rational is both, and every pair `q < r` is located. -/
structure Cut where
  lower : SFrac → Prop
  upper : SFrac → Prop
  lower_congr : ∀ {p q}, SFrac.Eqv p q → lower p → lower q
  upper_congr : ∀ {p q}, SFrac.Eqv p q → upper p → upper q
  lower_inhabited : ∃ q, lower q
  upper_inhabited : ∃ q, upper q
  lower_rounded : ∀ q, lower q ↔ ∃ r, lt q r ∧ lower r
  upper_rounded : ∀ q, upper q ↔ ∃ r, lt r q ∧ upper r
  disjoint : ∀ q, lower q → upper q → False
  located : ∀ q r, lt q r → lower q ∨ upper r

namespace Real

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

/-- `q` lies below the real `x`: `q + 1/2ⁿ < xₙ` for some `n`. -/
def Below (x : Real) (q : SFrac) : Prop := ∃ n, lt (SFrac.add q (dyadic n)) (x.seq n)

/-- `q` lies above the real `x`: `xₙ + 1/2ⁿ < q` for some `n`. -/
def Above (x : Real) (q : SFrac) : Prop := ∃ n, lt (SFrac.add (x.seq n) (dyadic n)) q

theorem below_def (x : Real) (q : SFrac) :
    Below x q = ∃ n, lt (SFrac.add q (dyadic n)) (x.seq n) := rfl

theorem above_def (x : Real) (q : SFrac) :
    Above x q = ∃ n, lt (SFrac.add (x.seq n) (dyadic n)) q := rfl

/-- `xₙ ≤ xₘ + (1/2ⁿ + 1/2ᵐ)`. -/
theorem seq_le_add (x : Real) (n m : Nat) :
    le (x.seq n) (SFrac.add (SFrac.add (dyadic n) (dyadic m)) (x.seq m)) :=
  le_add_of_dist_le (x.reg n m)

/-- Below is open: a rational below `x` has a larger one below `x`. -/
theorem below_open {x : Real} {q : SFrac} (h : Below x q) : ∃ r, lt q r ∧ Below x r := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, hj⟩ := exists_room hn
  let m := n + j + 3
  let r := SFrac.add q (dyadic (j + 1))
  refine ⟨r, lt_add_of_pos q (dyadic_pos _), m, ?_⟩
  have hm : j + 2 ≤ m := Nat.le_trans (Nat.le_succ _) (Nat.add_le_add_right (Nat.le_add_left j n) 3)
  have dm : le (SFrac.add (dyadic m) (dyadic m)) (dyadic (j + 1)) :=
    le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic (j + 1))
      (add_le_add (dyadic_anti hm) (dyadic_anti hm))
  have room : le (SFrac.add (SFrac.add (SFrac.add q (dyadic n)) (dyadic (j + 1)))
      (SFrac.add (dyadic m) (dyadic m))) (SFrac.add (SFrac.add q (dyadic n)) (dyadic j)) :=
    le_trans (add_le_add_left _ dm) (le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (SFrac.add_assoc _ _ _)
        (SFrac.add_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j))) (le_refl _))
  have e : SFrac.add (SFrac.add r (dyadic m)) (SFrac.add (dyadic n) (dyadic m)) ≈q
      SFrac.add (SFrac.add (SFrac.add q (dyadic n)) (dyadic (j + 1)))
        (SFrac.add (dyadic m) (dyadic m)) :=
    Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, dyadic (j + 1), dyadic m, dyadic n])
      (((Ring.v 0 + Ring.v 1) + Ring.v 2) + (Ring.v 3 + Ring.v 2))
      (((Ring.v 0 + Ring.v 3) + Ring.v 1) + (Ring.v 2 + Ring.v 2)) rfl
  exact lt_of_add_lt_add_right (SFrac.add (dyadic n) (dyadic m))
    (lt_of_lt_of_le (lt_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _) (lt_of_le_of_lt room hj))
      (le_congr (SFrac.eqv_refl _) (SFrac.add_comm _ _) (seq_le_add x n m)))

/-- Above is open: a rational above `x` has a smaller one above `x`. -/
theorem above_open {x : Real} {q : SFrac} (h : Above x q) : ∃ r, lt r q ∧ Above x r := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, hj⟩ := exists_room hn
  let m := n + j + 3
  let r := SFrac.add q (SFrac.neg (dyadic (j + 1)))
  have hr : lt r q := lt_congr (SFrac.eqv_refl _) (sub_add_cancel q (dyadic (j + 1)))
    (lt_add_of_pos r (dyadic_pos _))
  refine ⟨r, hr, m, ?_⟩
  have hm : j + 2 ≤ m := Nat.le_trans (Nat.le_succ _) (Nat.add_le_add_right (Nat.le_add_left j n) 3)
  have dm : le (SFrac.add (dyadic m) (dyadic m)) (dyadic (j + 1)) :=
    le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic (j + 1))
      (add_le_add (dyadic_anti hm) (dyadic_anti hm))
  -- xₘ + dₘ ≤ (xₙ + dₙ) + (dₘ + dₘ), and (xₙ + dₙ) + (dₘ + dₘ) + d_{j+1} < q.
  have h1 : le (SFrac.add (x.seq m) (dyadic m))
      (SFrac.add (SFrac.add (x.seq n) (dyadic n)) (SFrac.add (dyadic m) (dyadic m))) :=
    le_congr (SFrac.eqv_refl _)
      (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x.seq n, dyadic m, dyadic n])
        ((Ring.v 2 + Ring.v 1 + Ring.v 0) + Ring.v 1)
        ((Ring.v 0 + Ring.v 2) + (Ring.v 1 + Ring.v 1)) rfl)
      (add_le_add_right _ (seq_le_add x m n |> fun h => le_congr (SFrac.eqv_refl _)
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dyadic m, dyadic n, x.seq n])
          ((Ring.v 0 + Ring.v 1) + Ring.v 2) ((Ring.v 1 + Ring.v 0) + Ring.v 2) rfl) h))
  have h2 : lt (SFrac.add (SFrac.add (SFrac.add (x.seq n) (dyadic n))
      (SFrac.add (dyadic m) (dyadic m))) (dyadic (j + 1))) q :=
    lt_of_le_of_lt (le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring
          [SFrac.add (x.seq n) (dyadic n), dyadic (j + 1), SFrac.add (dyadic m) (dyadic m)])
          (Ring.v 0 + (Ring.v 1 + Ring.v 2)) ((Ring.v 0 + Ring.v 2) + Ring.v 1) rfl)
        (SFrac.eqv_refl _)
        (add_le_add_left _ (le_trans (add_le_add_left (dyadic (j + 1)) dm)
          (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j) (le_refl _))))) hj
  exact lt_of_le_of_lt h1 (lt_of_add_lt_add_right (dyadic (j + 1))
    (lt_congr (SFrac.eqv_refl _) (SFrac.eqv_symm (sub_add_cancel q (dyadic (j + 1)))) h2))

/-- Every real gives a Dedekind cut. No choice is used: locatedness comes from comparing
rationals, which is decided. -/
def toCut (x : Real) : Cut where
  lower := Below x
  upper := Above x
  lower_congr := fun h ⟨n, hn⟩ => ⟨n, lt_congr (SFrac.add_congr h (SFrac.eqv_refl _))
    (SFrac.eqv_refl _) hn⟩
  upper_congr := fun h ⟨n, hn⟩ => ⟨n, lt_congr (SFrac.eqv_refl _) h hn⟩
  lower_inhabited :=
    let u := dyadic 0
    ⟨SFrac.add (x.seq 0) (SFrac.neg (SFrac.add u u)), 0,
      lt_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x.seq 0, u])
          ((Ring.v 0 - (Ring.v 1 + Ring.v 1)) + Ring.v 1) (Ring.v 0 - Ring.v 1) rfl))
        (sub_add_cancel (x.seq 0) u)
        (lt_add_of_pos (SFrac.add (x.seq 0) (SFrac.neg u)) (dyadic_pos 0))⟩
  upper_inhabited :=
    let u := dyadic 0
    ⟨SFrac.add (x.seq 0) (SFrac.add u u), 0,
      add_lt_add_left (x.seq 0) (lt_add_of_pos u (dyadic_pos 0))⟩
  lower_rounded := fun q =>
    ⟨below_open, fun ⟨r, hqr, n, hn⟩ =>
      ⟨n, lt_of_lt_of_lt (add_lt_add_right (dyadic n) hqr) hn⟩⟩
  upper_rounded := fun q =>
    ⟨above_open, fun ⟨r, hrq, n, hn⟩ => ⟨n, lt_of_lt_of_lt hn hrq⟩⟩
  disjoint := fun q ⟨n, hn⟩ ⟨m, hm⟩ =>
    -- xₘ + dₘ + dₙ < xₙ, but xₙ − xₘ ≤ dₙ + dₘ
    have h1 : lt (SFrac.add (SFrac.add (x.seq m) (dyadic m)) (dyadic n)) (x.seq n) :=
      lt_of_lt_of_lt (add_lt_add_right (dyadic n) hm) hn
    have h2 := seq_le_add x n m
    absurd (lt_of_lt_of_le h1 (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
        (Ring.env SFrac.cring [dyadic n, dyadic m, x.seq m])
        ((Ring.v 0 + Ring.v 1) + Ring.v 2) ((Ring.v 2 + Ring.v 1) + Ring.v 0) rfl) h2))
      (lt_irrefl _)
  located := fun q r hqr =>
    let ε := SFrac.add r (SFrac.neg q)
    let n := ε.den + 2
    match lt_or_le (SFrac.add q (dyadic n)) (x.seq n) with
    | Or.inl h => Or.inl ⟨n, h⟩
    | Or.inr h => Or.inr ⟨n, by
        -- xₙ + dₙ ≤ q + (dₙ + dₙ) = q + d_{N+1} < q + d_N ≤ q + ε = r
        have h1 : le (SFrac.add (x.seq n) (dyadic n))
            (SFrac.add q (dyadic (ε.den + 1))) :=
          le_trans (add_le_add_right _ h) (le_congr (SFrac.eqv_refl _)
            (SFrac.eqv_trans (SFrac.add_assoc _ _ _)
              (SFrac.add_congr (SFrac.eqv_refl _) (dyadic_add_dyadic (ε.den + 1)))) (le_refl _))
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le (add_lt_add_left q (dyadic_succ_lt ε.den))
          (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, r])
            (Ring.v 0 + (Ring.v 1 - Ring.v 0)) (Ring.v 1) rfl)
            (add_le_add_left q (dyadic_le (sub_pos_of_lt hqr)))))⟩

/-- Equal reals have the same rationals below them. -/
theorem below_of_eqv {x y : Real} (hxy : Eqv x y) {q : SFrac} (h : Below x q) : Below y q := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, hj⟩ := exists_room hn
  let m := n + j + 2
  refine ⟨m, ?_⟩
  have hm : j + 2 ≤ m := Nat.add_le_add_right (Nat.le_add_left j n) 2
  -- xₙ ≤ xₘ + (dₙ + dₘ) and xₘ ≤ yₘ + 2dₘ
  have h1 := seq_le_add x n m
  have h2 : le (x.seq m) (SFrac.add (SFrac.add (dyadic m) (dyadic m)) (y.seq m)) :=
    le_add_of_dist_le (close_of_eqv hxy m)
  have room : le (SFrac.add (SFrac.add q (dyadic n)) (four m))
      (SFrac.add (SFrac.add q (dyadic n)) (dyadic j)) :=
    add_le_add_left _ (le_congr (SFrac.eqv_refl _) (four_succ_succ j) (four_anti hm))
  have e : SFrac.add (SFrac.add (SFrac.add q (dyadic m)) (SFrac.add (dyadic m) (dyadic m)))
      (SFrac.add (dyadic n) (dyadic m)) ≈q SFrac.add (SFrac.add q (dyadic n)) (four m) :=
    Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, dyadic m, dyadic n])
      (((Ring.v 0 + Ring.v 1) + (Ring.v 1 + Ring.v 1)) + (Ring.v 2 + Ring.v 1))
      ((Ring.v 0 + Ring.v 2) + ((Ring.v 1 + Ring.v 1) + (Ring.v 1 + Ring.v 1))) rfl
  have chain : lt (SFrac.add (SFrac.add (SFrac.add q (dyadic m)) (SFrac.add (dyadic m) (dyadic m)))
      (SFrac.add (dyadic n) (dyadic m)))
      (SFrac.add (SFrac.add (y.seq m) (SFrac.add (dyadic m) (dyadic m)))
        (SFrac.add (dyadic n) (dyadic m))) :=
    lt_of_lt_of_le (lt_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _) (lt_of_le_of_lt room hj))
      (le_trans h1 (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [dyadic n, dyadic m, y.seq m])
          ((Ring.v 0 + Ring.v 1) + ((Ring.v 1 + Ring.v 1) + Ring.v 2))
          ((Ring.v 2 + (Ring.v 1 + Ring.v 1)) + (Ring.v 0 + Ring.v 1)) rfl)
        (add_le_add_left _ h2)))
  exact lt_of_add_lt_add_right _ (lt_of_add_lt_add_right _ chain)

/-- Equal reals have the same rationals above them. -/
theorem above_of_eqv {x y : Real} (hxy : Eqv x y) {q : SFrac} (h : Above x q) : Above y q := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, hj⟩ := exists_room hn
  let m := n + j + 2
  refine ⟨m, ?_⟩
  have hm : j + 2 ≤ m := Nat.add_le_add_right (Nat.le_add_left j n) 2
  -- yₘ ≤ xₘ + 2dₘ and xₘ ≤ xₙ + (dₘ + dₙ)
  have h1 : le (y.seq m) (SFrac.add (SFrac.add (dyadic m) (dyadic m)) (x.seq m)) :=
    le_add_of_dist_le (le_congr (dist_comm _ _) (SFrac.eqv_refl _) (close_of_eqv hxy m))
  have h2 := seq_le_add x m n
  have room : le (SFrac.add (SFrac.add (x.seq n) (dyadic n)) (four m))
      (SFrac.add (SFrac.add (x.seq n) (dyadic n)) (dyadic j)) :=
    add_le_add_left _ (le_congr (SFrac.eqv_refl _) (four_succ_succ j) (four_anti hm))
  have bound : le (SFrac.add (y.seq m) (dyadic m))
      (SFrac.add (SFrac.add (x.seq n) (dyadic n)) (four m)) :=
    le_trans (add_le_add_right _ (le_trans h1 (add_le_add_left _ h2)))
      (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [dyadic m, dyadic n, x.seq n])
          (((Ring.v 0 + Ring.v 0) + ((Ring.v 0 + Ring.v 1) + Ring.v 2)) + Ring.v 0)
          ((Ring.v 2 + Ring.v 1) + ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0))) rfl)
        (le_refl _))
  exact lt_of_le_of_lt (le_trans bound room) hj

end Real

end NumberTheory
