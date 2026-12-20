import NumberTheory.«35_TheLimitsOfTheRealsAreReals»

/-!
# 36 — Radial halving is taking square roots

The radial presentation of the halving tower: where the isometric tower halves (`k/2ⁿ`, 32), the
radial tower takes square roots.

* **A computed integer square root** (`isqrt`): the largest `s` with `s² ≤ N`, by a downward
  search (`isqrt_spec`).
* **Rational brackets.** For a rational `q`, `sqrtApprox q n = ⌊√(a d 4ⁿ)⌋ / (d 2ⁿ)` with `q⁺ = a/d`
  its nonnegative part (`clamp`), and the next point `sqrtUpper q n` bracket `√q⁺`:
  `s² ≤ q⁺ < t²`, `t − s = 1/(d 2ⁿ) ≤ 1/2ⁿ`.
* **Square roots of nonnegative reals** (`Real.sqrt`): `(√x)ₙ` brackets `√x` read at index
  `2(n+2)`. It is regular because nonnegative brackets of nearby values are near
  (`SFrac.dist_le_of_brackets`); it is nonnegative and respects equality (`Real.sqrt_nonneg`,
  `Real.sqrt_congr`), and for `x ≥ 0`, `(√x)² = x` (`Real.sqrt_mul_self`). Nonnegative square
  roots are unique (`Real.eqv_of_mul_self_eqv`), by tightness of apartness (34).
* **The golden ratio** `φ = (1 + √5)/2` is a real with `φ² = φ + 1` (`Real.phi_mul_self`).
* **The radial tower** (`Real.radial`): level `0` is `φ²`, each level the square root of the
  last, so `φ², φ, √φ, …` (`Real.radial_one`, `Real.radial_two_mul_self`). Each level squares to
  the last and is the geometric mean of `1` and the last (`Real.radial_succ_mul_self`,
  `Real.radial_mid`): radial halving inserts the radial mediators, as isometric halving inserts
  the arithmetic means (32). In particular `√φ`, absent from `ℚ(√5)` (31), is the geometric mean
  of `1` and `φ` (`Real.mid_one_phi_radial_two`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Integer square root -/

/-- Search downward from `k` for the largest `s ≤ k` with `s² ≤ N`. -/
def isqrtGo (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bif Nat.ble ((k + 1) * (k + 1)) N then k + 1 else isqrtGo N k

/-- The integer square root: the largest `s` with `s² ≤ N`. -/
def isqrt (N : Nat) : Nat := isqrtGo N N

theorem not_le_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : ¬ a ≤ b := fun hle =>
  Bool.noConfusion ((Nat.ble_eq_true_of_le hle).symm.trans h)

theorem isqrtGo_spec (N : Nat) : ∀ k, isqrtGo N k * isqrtGo N k ≤ N ∧ isqrtGo N k ≤ k ∧
    ∀ t, isqrtGo N k < t → t ≤ k → N < t * t
  | 0 => ⟨Nat.zero_le _, Nat.le_refl _, fun _ h1 h2 => absurd (Nat.lt_of_lt_of_le h1 h2)
      (Nat.lt_irrefl 0)⟩
  | k + 1 => by
    show (bif Nat.ble ((k + 1) * (k + 1)) N then k + 1 else isqrtGo N k) *
        (bif Nat.ble ((k + 1) * (k + 1)) N then k + 1 else isqrtGo N k) ≤ N ∧
      (bif Nat.ble ((k + 1) * (k + 1)) N then k + 1 else isqrtGo N k) ≤ k + 1 ∧
      ∀ t, (bif Nat.ble ((k + 1) * (k + 1)) N then k + 1 else isqrtGo N k) < t → t ≤ k + 1 →
        N < t * t
    cases h : Nat.ble ((k + 1) * (k + 1)) N with
    | true =>
      exact ⟨Nat.le_of_ble_eq_true h, Nat.le_refl _, fun _ h1 h2 =>
        absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _)⟩
    | false =>
      obtain ⟨h1, h2, h3⟩ := isqrtGo_spec N k
      refine ⟨h1, Nat.le_succ_of_le h2, fun t ht htk => ?_⟩
      rcases Nat.lt_or_ge t (k + 1) with hlt | hge
      · exact h3 t ht (Nat.le_of_lt_succ hlt)
      · have : t = k + 1 := Nat.le_antisymm htk hge
        subst this
        exact Nat.lt_of_not_le (not_le_of_ble_false h)

/-- `⌊√N⌋² ≤ N < (⌊√N⌋ + 1)²`. -/
theorem isqrt_spec (N : Nat) : isqrt N * isqrt N ≤ N ∧ N < (isqrt N + 1) * (isqrt N + 1) := by
  obtain ⟨h1, h2, h3⟩ := isqrtGo_spec N N
  refine ⟨h1, ?_⟩
  rcases Nat.lt_or_ge (isqrt N) N with hlt | hge
  · exact h3 _ (Nat.lt_succ_self _) hlt
  · have e : isqrt N = N := Nat.le_antisymm h2 hge
    show N < (isqrt N + 1) * (isqrt N + 1)
    rw [e]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))

namespace SFrac

local infix:50 " ≈q " => Eqv

/-! ## Fractions with natural numerators -/

/-- The fraction `u / d` with a natural numerator. -/
def natFrac (u d : Nat) (hd : 0 < d) : SFrac := ⟨zofNat u, d, hd⟩

theorem natFrac_nonneg (u d : Nat) (hd : 0 < d) : le zero (natFrac u d hd) :=
  (le_zero_iff _).2 (Nat.zero_le _)

theorem le_natFrac_iff (u v d₁ d₂ : Nat) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    le (natFrac u d₁ h₁) (natFrac v d₂ h₂) ↔ u * d₂ ≤ v * d₁ := by
  show u * d₂ + 0 * d₁ ≤ v * d₁ + 0 * d₂ ↔ u * d₂ ≤ v * d₁
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

theorem mul_natFrac (u v d₁ d₂ : Nat) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    mul (natFrac u d₁ h₁) (natFrac v d₂ h₂) ≈q natFrac (u * v) (d₁ * d₂) (Nat.mul_pos h₁ h₂) :=
  isometric_scale (zofNat_mul u v) _

theorem dd_pp (d p : Nat) : d * p * (d * p) = d * (d * (p * p)) :=
  (mul_assoc' d p (d * p)).trans (congrArg (d * ·) (mul_left_comm' p d p))

/-! ## The nonnegative part -/

/-- The nonnegative part of a sign-and-magnitude: the magnitude if positive, else `0`. -/
def posPart : Bool × Nat → Nat
  | (false, a) => a
  | (true, _) => 0

/-- The nonnegative part `q⁺` of a rational. -/
def clamp (q : SFrac) : SFrac := natFrac (posPart (sm q)) q.den q.den_pos

theorem clamp_nonneg (q : SFrac) : le zero (clamp q) := natFrac_nonneg _ _ _

/-- `q⁺ = (q + |q|) / 2`. -/
theorem clamp_eqv_half (q : SFrac) : clamp q ≈q mul half (add q (abs q)) := by
  have e := eqv_signMag q
  show natFrac (posPart (sm q)) q.den q.den_pos ≈q
    mul half (add q ⟨zofNat (sm q).2, q.den, q.den_pos⟩)
  generalize sm q = s at e ⊢
  obtain ⟨b, a⟩ := s
  let A : SFrac := ⟨zofNat a, q.den, q.den_pos⟩
  have hA : add A A ≈q mul (add one one) A :=
    Ring.eqv_of_check cring (Ring.env cring [A]) (Ring.v 0 + Ring.v 0) ((1 + 1) * Ring.v 0) rfl
  cases b with
  | false =>
    -- q = A: (A + A)/2 = A
    exact eqv_symm (eqv_trans (mul_congr (eqv_refl _) (eqv_trans (add_congr e (eqv_refl _)) hA))
      (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans
        (mul_congr (rfl : mul half (add one one) ≈q one)
        (eqv_refl _)) (one_mul _))))
  | true =>
    -- q = −A: (−A + A)/2 = 0
    have h0 : add q A ≈q zero := eqv_trans (add_congr e (eqv_refl _))
      (eqv_trans (add_comm _ _) (add_neg A))
    exact eqv_symm (eqv_trans (mul_congr (eqv_refl _) h0) (eqv_trans (mul_zero _)
      (eqv_symm ((eqv_zero_iff (natFrac 0 q.den q.den_pos)).2 rfl))))

theorem clamp_eqv_of_nonneg {q : SFrac} (h : le zero q) : clamp q ≈q q :=
  eqv_trans (clamp_eqv_half q) (eqv_trans (mul_congr (eqv_refl _)
    (eqv_trans (add_congr (eqv_refl q) (abs_unique h (Or.inl (eqv_refl q))))
      (Ring.eqv_of_check cring (Ring.env cring [q]) (Ring.v 0 + Ring.v 0)
        ((1 + 1) * Ring.v 0) rfl)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (rfl : mul half (add one one) ≈q one) (eqv_refl _)) (one_mul _))))

theorem abs_half_mul (x : SFrac) : abs (mul half x) ≈q mul half (abs x) :=
  eqv_trans (abs_mul _ _) (mul_congr (abs_unique (le_of_lt (dyadic_pos 1))
    (Or.inl (eqv_refl _))) (eqv_refl _))

theorem half_add_self (D : SFrac) : mul half (add D D) ≈q D :=
  eqv_trans (mul_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [D])
      (Ring.v 0 + Ring.v 0) ((1 + 1) * Ring.v 0) rfl))
    (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (rfl : mul half (add one one) ≈q one) (eqv_refl _)) (one_mul _)))

/-- `||a| − |b|| ≤ |a − b|`. -/
theorem abs_sub_abs_le (a b : SFrac) : le (abs (add (abs a) (neg (abs b)))) (dist a b) :=
  have ha : le (abs a) (add (dist a b) (abs b)) :=
    le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
        ((Ring.v 0 - Ring.v 1) + Ring.v 1) (Ring.v 0) rfl)) (eqv_refl _) (abs_add_le _ _)
  have hb : le (abs b) (add (dist a b) (abs a)) :=
    le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
        ((Ring.v 1 - Ring.v 0) + Ring.v 0) (Ring.v 1) rfl))
      (add_congr (dist_comm b a) (eqv_refl _)) (abs_add_le _ _)
  abs_le (sub_le_of_le_add (le_congr (eqv_refl _) (add_comm _ _) ha))
    (le_congr (Ring.eqv_of_check cring (Ring.env cring [abs a, abs b])
        (Ring.v 1 - Ring.v 0) (-(Ring.v 0 - Ring.v 1)) rfl) (eqv_refl _)
      (sub_le_of_le_add (le_congr (eqv_refl _) (add_comm _ _) hb)))

/-- Taking nonnegative parts does not increase distances. -/
theorem dist_clamp_le (a b : SFrac) : le (dist (clamp a) (clamp b)) (dist a b) :=
  have e : add (clamp a) (neg (clamp b)) ≈q
      mul half (add (add a (neg b)) (add (abs a) (neg (abs b)))) :=
    eqv_trans (add_congr (clamp_eqv_half a) (neg_congr (clamp_eqv_half b)))
      (Ring.eqv_of_check cring (Ring.env cring [half, a, b, abs a, abs b])
        (Ring.v 0 * (Ring.v 1 + Ring.v 3) - Ring.v 0 * (Ring.v 2 + Ring.v 4))
        (Ring.v 0 * ((Ring.v 1 - Ring.v 2) + (Ring.v 3 - Ring.v 4))) rfl)
  le_congr (eqv_symm (eqv_trans (abs_congr e) (abs_half_mul _))) (half_add_self _)
    (mul_le_mul_nonneg (le_refl _) (le_trans (abs_add_le _ _)
      (add_le_add_left _ (abs_sub_abs_le a b))) (le_of_lt (dyadic_pos 1))
      (le_congr (add_zero zero) (eqv_refl _) (add_le_add (dist_nonneg _ _) (dist_nonneg _ _))))

/-- A rational at least `−ε` is within `ε` of its nonnegative part. -/
theorem dist_clamp_self_le {q ε : SFrac} (h : le (neg ε) q) (hε : le zero ε) :
    le (dist (clamp q) q) ε := by
  -- q⁺ − q = (|q| − q)/2, and 0 ≤ |q| − q ≤ 2ε
  have e : add (clamp q) (neg q) ≈q mul half (add (abs q) (neg q)) :=
    eqv_trans (add_congr (clamp_eqv_half q) (eqv_refl _))
      (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [half, q, abs q])
          (Ring.v 0 * (Ring.v 1 + Ring.v 2) - Ring.v 1)
          (Ring.v 0 * (Ring.v 2 - Ring.v 1) + (Ring.v 0 * (Ring.v 1 + Ring.v 1) - Ring.v 1)) rfl)
        (eqv_trans (add_congr (eqv_refl _)
          (eqv_trans (add_congr (half_add_self q) (eqv_refl _)) (add_neg q))) (add_zero _)))
  have h2ε : le zero (add ε ε) := le_congr (add_zero zero) (eqv_refl _) (add_le_add hε hε)
  have hqε : le zero (add q ε) :=
    le_congr (eqv_trans (add_comm _ _) (add_neg ε)) (eqv_refl _) (add_le_add_right ε h)
  have hneg : le (neg q) ε := le_congr (eqv_refl _) (neg_neg ε) (neg_le_neg h)
  have hε2 : le ε (add q (add ε ε)) :=
    le_congr (zero_add ε) (add_assoc _ _ _) (add_le_add_right ε hqε)
  have habs : le (abs q) (add q (add ε ε)) :=
    abs_le (le_add_of_nonneg q h2ε) (le_trans hneg hε2)
  have hnn : le zero (add (abs q) (neg q)) := sub_nonneg_of_le (le_abs q)
  have hle : le (add (abs q) (neg q)) (add ε ε) := sub_le_of_le_add habs
  exact le_congr (eqv_symm (eqv_trans (abs_congr e) (eqv_trans (abs_half_mul _)
      (mul_congr (eqv_refl _) (abs_unique hnn (Or.inl (eqv_refl _)))))))
    (half_add_self ε) (mul_le_mul_nonneg (le_refl _) hle (le_of_lt (dyadic_pos 1)) h2ε)

/-! ## Rational brackets for square roots -/

theorem sqrtDen_pos (q : SFrac) (n : Nat) : 0 < q.den * 2 ^ n :=
  Nat.mul_pos q.den_pos (two_pow_pos n)

/-- The radicand `a · d · 4ⁿ` for `q⁺ = a/d`. -/
def sqrtRad (q : SFrac) (n : Nat) : Nat := posPart (sm q) * (q.den * (2 ^ n * 2 ^ n))

/-- The lower bracket `⌊√(a d 4ⁿ)⌋ / (d 2ⁿ)` of `√q⁺`. -/
def sqrtApprox (q : SFrac) (n : Nat) : SFrac :=
  natFrac (isqrt (sqrtRad q n)) (q.den * 2 ^ n) (sqrtDen_pos q n)

/-- The upper bracket `(⌊√(a d 4ⁿ)⌋ + 1) / (d 2ⁿ)` of `√q⁺`. -/
def sqrtUpper (q : SFrac) (n : Nat) : SFrac :=
  natFrac (isqrt (sqrtRad q n) + 1) (q.den * 2 ^ n) (sqrtDen_pos q n)

theorem sqrtApprox_nonneg (q : SFrac) (n : Nat) : le zero (sqrtApprox q n) := natFrac_nonneg _ _ _

theorem sqrtUpper_nonneg (q : SFrac) (n : Nat) : le zero (sqrtUpper q n) := natFrac_nonneg _ _ _

/-- `s² ≤ q⁺`. -/
theorem sqrtApprox_sq_le (q : SFrac) (n : Nat) :
    le (mul (sqrtApprox q n) (sqrtApprox q n)) (clamp q) := by
  refine le_congr (eqv_symm (mul_natFrac _ _ _ _ _ _)) (eqv_refl _)
    ((le_natFrac_iff _ _ _ _ _ _).2 ?_)
  rw [dd_pp]
  have h := Nat.mul_le_mul_right q.den (isqrt_spec (sqrtRad q n)).1
  show isqrt (sqrtRad q n) * isqrt (sqrtRad q n) * q.den ≤
    posPart (sm q) * (q.den * (q.den * (2 ^ n * 2 ^ n)))
  rw [Nat.mul_comm q.den (q.den * (2 ^ n * 2 ^ n)), ← mul_assoc' (posPart (sm q))]
  exact h

/-- `q⁺ < t²`. -/
theorem lt_sqrtUpper_sq (q : SFrac) (n : Nat) :
    lt (clamp q) (mul (sqrtUpper q n) (sqrtUpper q n)) := fun h => by
  have h' := (le_natFrac_iff _ _ _ _ _ _).1 (le_congr (mul_natFrac _ _ _ _ _ _) (eqv_refl _) h)
  rw [dd_pp, Nat.mul_comm q.den (q.den * (2 ^ n * 2 ^ n)), ← mul_assoc' (posPart (sm q))] at h'
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (isqrt_spec (sqrtRad q n)).2
    (Nat.le_of_mul_le_mul_right h' q.den_pos))

/-- `t = s + 1/(d 2ⁿ)`, and `1/(d 2ⁿ) ≤ 1/2ⁿ`. -/
theorem sqrtUpper_le (q : SFrac) (n : Nat) :
    le (sqrtUpper q n) (add (sqrtApprox q n) (dyadic n)) := by
  let D := q.den * 2 ^ n
  let r := isqrt (sqrtRad q n)
  have e : sqrtUpper q n ≈q add (sqrtApprox q n) (natFrac 1 D (sqrtDen_pos q n)) := by
    show (r + 1) * (D * D) + (0 * D + 0 * D) * D = 0 * (D * D) + (r * D + 1 * D) * D
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero, ← add_mul']
    exact (mul_assoc' (r + 1) D D).symm
  have hd : le (natFrac 1 D (sqrtDen_pos q n)) (dyadic n) :=
    (le_natFrac_iff _ _ _ _ _ _).2 (by
      show 1 * 2 ^ n ≤ 1 * (q.den * 2 ^ n)
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.le_mul_of_pos_left _ q.den_pos)
  exact le_congr (eqv_symm e) (eqv_refl _) (add_le_add_left _ hd)

/-! ## Nonnegative brackets of near values are near -/

theorem lt_of_sub_pos {a b : SFrac} (h : lt zero (add b (neg a))) : lt a b := fun h' =>
  h (le_congr (eqv_refl _) (add_neg a) (add_le_add_right (neg a) h'))

/-- Squares are strictly increasing on nonnegatives. -/
theorem mul_self_lt_mul_self {u v : SFrac} (hu : le zero u) (h : lt u v) :
    lt (mul u u) (mul v v) :=
  have hv : lt zero v := lt_of_le_of_lt hu h
  have hsum : lt zero (add v u) := lt_of_lt_of_le hv (le_add_of_nonneg v hu)
  lt_of_sub_pos (lt_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [u, v])
      ((Ring.v 1 - Ring.v 0) * (Ring.v 1 + Ring.v 0)) (Ring.v 1 * Ring.v 1 - Ring.v 0 * Ring.v 0)
      rfl) (mul_pos (sub_pos_of_lt h) hsum))

/-- `u² + δ² ≤ (u + δ)²` for nonnegatives. -/
theorem sq_add_sq_le {u δ : SFrac} (hu : le zero u) (hδ : le zero δ) :
    le (add (mul u u) (mul δ δ)) (mul (add u δ) (add u δ)) :=
  le_congr (eqv_refl _) (eqv_symm (Ring.eqv_of_check cring (Ring.env cring [u, δ])
      ((Ring.v 0 + Ring.v 1) * (Ring.v 0 + Ring.v 1))
      ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1))
      rfl))
    (le_add_of_nonneg _ (le_congr (add_zero zero) (eqv_refl _)
      (add_le_add (mul_nonneg hu hδ) (mul_nonneg hu hδ))))

/-- One side: `s ≤ s' + (δ + e)`. -/
theorem le_of_brackets {A B s s' t' δ e : SFrac} (ht' : le zero t')
    (hδ : le zero δ) (h1 : le (mul s s) A) (h2' : lt B (mul t' t'))
    (hte' : le t' (add s' e)) (hAB : le A (add B (mul δ δ))) : le s (add s' (add δ e)) :=
  match lt_or_le (add s' (add δ e)) s with
  | Or.inr h => h
  | Or.inl hlt => absurd (le_refl A) (fun _ =>
      -- B + δ² < t'² + δ² ≤ (t' + δ)² < s² ≤ A ≤ B + δ²
      have htd : lt (add t' δ) s := lt_of_le_of_lt (le_congr (eqv_refl _)
          (Ring.eqv_of_check cring (Ring.env cring [s', e, δ])
            ((Ring.v 0 + Ring.v 1) + Ring.v 2) (Ring.v 0 + (Ring.v 2 + Ring.v 1)) rfl)
          (add_le_add_right δ hte')) hlt
      have hnn : le zero (add t' δ) := le_congr (add_zero zero) (eqv_refl _) (add_le_add ht' hδ)
      lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_le_of_lt
          (le_refl (add B (mul δ δ))) (lt_of_lt_of_le (add_lt_add_right _ h2')
            (le_trans (sq_add_sq_le ht' hδ) (le_of_lt (mul_self_lt_mul_self hnn htd)))))
          h1) hAB))

/-- Nonnegative brackets of values within `δ²` lie within `δ + e`. -/
theorem dist_le_of_brackets {A B s s' t t' δ e : SFrac}
    (ht : le zero t) (ht' : le zero t') (hδ : le zero δ)
    (h1 : le (mul s s) A) (h2 : lt A (mul t t)) (h1' : le (mul s' s') B)
    (h2' : lt B (mul t' t')) (hte : le t (add s e)) (hte' : le t' (add s' e))
    (hAB : le (dist A B) (mul δ δ)) : le (dist s s') (add δ e) :=
  have hA : le A (add B (mul δ δ)) := le_congr (eqv_refl _) (add_comm _ _) (le_add_of_dist_le hAB)
  have hB : le B (add A (mul δ δ)) := le_congr (eqv_refl _) (add_comm _ _)
    (le_add_of_dist_le (le_congr (dist_comm _ _) (eqv_refl _) hAB))
  abs_le (sub_le_of_le_add (le_of_brackets ht' hδ h1 h2' hte' hA))
    (le_congr (Ring.eqv_of_check cring (Ring.env cring [s, s'])
        (Ring.v 1 - Ring.v 0) (-(Ring.v 0 - Ring.v 1)) rfl) (eqv_refl _)
      (sub_le_of_le_add (le_of_brackets ht hδ h1' h2 hte hB)))

end SFrac

/-! ## Square roots of reals -/

namespace Real

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

/-- `x` is nonnegative: `xₙ ≥ −1/2ⁿ` for every `n`. -/
def NonNeg (x : Real) : Prop := ∀ n, le (SFrac.neg (dyadic n)) (x.seq n)

theorem nonNeg_def (x : Real) : NonNeg x = ∀ n, le (SFrac.neg (dyadic n)) (x.seq n) := rfl

/-- The index at which `√x` reads `x`: `2(n + 2)`. -/
def sqrtIdx (n : Nat) : Nat := (n + 2) + (n + 2)

theorem dyadic_sqrtIdx (n : Nat) :
    SFrac.mul (dyadic (n + 2)) (dyadic (n + 2)) ≈q dyadic (sqrtIdx n) := dyadic_mul_dyadic _ _

theorem dyadic_le_add_left (a b : Nat) : le (dyadic a) (SFrac.add (dyadic a) (dyadic b)) :=
  le_add_of_nonneg _ (dyadic_nonneg b)

theorem dyadic_le_add_right (a b : Nat) : le (dyadic b) (SFrac.add (dyadic a) (dyadic b)) :=
  le_congr (SFrac.eqv_refl _) (SFrac.add_comm _ _) (dyadic_le_add_left b a)

/-- The square root of (the nonnegative part of) a real: `(√x)ₙ` is the lower bracket of
`√x_{2(n+2)}` at precision `n + 2`. -/
def sqrt (x : Real) : Real :=
  ⟨fun n => sqrtApprox (x.seq (sqrtIdx n)) (n + 2), fun m n => by
    let u := dyadic (m + 2)
    let v := dyadic (n + 2)
    let δ := SFrac.add u v
    have hδ : le SFrac.zero δ := dyadic_add_nonneg _ _
    have hAB : le (dist (clamp (x.seq (sqrtIdx m))) (clamp (x.seq (sqrtIdx n)))) (SFrac.mul δ δ) :=
      le_trans (dist_clamp_le _ _) (le_trans (x.reg _ _)
        (le_congr (SFrac.add_congr (dyadic_sqrtIdx m) (dyadic_sqrtIdx n)) (SFrac.eqv_refl _)
          (sq_add_sq_le (dyadic_nonneg _) (dyadic_nonneg _))))
    have hte : le (sqrtUpper (x.seq (sqrtIdx m)) (m + 2))
        (SFrac.add (sqrtApprox (x.seq (sqrtIdx m)) (m + 2)) δ) :=
      le_trans (sqrtUpper_le _ _) (add_le_add_left _ (dyadic_le_add_left _ _))
    have hte' : le (sqrtUpper (x.seq (sqrtIdx n)) (n + 2))
        (SFrac.add (sqrtApprox (x.seq (sqrtIdx n)) (n + 2)) δ) :=
      le_trans (sqrtUpper_le _ _) (add_le_add_left _ (dyadic_le_add_right _ _))
    have h := dist_le_of_brackets (sqrtUpper_nonneg _ _) (sqrtUpper_nonneg _ _) hδ
      (sqrtApprox_sq_le _ _) (lt_sqrtUpper_sq _ _) (sqrtApprox_sq_le _ _) (lt_sqrtUpper_sq _ _)
      hte hte' hAB
    -- δ + δ = (u + u) + (v + v) = 1/2^{m+1} + 1/2^{n+1} ≤ 1/2ᵐ + 1/2ⁿ
    exact le_trans h (le_congr (Ring.eqv_of_check SFrac.cring
        (Ring.env SFrac.cring [u, v]) ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 1))
        ((Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 1)) rfl) (SFrac.eqv_refl _)
      (add_le_add (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (m + 1))) (SFrac.eqv_refl _)
          (le_of_lt (dyadic_succ_lt m)))
        (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (n + 1))) (SFrac.eqv_refl _)
          (le_of_lt (dyadic_succ_lt n)))))⟩

/-- A square root is nonnegative. -/
theorem sqrt_nonneg (x : Real) : NonNeg (sqrt x) := fun n =>
  le_trans (neg_nonpos (dyadic_nonneg n)) (sqrtApprox_nonneg _ _)

/-- Square roots respect equality. -/
theorem sqrt_congr {x y : Real} (h : Eqv x y) : Eqv (sqrt x) (sqrt y) :=
  eqv_of_close4 fun m =>
    let u := dyadic (m + 2)
    let δ := SFrac.add u u
    have hAB : le (dist (clamp (x.seq (sqrtIdx m))) (clamp (y.seq (sqrtIdx m))))
        (SFrac.mul δ δ) :=
      le_trans (dist_clamp_le _ _) (le_trans (close_of_eqv h _)
        (le_congr (SFrac.add_congr (dyadic_sqrtIdx m) (dyadic_sqrtIdx m)) (SFrac.eqv_refl _)
          (sq_add_sq_le (dyadic_nonneg _) (dyadic_nonneg _))))
    have hb := dist_le_of_brackets (sqrtUpper_nonneg _ _) (sqrtUpper_nonneg _ _)
      (dyadic_add_nonneg _ _) (sqrtApprox_sq_le _ _) (lt_sqrtUpper_sq _ _) (sqrtApprox_sq_le _ _)
      (lt_sqrtUpper_sq _ _) (sqrtUpper_le (x.seq (sqrtIdx m)) (m + 2))
      (sqrtUpper_le (y.seq (sqrtIdx m)) (m + 2)) hAB
    have hu : le u (dyadic m) := dyadic_anti (Nat.le_add_right m 2)
    le_trans hb (le_trans (add_le_add (add_le_add hu hu) hu) (add_le_add_left _
      (le_add_of_nonneg _ (dyadic_nonneg m))))

/-- The square of the square root of a nonnegative real is that real. -/
theorem sqrt_mul_self {x : Real} (hx : NonNeg x) : Eqv (mul (sqrt x) (sqrt x)) x :=
  eqv_of_const_four (bound (sqrt x) + 2) fun n => by
    let k := n + mulShift (sqrt x) (sqrt x)
    let i := sqrtIdx k
    let q := x.seq i
    let s := sqrtApprox q (k + 2)
    let t := sqrtUpper q (k + 2)
    let e := dyadic (k + 2)
    let D := dyadic n
    let Bs := ofNat (bound (sqrt x))
    have hk : n ≤ k := Nat.le_add_right _ _
    have he : le e D := dyadic_anti (Nat.le_trans hk (Nat.le_add_right k 2))
    have hki : k ≤ i := Nat.le_trans (Nat.le_add_right k 2) (Nat.le_add_right (k + 2) (k + 2))
    have hi : le (dyadic i) D := dyadic_anti (Nat.le_trans hk hki)
    have he1 : le e SFrac.one :=
      le_congr (SFrac.eqv_refl _) (rfl : dyadic 0 ≈q SFrac.one) (dyadic_anti (Nat.zero_le _))
    have hs0 : le SFrac.zero s := sqrtApprox_nonneg _ _
    have hsB : le s Bs := le_trans (le_abs s) (abs_le_bound (sqrt x) k)
    -- (a) |s² − q⁺| ≤ e (2s + e)
    have hts : le (SFrac.mul t t) (SFrac.mul (SFrac.add s e) (SFrac.add s e)) :=
      mul_le_mul_nonneg (sqrtUpper_le _ _) (sqrtUpper_le _ _) (sqrtUpper_nonneg _ _)
        (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _) (add_le_add hs0 (dyadic_nonneg _)))
    have hA : le (clamp q)
        (SFrac.add (SFrac.mul s s) (SFrac.mul e (SFrac.add (SFrac.add s s) e))) :=
      le_trans (le_of_lt (lt_sqrtUpper_sq _ _)) (le_congr (SFrac.eqv_refl _)
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [s, e])
          ((Ring.v 0 + Ring.v 1) * (Ring.v 0 + Ring.v 1))
          (Ring.v 0 * Ring.v 0 + Ring.v 1 * ((Ring.v 0 + Ring.v 0) + Ring.v 1)) rfl) hts)
    have ha : le (dist (SFrac.mul s s) (clamp q)) (SFrac.mul e (SFrac.add (SFrac.add s s) e)) :=
      abs_le (le_trans (le_congr (SFrac.eqv_refl _) (SFrac.add_neg _)
          (add_le_add_right _ (sqrtApprox_sq_le _ _)))
          (mul_nonneg (dyadic_nonneg _) (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
            (add_le_add (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _) (add_le_add hs0 hs0))
              (dyadic_nonneg _)))))
        (le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.mul s s, clamp q])
            (Ring.v 1 - Ring.v 0) (-(Ring.v 0 - Ring.v 1)) rfl) (SFrac.eqv_refl _)
          (sub_le_of_le_add hA))
    -- (b) |q⁺ − q| ≤ 1/2ⁱ  and  (c) |q − xₙ| ≤ 1/2ⁱ + 1/2ⁿ
    have hb : le (dist (clamp q) q) (dyadic i) := dist_clamp_self_le (hx i) (dyadic_nonneg i)
    have hc := x.reg i n
    have tri : le (dist (SFrac.mul s s) (x.seq n))
        (SFrac.add (SFrac.add (dist (SFrac.mul s s) (clamp q)) (dist (clamp q) q))
          (dist q (x.seq n))) :=
      le_trans (dist_triangle _ q _) (add_le_add_right _ (dist_triangle _ (clamp q) _))
    -- e (2s + e) ≤ D (2Bs + 1)
    have hprod : le (SFrac.mul e (SFrac.add (SFrac.add s s) e))
        (SFrac.mul D (SFrac.add (SFrac.add Bs Bs) SFrac.one)) :=
      mul_le_mul_nonneg he (add_le_add (add_le_add hsB hsB) he1) (dyadic_nonneg _)
        (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
          (add_le_add (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
            (add_le_add (ofNat_nonneg _) (ofNat_nonneg _))) zero_le_one))
    let X := SFrac.mul D (SFrac.add (SFrac.add (SFrac.add Bs Bs) SFrac.one)
      (SFrac.add SFrac.one (SFrac.add SFrac.one SFrac.one)))
    have hsum : le (SFrac.add (SFrac.add (SFrac.mul e (SFrac.add (SFrac.add s s) e)) (dyadic i))
        (SFrac.add (dyadic i) D)) X :=
      le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D, Bs])
          ((Ring.v 0 * ((Ring.v 1 + Ring.v 1) + 1) + Ring.v 0) + (Ring.v 0 + Ring.v 0))
          (Ring.v 0 * (((Ring.v 1 + Ring.v 1) + 1) + (1 + (1 + 1)))) rfl)
        (add_le_add (add_le_add hprod hi) (add_le_add hi (le_refl D)))
    have hX0 : le SFrac.zero X :=
      mul_nonneg (dyadic_nonneg _) (le_trans (le_refl _) (le_congr (SFrac.add_zero _)
        (SFrac.eqv_refl _) (add_le_add (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
          (add_le_add (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
            (add_le_add (ofNat_nonneg _) (ofNat_nonneg _))) zero_le_one))
          (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _) (add_le_add zero_le_one
            (le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
              (add_le_add zero_le_one zero_le_one)))))))
    -- X ≤ X + X = (Bs + 2) · 4D
    have c2 : ofNat (bound (sqrt x) + 2) ≈q SFrac.add Bs (SFrac.add SFrac.one SFrac.one) :=
      SFrac.eqv_trans (ofNat_add (bound (sqrt x)) 2)
        (SFrac.add_congr (SFrac.eqv_refl _) (rfl : ofNat 2 ≈q SFrac.add SFrac.one SFrac.one))
    have ring : SFrac.mul (SFrac.add Bs (SFrac.add SFrac.one SFrac.one)) (four n) ≈q
        SFrac.add X X :=
      Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D, Bs])
        ((Ring.v 1 + (1 + 1)) * ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)))
        (Ring.v 0 * (((Ring.v 1 + Ring.v 1) + 1) + (1 + (1 + 1))) +
          Ring.v 0 * (((Ring.v 1 + Ring.v 1) + 1) + (1 + (1 + 1)))) rfl
    have eXX : SFrac.add X X ≈q SFrac.mul (ofNat (bound (sqrt x) + 2)) (four n) :=
      SFrac.eqv_symm (SFrac.eqv_trans (SFrac.mul_congr c2 (SFrac.eqv_refl _)) ring)
    have hXX : le X (SFrac.add X X) := le_add_of_nonneg X hX0
    have hfin : le X (SFrac.mul (ofNat (bound (sqrt x) + 2)) (four n)) :=
      le_congr (SFrac.eqv_refl X) eXX hXX
    exact le_trans tri (le_trans (add_le_add (add_le_add ha hb) hc) (le_trans hsum hfin))

/-! ## Uniqueness of nonnegative square roots -/

theorem nonNeg_ofRat {q : SFrac} (h : le SFrac.zero q) : NonNeg (ofRat q) := fun n =>
  le_trans (neg_nonpos (dyadic_nonneg n)) h

/-- Every square is nonnegative. -/
theorem nonNeg_mul_self (x : Real) : NonNeg (mul x x) := fun n =>
  le_trans (neg_nonpos (dyadic_nonneg n)) (sq_nonneg _)

theorem not_pos_zero : ¬ Pos zero := fun ⟨n, h⟩ => h (dyadic_nonneg n)

/-- A positive real plus a nonnegative one is positive. -/
theorem pos_add_nonneg {a b : Real} (ha : Pos a) (hb : NonNeg b) : Pos (add a b) :=
  let ⟨j, N, hN⟩ := pos_eventually ha
  pos_of_eventually (j := j + 1) (N := N + j) fun m hm =>
    have hjm : j + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left j N) hm)
    have h1 : le (dyadic j) (a.seq (m + 1)) :=
      hN (m + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right N j) hm))
    have h2 := hb (m + 1)
    -- d_{j+1} + d_{m+1} ≤ dⱼ, so d_{j+1} ≤ dⱼ − d_{m+1} ≤ a + b
    have h3 : le (SFrac.add (dyadic (j + 1)) (dyadic (m + 1))) (dyadic j) :=
      le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j) (add_le_add_left _ (dyadic_anti hjm))
    le_trans (le_sub_of_add_le (le_congr (SFrac.add_comm _ _) (SFrac.eqv_refl _) h3))
      (le_congr (SFrac.eqv_refl _) (SFrac.eqv_refl _) (add_le_add h1 h2))

theorem not_lt_of_sq_eqv {s t : Real} (hs : NonNeg s) (h : Eqv (mul s s) (mul t t))
    (hlt : Lt s t) : False :=
  have hpt : Pos t := pos_congr (Ring.eqv_of_check cring (Ring.env cring [s, t])
    ((Ring.v 1 - Ring.v 0) + Ring.v 0) (Ring.v 1) rfl) (pos_add_nonneg hlt hs)
  have hprod : Pos (mul (add t (neg s)) (add t s)) := pos_mul hlt (pos_add_nonneg hpt hs)
  have hzero : Eqv (mul (add t (neg s)) (add t s)) zero :=
    eqv_trans (Ring.eqv_of_check cring (Ring.env cring [s, t])
        ((Ring.v 1 - Ring.v 0) * (Ring.v 1 + Ring.v 0)) (Ring.v 1 * Ring.v 1 - Ring.v 0 * Ring.v 0)
        rfl)
      (eqv_trans (add_congr (eqv_refl _) (neg_congr h)) (add_neg _))
  not_pos_zero (pos_congr hzero hprod)

/-- Nonnegative square roots are unique. -/
theorem eqv_of_mul_self_eqv {s t : Real} (hs : NonNeg s) (ht : NonNeg t)
    (h : Eqv (mul s s) (mul t t)) : Eqv s t :=
  eqv_of_not_apart fun ha => ha.elim (not_lt_of_sq_eqv hs h)
    (not_lt_of_sq_eqv ht (eqv_symm h))

/-- The square root of a square of a nonnegative real is that real. -/
theorem sqrt_mul_self_eqv {x : Real} (hx : NonNeg x) : Eqv (sqrt (mul x x)) x :=
  eqv_of_mul_self_eqv (sqrt_nonneg _) hx (sqrt_mul_self (nonNeg_mul_self x))

/-! ## The golden ratio and the radial tower -/

/-- `√5`. -/
def sqrt5 : Real := sqrt (ofRat SFrac.five)

theorem sqrt5_mul_self : Eqv (mul sqrt5 sqrt5) (ofRat SFrac.five) :=
  sqrt_mul_self (nonNeg_ofRat SFrac.five_nonneg)

/-- `φ = (1 + √5)/2`. -/
def phi : Real := mul (add one sqrt5) (ofRat half)

theorem phi_nonneg : NonNeg phi := fun n =>
  le_trans (neg_nonpos (dyadic_nonneg n)) (mul_nonneg (le_congr (SFrac.add_zero _)
    (SFrac.eqv_refl _) (add_le_add zero_le_one (sqrtApprox_nonneg _ _)))
    (le_of_lt (dyadic_pos 1)))

/-- `φ² = φ + 1`. -/
theorem phi_mul_self : Eqv (mul phi phi) (add phi one) := by
  let h := ofRat half
  let r := sqrt5
  let F := ofRat SFrac.five
  let five := Ring.eval cring (Ring.env cring []) 5
  -- φ² − (φ + 1) = h²((r² − F) + (F − 5)) + (h(3 + r) + 1)((h + h) − 1)
  have ring : Eqv (add (mul phi phi) (neg (add phi one)))
      (add (mul (mul h h) (add (add (mul r r) (neg F)) (add F (neg five))))
        (mul (add (mul h (add (Ring.eval cring (Ring.env cring []) 3) r)) one)
          (add (add h h) (neg one)))) :=
    Ring.eqv_of_check cring (Ring.env cring [h, r, F])
      (((1 + Ring.v 1) * Ring.v 0) * ((1 + Ring.v 1) * Ring.v 0) - ((1 + Ring.v 1) * Ring.v 0 + 1))
      ((Ring.v 0 * Ring.v 0) * ((Ring.v 1 * Ring.v 1 - Ring.v 2) + (Ring.v 2 - 5)) +
        (Ring.v 0 * (3 + Ring.v 1) + 1) * ((Ring.v 0 + Ring.v 0) - 1)) rfl
  have z1 : Eqv (add (mul r r) (neg F)) zero :=
    eqv_trans (add_congr sqrt5_mul_self (eqv_refl _)) (add_neg _)
  have z2 : Eqv (add F (neg five)) zero := eqv_of_pointwise fun _ => rfl
  have z3 : Eqv (add (add h h) (neg one)) zero := eqv_of_pointwise fun _ => rfl
  have zero_rhs : Eqv (add (mul (mul h h) (add (add (mul r r) (neg F)) (add F (neg five))))
      (mul (add (mul h (add (Ring.eval cring (Ring.env cring []) 3) r)) one)
        (add (add h h) (neg one)))) zero :=
    eqv_trans (add_congr (mul_congr (eqv_refl _) (eqv_trans (add_congr z1 z2) (add_zero _)))
        (mul_congr (eqv_refl _) z3))
      (eqv_trans (add_congr (Ring.CRing.mul_zero cring _) (Ring.CRing.mul_zero cring _))
        (add_zero _))
  exact Ring.CRing.eqv_of_add_neg_eqv_zero cring (eqv_trans ring zero_rhs)

/-- The radial halving tower: level `0` is `φ²`, and each level is the square root of the
last. In the isometric presentation (32) the levels are `1, ½, ¼, …`; here `φ², φ, √φ, …`. -/
def radial : Nat → Real
  | 0 => mul phi phi
  | n + 1 => sqrt (radial n)

theorem radial_nonneg : ∀ n, NonNeg (radial n)
  | 0 => nonNeg_mul_self phi
  | _ + 1 => sqrt_nonneg _

/-- Each level squares to the last: radial halving is taking square roots. -/
theorem radial_succ_mul_self (n : Nat) :
    Eqv (mul (radial (n + 1)) (radial (n + 1))) (radial n) :=
  sqrt_mul_self (radial_nonneg n)

/-- Each level is the geometric mean of `1` and the last: the radial mediator. -/
theorem radial_mid (n : Nat) : Mid Eqv mul one (radial n) (radial (n + 1)) :=
  eqv_trans (radial_succ_mul_self n) (eqv_symm (Ring.CRing.one_mul cring _))

/-- The first level below `φ²` is `φ`. -/
theorem radial_one : Eqv (radial 1) phi := sqrt_mul_self_eqv phi_nonneg

/-- `√φ`, the second level, squares to `φ`: the quarter-point of the radial tower. -/
theorem radial_two_mul_self : Eqv (mul (radial 2) (radial 2)) phi :=
  eqv_trans (radial_succ_mul_self 1) radial_one

/-- `√φ` is the geometric mean of `1` and `φ`. -/
theorem mid_one_phi_radial_two : Mid Eqv mul one phi (radial 2) :=
  eqv_trans radial_two_mul_self (eqv_symm (Ring.CRing.one_mul cring _))

end Real

end NumberTheory
