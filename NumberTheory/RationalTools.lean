import NumberTheory.RingInstances

/-!
# Tools on the rationals for the limit step

Infrastructure for the reals (Paper IV), on the signed fractions `SFrac` of module 21. No axioms.

* **Sign and magnitude.** The integer `a − b` is computed as `±m` by structural recursion, without
  subtraction (`signMag`, `isometric_signMag`); every rational is `±m / d` (`eqv_signMag`).
* **Absolute value** (`abs`): nonnegative, `±p`, unique with these properties, respects equality;
  `|p + q| ≤ |p| + |q|`, `|p q| = |p| |q|` (`abs_nonneg`, `abs_cases`, `abs_unique`,
  `abs_congr`, `abs_add_le`, `abs_mul`).
* **Order.** `≤` is decidable (`decLe`); the strict order `lt p q := ¬ q ≤ p` and its laws,
  including compatibility with addition (`add_lt_add_right`, `lt_add_of_pos`).
* **A computed inverse** (`inv`): a function, not only an existence statement as in module 21;
  `p · inv p = 1` for `p ≠ 0` (`mul_inv`), and it respects equality (`inv_congr`).
* **Numerals in the normalizer** evaluate to the rationals they name (`eval_numeral`).
* **Archimedean property and dyadics.** Every rational is below a natural (`le_ofNat_num`). The
  dyadic `dyadic n = 1 / 2ⁿ` halves exactly (`dyadic_add_dyadic`), and below every positive
  rational lies a dyadic (`dyadic_le`).
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Natural-number facts -/

theorem two_pow_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (two_pow_pos n) (Nat.zero_lt_succ 1)

theorem le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
    show n + 1 ≤ 2 ^ n * 2
    rw [Nat.mul_two]
    exact Nat.add_le_add (le_two_pow n) (two_pow_pos n)

namespace SFrac

local infix:50 " ≈q " => Eqv

/-! ## Sign and magnitude -/

/-- The integer `a − b` as a sign and a magnitude: `(false, m)` is `+m`, `(true, m)` is `−m`. -/
def signMag : Nat → Nat → Bool × Nat
  | 0, b => (true, b)
  | a + 1, 0 => (false, a + 1)
  | a + 1, b + 1 => signMag a b

/-- The integer with a given sign and magnitude. -/
def ofSignMag : Bool × Nat → Weight
  | (false, m) => zofNat m
  | (true, m) => zneg (zofNat m)

theorem isometric_signMag : ∀ a b : Nat, Isometric (mkW a b) (ofSignMag (signMag a b))
  | 0, b => show 0 + b = b + 0 from Nat.zero_add b
  | _ + 1, 0 => isometric_refl _
  | a + 1, b + 1 =>
    have h : a + ofSignMag (signMag a b) true = b + ofSignMag (signMag a b) false :=
      isometric_signMag a b
    show a + 1 + ofSignMag (signMag a b) true = b + 1 + ofSignMag (signMag a b) false from
      (Nat.succ_add _ _).trans ((congrArg Nat.succ h).trans (Nat.succ_add _ _).symm)

/-- The numerator of `p` read as a sign and a magnitude. -/
abbrev sm (p : SFrac) : Bool × Nat := signMag (p.num false) (p.num true)

/-- Every rational is `±m / d`. -/
theorem eqv_signMag (p : SFrac) : p ≈q ⟨ofSignMag (sm p), p.den, p.den_pos⟩ :=
  isometric_scale (isometric_congr (mkW_eq p.num) (fun _ => rfl) (isometric_signMag _ _)) p.den

theorem zneg_zneg_pt (w : Weight) : ∀ b, zneg (zneg w) b = w b
  | false => rfl
  | true => rfl

/-! ## Order -/

/-- `≤` on rationals is decidable. -/
def decLe (p q : SFrac) : Decidable (le p q) := Nat.decLe _ _

/-- The strict order. -/
def lt (p q : SFrac) : Prop := ¬ le q p

theorem lt_def (p q : SFrac) : lt p q = ¬ le q p := rfl

theorem le_of_lt {p q : SFrac} (h : lt p q) : le p q := (le_total p q).resolve_right h

theorem lt_irrefl (p : SFrac) : ¬ lt p p := fun h => h (le_refl p)

theorem lt_of_lt_of_le {p q r : SFrac} (h₁ : lt p q) (h₂ : le q r) : lt p r :=
  fun h => h₁ (le_trans h₂ h)

theorem lt_of_le_of_lt {p q r : SFrac} (h₁ : le p q) (h₂ : lt q r) : lt p r :=
  fun h => h₂ (le_trans h h₁)

theorem lt_congr {p p' q q' : SFrac} (hp : p ≈q p') (hq : q ≈q q') (h : lt p q) : lt p' q' :=
  fun h' => h (le_congr (eqv_symm hq) (eqv_symm hp) h')

/-- Comparison is decided: `p < q` or `q ≤ p`. -/
theorem lt_or_le (p q : SFrac) : lt p q ∨ le q p :=
  match decLe q p with
  | isTrue h => Or.inr h
  | isFalse h => Or.inl h

theorem add_le_add {a b c d : SFrac} (h₁ : le a b) (h₂ : le c d) : le (add a c) (add b d) :=
  le_trans (add_le_add_right c h₁)
    (le_congr (add_comm c b) (add_comm d b) (add_le_add_right b h₂))

theorem neg_nonpos {x : SFrac} (h : le zero x) : le (neg x) zero :=
  le_congr (eqv_refl _) neg_zero (neg_le_neg h)

theorem nonpos_of_neg_nonneg {x : SFrac} (h : le zero (neg x)) : le x zero :=
  le_congr (neg_neg x) neg_zero (neg_le_neg h)

theorem eqv_zero_of_nonneg_of_neg_nonneg {x : SFrac} (h₁ : le zero x) (h₂ : le zero (neg x)) :
    x ≈q zero :=
  le_antisymm (nonpos_of_neg_nonneg h₂) h₁

/-- `(a − b) + b = a`. -/
theorem sub_add_cancel (a b : SFrac) : add (add a (neg b)) b ≈q a :=
  Ring.eqv_of_check cring (Ring.env cring [a, b]) ((Ring.v 0 - Ring.v 1) + Ring.v 1) (Ring.v 0) rfl

/-- `(a + b) − b = a`. -/
theorem add_sub_cancel (a b : SFrac) : add (add a b) (neg b) ≈q a :=
  Ring.eqv_of_check cring (Ring.env cring [a, b]) ((Ring.v 0 + Ring.v 1) - Ring.v 1) (Ring.v 0) rfl

theorem le_add_of_sub_le {a b c : SFrac} (h : le (add a (neg b)) c) : le a (add c b) :=
  le_congr (sub_add_cancel a b) (eqv_refl _) (add_le_add_right b h)

theorem le_of_add_le_add_right {a b : SFrac} (c : SFrac) (h : le (add a c) (add b c)) : le a b :=
  le_congr (add_sub_cancel a c) (add_sub_cancel b c) (add_le_add_right (neg c) h)

theorem add_le_add_left {a b : SFrac} (c : SFrac) (h : le a b) : le (add c a) (add c b) :=
  le_congr (add_comm a c) (add_comm b c) (add_le_add_right c h)

theorem add_lt_add_right {a b : SFrac} (c : SFrac) (h : lt a b) : lt (add a c) (add b c) :=
  fun h' => h (le_of_add_le_add_right c h')

theorem add_lt_add_left {a b : SFrac} (c : SFrac) (h : lt a b) : lt (add c a) (add c b) :=
  lt_congr (add_comm a c) (add_comm b c) (add_lt_add_right c h)

/-- Adding a positive quantity increases. -/
theorem lt_add_of_pos (a : SFrac) {u : SFrac} (hu : lt zero u) : lt a (add a u) :=
  lt_congr (zero_add a) (add_comm u a) (add_lt_add_right a hu)

/-- `p < q` exactly when `0 < q − p`. -/
theorem sub_pos_of_lt {p q : SFrac} (h : lt p q) : lt zero (add q (neg p)) :=
  lt_congr (add_neg p) (eqv_refl _) (add_lt_add_right (neg p) h)

/-! ## Absolute value -/

/-- The absolute value: the magnitude over the denominator. -/
def abs (p : SFrac) : SFrac := ⟨zofNat (sm p).2, p.den, p.den_pos⟩

theorem abs_def (p : SFrac) : abs p = ⟨zofNat (sm p).2, p.den, p.den_pos⟩ := rfl

theorem abs_nonneg (p : SFrac) : le zero (abs p) := (le_zero_iff _).2 (Nat.zero_le _)

/-- The absolute value is `p` or `−p`. -/
theorem abs_cases (p : SFrac) : abs p ≈q p ∨ abs p ≈q neg p := by
  have e := eqv_signMag p
  show (⟨zofNat (sm p).2, p.den, p.den_pos⟩ : SFrac) ≈q p ∨
    (⟨zofNat (sm p).2, p.den, p.den_pos⟩ : SFrac) ≈q neg p
  generalize sm p = s at e ⊢
  obtain ⟨b, m⟩ := s
  cases b with
  | false => exact Or.inl (eqv_symm e)
  | true =>
    exact Or.inr (eqv_trans
      (eqv_of_eq (q := neg ⟨zneg (zofNat m), p.den, p.den_pos⟩)
        (fun x => (zneg_zneg_pt (zofNat m) x).symm) rfl)
      (neg_congr (eqv_symm e)))

/-- The absolute value is the unique nonnegative `±p`. -/
theorem abs_unique {x y : SFrac} (hy : le zero y) (h : y ≈q x ∨ y ≈q neg x) : abs x ≈q y := by
  have ha := abs_nonneg x
  rcases abs_cases x with hx | hx <;> rcases h with h | h
  · exact eqv_trans hx (eqv_symm h)
  · have h0 : x ≈q zero := eqv_zero_of_nonneg_of_neg_nonneg (le_congr (eqv_refl _) hx ha)
      (le_congr (eqv_refl _) h hy)
    exact eqv_trans hx (eqv_trans h0 (eqv_symm (eqv_trans h (eqv_trans (neg_congr h0) neg_zero))))
  · have h0 : x ≈q zero := eqv_zero_of_nonneg_of_neg_nonneg (le_congr (eqv_refl _) h hy)
      (le_congr (eqv_refl _) hx ha)
    exact eqv_trans hx (eqv_trans (eqv_trans (neg_congr h0) neg_zero)
      (eqv_symm (eqv_trans h h0)))
  · exact eqv_trans hx (eqv_symm h)

theorem abs_congr {p q : SFrac} (h : p ≈q q) : abs p ≈q abs q :=
  abs_unique (abs_nonneg q) ((abs_cases q).elim
    (fun hq => Or.inl (eqv_trans hq (eqv_symm h)))
    (fun hq => Or.inr (eqv_trans hq (neg_congr (eqv_symm h)))))

theorem abs_neg (p : SFrac) : abs (neg p) ≈q abs p :=
  abs_unique (abs_nonneg p) ((abs_cases p).elim
    (fun h => Or.inr (eqv_trans h (eqv_symm (neg_neg p)))) (fun h => Or.inl h))

theorem le_abs (p : SFrac) : le p (abs p) :=
  (abs_cases p).elim (fun h => le_congr (eqv_refl _) (eqv_symm h) (le_refl p))
    (fun h => le_trans (nonpos_of_neg_nonneg (le_congr (eqv_refl _) h (abs_nonneg p)))
      (abs_nonneg p))

theorem neg_le_abs (p : SFrac) : le (neg p) (abs p) :=
  le_congr (eqv_refl _) (abs_neg p) (le_abs (neg p))

theorem abs_le {x c : SFrac} (h₁ : le x c) (h₂ : le (neg x) c) : le (abs x) c :=
  (abs_cases x).elim (fun h => le_congr (eqv_symm h) (eqv_refl _) h₁)
    (fun h => le_congr (eqv_symm h) (eqv_refl _) h₂)

/-- The triangle inequality. -/
theorem abs_add_le (p q : SFrac) : le (abs (add p q)) (add (abs p) (abs q)) :=
  abs_le (add_le_add (le_abs p) (le_abs q))
    (le_congr (eqv_symm (neg_add p q)) (eqv_refl _) (add_le_add (neg_le_abs p) (neg_le_abs q)))

theorem abs_mul (p q : SFrac) : abs (mul p q) ≈q mul (abs p) (abs q) :=
  (abs_unique (mul_nonneg (abs_nonneg p) (abs_nonneg q)) (by
    rcases abs_cases p with hp | hp <;> rcases abs_cases q with hq | hq
    · exact Or.inl (mul_congr hp hq)
    · exact Or.inr (eqv_trans (mul_congr hp hq) (neg_mul_right p q))
    · exact Or.inr (eqv_trans (mul_congr hp hq) (neg_mul_left p q))
    · exact Or.inl (eqv_trans (mul_congr hp hq) (neg_mul_neg p q))))

/-! ## A computed inverse -/

/-- The inverse of `±m / d`: `±d / m`, and `0` for `m = 0`. -/
def invOf (d : Nat) : Bool × Nat → SFrac
  | (false, 0) => zero
  | (true, 0) => zero
  | (false, m + 1) => ⟨zofNat d, m + 1, Nat.succ_pos m⟩
  | (true, m + 1) => ⟨zneg (zofNat d), m + 1, Nat.succ_pos m⟩

/-- The inverse of a rational, computed; `inv 0 = 0`. -/
def inv (p : SFrac) : SFrac := invOf p.den (sm p)

theorem inv_def (p : SFrac) : inv p = invOf p.den (sm p) := rfl

theorem mul_inv {p : SFrac} (hp : ¬ p ≈q zero) : mul p (inv p) ≈q one := by
  have e := eqv_signMag p
  show mul p (invOf p.den (sm p)) ≈q one
  generalize sm p = s at e ⊢
  obtain ⟨b, m⟩ := s
  cases m with
  | zero =>
    exfalso
    apply hp
    cases b with
    | false => exact eqv_trans e ((eqv_zero_iff _).2 rfl)
    | true => exact eqv_trans e ((eqv_zero_iff _).2 rfl)
  | succ n =>
    refine eqv_trans (mul_congr e (eqv_refl _)) ?_
    cases b with
    | false =>
      exact isometric_trans (isometric_scale (zofNat_mul (n + 1) p.den) 1) (inv_key (n + 1) p.den)
    | true =>
      exact isometric_trans
        (isometric_scale (isometric_trans (zmul_zneg_zneg _ _) (zofNat_mul (n + 1) p.den)) 1)
        (inv_key (n + 1) p.den)

theorem inv_congr {p q : SFrac} (hp : ¬ p ≈q zero) (h : p ≈q q) : inv p ≈q inv q :=
  have hq : ¬ q ≈q zero := fun h0 => hp (eqv_trans h h0)
  eqv_trans (eqv_symm (mul_one (inv p)))
    (eqv_trans (mul_congr (eqv_refl _) (eqv_symm (mul_inv hq)))
      (eqv_trans (eqv_symm (mul_assoc _ _ _))
        (eqv_trans (mul_congr (eqv_trans (mul_comm _ _)
            (eqv_trans (mul_congr (eqv_symm h) (eqv_refl _)) (mul_inv hp))) (eqv_refl _))
          (one_mul _))))

/-! ## Numerals in the normalizer -/

/-- The normalizer's numeral `n` evaluates to the rational `n`. -/
theorem eval_numeral (ρ : Nat → SFrac) : ∀ n : Nat,
    Ring.eval cring ρ (Ring.numeral n) ≈q ofInt (zofNat n)
  | 0 => eqv_refl _
  | 1 => eqv_refl _
  | n + 2 => by
    refine eqv_trans (add_congr (eval_numeral ρ (n + 1)) (eqv_refl one)) ?_
    show ((n + 1) * 1 + 1 * 1) * 1 + 0 * (1 * 1) = (0 * 1 + 0 * 1) * 1 + (n + 2) * (1 * 1)
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.add_zero,
      Nat.zero_add]

/-! ## The Archimedean property and the dyadics -/

/-- Every rational lies below a natural: `p ≤ a` where `p = (a − b) / d`. -/
theorem le_ofNat_num (p : SFrac) : le p (ofInt (zofNat (p.num false))) := by
  show p.num false * 1 + 0 * p.den ≤ p.num false * p.den + p.num true * 1
  rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ p.den_pos) (Nat.le_add_right _ _)

/-- The dyadic `1 / 2ⁿ`. -/
def dyadic (n : Nat) : SFrac := ⟨zofNat 1, 2 ^ n, two_pow_pos n⟩

theorem dyadic_nonneg (n : Nat) : le zero (dyadic n) := (le_zero_iff _).2 (Nat.zero_le _)

theorem dyadic_pos (n : Nat) : lt zero (dyadic n) := fun h => by
  have h' : 1 * 1 + 0 * 2 ^ n ≤ 0 * 2 ^ n + 0 * 1 := h
  rw [Nat.mul_one, Nat.mul_one, Nat.zero_mul] at h'
  exact Nat.not_succ_le_zero 0 h'

/-- Halving: `1 / 2ⁿ⁺¹ + 1 / 2ⁿ⁺¹ = 1 / 2ⁿ`. -/
theorem dyadic_add_dyadic (n : Nat) : add (dyadic (n + 1)) (dyadic (n + 1)) ≈q dyadic n := by
  show (1 * 2 ^ (n + 1) + 1 * 2 ^ (n + 1)) * 2 ^ n + 0 * (2 ^ (n + 1) * 2 ^ (n + 1)) =
    (0 * 2 ^ (n + 1) + 0 * 2 ^ (n + 1)) * 2 ^ n + 1 * (2 ^ (n + 1) * 2 ^ (n + 1))
  have key : (2 ^ (n + 1) + 2 ^ (n + 1)) * 2 ^ n = 2 ^ (n + 1) * 2 ^ (n + 1) := by
    rw [← Nat.mul_two]
    show 2 ^ n * 2 * 2 * 2 ^ n = 2 ^ n * 2 * (2 ^ n * 2)
    rw [mul_assoc' (2 ^ n * 2) 2 (2 ^ n), Nat.mul_comm 2 (2 ^ n)]
  have e1 : 1 * 2 ^ (n + 1) + 1 * 2 ^ (n + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [Nat.one_mul]
  have e2 : 0 * 2 ^ (n + 1) + 0 * 2 ^ (n + 1) = 0 := by rw [Nat.zero_mul]
  have e3 : 0 * (2 ^ (n + 1) * 2 ^ (n + 1)) = 0 := Nat.zero_mul _
  rw [e1, e2, e3, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add]
  exact key

/-- Below every positive rational lies a dyadic: `1 / 2ᵈ ≤ ε` where `d` is its denominator. -/
theorem dyadic_le {ε : SFrac} (hε : lt zero ε) : le (dyadic ε.den) ε := by
  have hab : ε.num true < ε.num false := by
    apply Nat.lt_of_not_le
    intro h
    apply hε
    show ε.num false * 1 + 0 * ε.den ≤ 0 * ε.den + ε.num true * 1
    rw [Nat.mul_one, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact h
  show 1 * ε.den + ε.num true * 2 ^ ε.den ≤ ε.num false * 2 ^ ε.den + 0 * ε.den
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have h1 : (ε.num true + 1) * 2 ^ ε.den ≤ ε.num false * 2 ^ ε.den :=
    Nat.mul_le_mul_right _ hab
  rw [add_mul', Nat.one_mul] at h1
  exact Nat.le_trans (by rw [Nat.add_comm]; exact Nat.add_le_add_left (le_two_pow _) _) h1

end SFrac

end NumberTheory
