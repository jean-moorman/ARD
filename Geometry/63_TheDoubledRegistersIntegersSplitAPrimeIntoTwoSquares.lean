import Geometry.«62_PairingEachUnitWithItsInverseMakesMinusOneASquare»

/-!
# 63 — The doubled register's integers split a prime into two squares

(Title approved by the author 2026-12-22. Second half of the Gaussian route to sums of two
squares, chosen by the author 2026-12-22.) No axioms.

* **The Gaussian integers** (`Gauss.G`: pairs of module 20's integers, `a + bi`) are a commutative ring
  up to componentwise equality (`Gauss.gcring`), so their identities are checked by the normalizer.
* **The norm** `N(a + bi) = a² + b²` (`Gauss.nrm`, a natural, through magnitudes `Gauss.mag`) is
  multiplicative (`Gauss.nrm_mul`), `z z̄ = N(z)` (`Gauss.mul_conj`), and only `0` has norm `0`
  (`Gauss.eqv_zero_of_nrm`).
* **Euclidean division** (`Gauss.div_half`), for `w ≠ 0`: rounding each coordinate of `z w̄` to the nearest
  multiple of `N(w)` (`Gauss.round`) leaves a remainder of norm at most `N(w)/2`.
* **A common divisor with Bézout's coefficients** (`Gauss.gcd_exists`), by the Euclidean algorithm.
* **Every prime `p = 4k + 1` is a sum of two squares** (`Gauss.two_squares_gauss`): `p` divides
  `x² + 1` for `x = (2k)!` (module 62), and every prime dividing some `x² + 1` is a sum of two squares
  (`Gauss.two_squares_of_dvd`): a common divisor `g` of `p` and `x + i` that is a combination of
  them has norm dividing `p²` (`Gauss.divisors_sq`); norm `1` or `p²` would make `p` divide `x ∓ i`,
  hence `±1` (`Gauss.not_pm_one`); so `N(g) = p`.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Squares

namespace Gauss

/-! ## The Gaussian integers -/

/-- Gaussian integers `a + bi`, over the integers of module 20. -/
abbrev G : Type := Weight × Weight

/-- Componentwise equality. -/
def Eqv (z w : G) : Prop := Isometric z.1 w.1 ∧ Isometric z.2 w.2

theorem eqv_def (z w : G) : Eqv z w = (Isometric z.1 w.1 ∧ Isometric z.2 w.2) := rfl

def zero : G := (zofNat 0, zofNat 0)
def one : G := (zofNat 1, zofNat 0)
def add (z w : G) : G := (zadd z.1 w.1, zadd z.2 w.2)
def neg (z : G) : G := (zneg z.1, zneg z.2)
/-- `(a + bi)(c + di) = (ac − bd) + (ad + bc)i`. -/
def mul (z w : G) : G := (zadd (zmul z.1 w.1) (zneg (zmul z.2 w.2)), zadd (zmul z.1 w.2) (zmul z.2 w.1))
/-- The conjugate. -/
def conj (z : G) : G := (z.1, zneg z.2)
/-- An integer. -/
def ofZ (a : Weight) : G := (a, zofNat 0)

theorem eqv_refl (z : G) : Eqv z z := ⟨isometric_refl _, isometric_refl _⟩
theorem eqv_symm {z w : G} (h : Eqv z w) : Eqv w z := ⟨isometric_symm h.1, isometric_symm h.2⟩
theorem eqv_trans {z w u : G} (h₁ : Eqv z w) (h₂ : Eqv w u) : Eqv z u :=
  ⟨isometric_trans h₁.1 h₂.1, isometric_trans h₁.2 h₂.2⟩

theorem add_congr {z z' w w' : G} (h₁ : Eqv z z') (h₂ : Eqv w w') : Eqv (add z w) (add z' w') :=
  ⟨zadd_congr h₁.1 h₂.1, zadd_congr h₁.2 h₂.2⟩
theorem neg_congr {z z' : G} (h : Eqv z z') : Eqv (neg z) (neg z') := ⟨zneg_congr h.1, zneg_congr h.2⟩
theorem mul_congr {z z' w w' : G} (h₁ : Eqv z z') (h₂ : Eqv w w') : Eqv (mul z w) (mul z' w') :=
  ⟨zadd_congr (zmul_congr h₁.1 h₂.1) (zneg_congr (zmul_congr h₁.2 h₂.2)),
   zadd_congr (zmul_congr h₁.1 h₂.2) (zmul_congr h₁.2 h₂.1)⟩
theorem conj_congr {z z' : G} (h : Eqv z z') : Eqv (conj z) (conj z') := ⟨h.1, zneg_congr h.2⟩

/-- Componentwise identities by the normalizer. -/
theorem eqv_of_check (ρ : Nat → Weight) (a b c d : Ring.Expr) (h₁ : Ring.check a c = true)
    (h₂ : Ring.check b d = true) :
    Eqv (Ring.eval zcring ρ a, Ring.eval zcring ρ b) (Ring.eval zcring ρ c, Ring.eval zcring ρ d) :=
  ⟨Ring.eqv_of_check zcring ρ a c h₁, Ring.eqv_of_check zcring ρ b d h₂⟩

/-- **The Gaussian integers are a commutative ring** (for the normalizer). -/
def gcring : Ring.CRing G where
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
  add_assoc := fun x y z => eqv_of_check (Ring.env zcring [x.1, x.2, y.1, y.2, z.1, z.2])
    (Ring.v 0 + Ring.v 2 + Ring.v 4) (Ring.v 1 + Ring.v 3 + Ring.v 5) (Ring.v 0 + (Ring.v 2 + Ring.v 4)) (Ring.v 1 + (Ring.v 3 + Ring.v 5)) rfl rfl
  add_comm := fun x y => eqv_of_check (Ring.env zcring [x.1, x.2, y.1, y.2])
    (Ring.v 0 + Ring.v 2) (Ring.v 1 + Ring.v 3) (Ring.v 2 + Ring.v 0) (Ring.v 3 + Ring.v 1) rfl rfl
  add_zero := fun x => eqv_of_check (Ring.env zcring [x.1, x.2]) (Ring.v 0 + 0) (Ring.v 1 + 0) (Ring.v 0) (Ring.v 1) rfl rfl
  add_neg := fun x => eqv_of_check (Ring.env zcring [x.1, x.2]) (Ring.v 0 + -Ring.v 0) (Ring.v 1 + -Ring.v 1) 0 0 rfl rfl
  mul_assoc := fun x y z => eqv_of_check (Ring.env zcring [x.1, x.2, y.1, y.2, z.1, z.2])
    ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) * Ring.v 4 + -((Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) * Ring.v 5))
    ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) * Ring.v 5 + (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) * Ring.v 4)
    (Ring.v 0 * (Ring.v 2 * Ring.v 4 + -(Ring.v 3 * Ring.v 5)) + -(Ring.v 1 * (Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 4)))
    (Ring.v 0 * (Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 4) + Ring.v 1 * (Ring.v 2 * Ring.v 4 + -(Ring.v 3 * Ring.v 5))) rfl rfl
  mul_comm := fun x y => eqv_of_check (Ring.env zcring [x.1, x.2, y.1, y.2])
    (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) (Ring.v 2 * Ring.v 0 + -(Ring.v 3 * Ring.v 1)) (Ring.v 2 * Ring.v 1 + Ring.v 3 * Ring.v 0) rfl rfl
  mul_one := fun x => eqv_of_check (Ring.env zcring [x.1, x.2])
    (Ring.v 0 * 1 + -(Ring.v 1 * 0)) (Ring.v 0 * 0 + Ring.v 1 * 1) (Ring.v 0) (Ring.v 1) rfl rfl
  mul_add := fun x y z => eqv_of_check (Ring.env zcring [x.1, x.2, y.1, y.2, z.1, z.2])
    (Ring.v 0 * (Ring.v 2 + Ring.v 4) + -(Ring.v 1 * (Ring.v 3 + Ring.v 5))) (Ring.v 0 * (Ring.v 3 + Ring.v 5) + Ring.v 1 * (Ring.v 2 + Ring.v 4))
    (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3) + (Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 5))) (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2 + (Ring.v 0 * Ring.v 5 + Ring.v 1 * Ring.v 4)) rfl rfl

/-- `g` divides `z`. -/
def Dvd (g z : G) : Prop := ∃ h, Eqv z (mul g h)

theorem dvd_def (g z : G) : Dvd g z = ∃ h, Eqv z (mul g h) := rfl

/-! ## Magnitudes and the norm -/

/-- The magnitude of an integer, computed. -/
def mag (w : Weight) : Nat := cond (Nat.ble (w true) (w false)) (w false - w true) (w true - w false)

theorem isPM_mag (w : Weight) : IsPM w (mag w) := by
  cases hb : Nat.ble (w true) (w false) with
  | true =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb)
    have hm : mag w = d := by
      show cond (Nat.ble (w true) (w false)) _ _ = d
      rw [hb]; show w false - w true = d; rw [← hd]; exact add_sub_left' _ _
    rw [hm]
    exact Or.inl (show w false + 0 = w true + d from hd.symm)
  | false =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt (le_of_ble_false hb))
    have hm : mag w = d := by
      show cond (Nat.ble (w true) (w false)) _ _ = d
      rw [hb]; show w true - w false = d; rw [← hd]; exact add_sub_left' _ _
    rw [hm]
    exact Or.inr (show w false + d = w true + 0 from hd)

/-- The norm `a² + b²`, as an integer. -/
def nrmZ (z : G) : Weight := zadd (zmul z.1 z.1) (zmul z.2 z.2)

/-- The norm, as a natural. -/
def nrm (z : G) : Nat := mag z.1 * mag z.1 + mag z.2 * mag z.2

theorem nrm_def (z : G) : nrm z = mag z.1 * mag z.1 + mag z.2 * mag z.2 := rfl

theorem nrmZ_eqv (z : G) : Isometric (nrmZ z) (zofNat (nrm z)) :=
  isometric_trans (zadd_congr (zmul_self_of_isPM (isPM_mag _)) (zmul_self_of_isPM (isPM_mag _))) (zofNat_add _ _)

theorem nrmZ_congr {z w : G} (h : Eqv z w) : Isometric (nrmZ z) (nrmZ w) :=
  zadd_congr (zmul_congr h.1 h.1) (zmul_congr h.2 h.2)

theorem nrm_congr {z w : G} (h : Eqv z w) : nrm z = nrm w :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (nrmZ_eqv z)) (isometric_trans (nrmZ_congr h) (nrmZ_eqv w)))

theorem nrmZ_mul (z w : G) : Isometric (nrmZ (mul z w)) (zmul (nrmZ z) (nrmZ w)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [z.1, z.2, w.1, w.2])
    ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) * (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3)) + (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2) * (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2))
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl

/-- **The norm is multiplicative.** -/
theorem nrm_mul (z w : G) : nrm (mul z w) = nrm z * nrm w :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (nrmZ_eqv _)) (isometric_trans (nrmZ_mul z w)
    (isometric_trans (zmul_congr (nrmZ_eqv z) (nrmZ_eqv w)) (zofNat_mul _ _))))

theorem nrm_conj (z : G) : nrm (conj z) = nrm z :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (nrmZ_eqv _)) (isometric_trans
    (Ring.eqv_of_check zcring (Ring.env zcring [z.1, z.2]) (Ring.v 0 * Ring.v 0 + -Ring.v 1 * -Ring.v 1) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl)
    (nrmZ_eqv z)))

/-- `z z̄ = N(z)`. -/
theorem mul_conj (z : G) : Eqv (mul z (conj z)) (ofZ (zofNat (nrm z))) :=
  ⟨isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [z.1, z.2])
      (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * -Ring.v 1)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl) (nrmZ_eqv z),
   Ring.eqv_of_check zcring (Ring.env zcring [z.1, z.2]) (Ring.v 0 * -Ring.v 1 + Ring.v 1 * Ring.v 0) 0 rfl⟩

theorem sq_eq_zero {a b : Nat} (h : a * a + b * b = 0) : a = 0 :=
  match a, h with
  | 0, _ => rfl
  | a + 1, h => absurd (Nat.le_trans (le_mul_self_of_pos (Nat.le_add_left 1 a))
      (Nat.le_trans (Nat.le_add_right _ (b * b)) (Nat.le_of_eq h))) (Nat.not_succ_le_zero a)

/-- **Norm zero is zero.** -/
theorem eqv_zero_of_nrm {z : G} (h : nrm z = 0) : Eqv z zero :=
  have ha : mag z.1 = 0 := sq_eq_zero h
  have hb : mag z.2 = 0 := sq_eq_zero ((Nat.add_comm _ _).trans h)
  ⟨eqv_zero_of_isPM_zero (ha ▸ isPM_mag z.1), eqv_zero_of_isPM_zero (hb ▸ isPM_mag z.2)⟩

/-! ## Euclidean division -/

theorem zofNat_lin (n Q R : Nat) :
    Isometric (zofNat (n * Q + R)) (zadd (zmul (zofNat Q) (zofNat n)) (zofNat R)) :=
  isometric_trans (isometric_symm (zofNat_add _ _))
    (zadd_congr (isometric_trans (isometric_symm (zofNat_mul n Q)) (zmul_comm _ _)) (isometric_refl _))

theorem zofNat_lin' (R S Q : Nat) :
    Isometric (zofNat ((R + S) * Q + R)) (zadd (zmul (zofNat (Q + 1)) (zofNat (R + S))) (zneg (zofNat S))) :=
  isometric_trans (isometric_symm (eval_zofNat (nenv [R, S, Q]) ((Ring.v 0 + Ring.v 1) * Ring.v 2 + Ring.v 0) rfl))
    (isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat R, zofNat S, zofNat Q]) ((Ring.v 0 + Ring.v 1) * Ring.v 2 + Ring.v 0) ((Ring.v 2 + 1) * (Ring.v 0 + Ring.v 1) + -Ring.v 1) rfl)
      (zadd_congr (zmul_congr (eval_zofNat (nenv [Q]) (Ring.v 0 + 1) rfl) (eval_zofNat (nenv [R, S]) (Ring.v 0 + Ring.v 1) rfl))
        (isometric_refl _)))

/-- **Rounding to a multiple**: every integer is `q n + s` with `2|s| ≤ n`. -/
theorem round (u : Weight) {n : Nat} (hn : 0 < n) :
    ∃ q s : Weight, ∃ S : Nat, Isometric u (zadd (zmul q (zofNat n)) s) ∧ IsPM s S ∧ 2 * S ≤ n := by
  obtain ⟨Q, R, hQR, hR⟩ := div_mod_exists (mag u) hn
  have hU := isPM_mag u
  rw [hQR] at hU
  cases hb : Nat.ble (2 * R) n with
  | true =>
    have h2 := Nat.le_of_ble_eq_true hb
    cases hU with
    | inl hpos => exact ⟨zofNat Q, zofNat R, R, isometric_trans hpos (zofNat_lin n Q R), Or.inl (isometric_refl _), h2⟩
    | inr hneg =>
      exact ⟨zneg (zofNat Q), zneg (zofNat R), R, isometric_trans hneg (isometric_trans (zneg_congr (zofNat_lin n Q R))
        (Ring.eqv_of_check zcring (Ring.env zcring [zofNat Q, zofNat n, zofNat R]) (-(Ring.v 0 * Ring.v 1 + Ring.v 2)) (-Ring.v 0 * Ring.v 1 + -Ring.v 2) rfl)), Or.inr (isometric_refl _), h2⟩
  | false =>
    have hlt := le_of_ble_false hb
    obtain ⟨S, hS⟩ := Nat.le.dest (Nat.le_of_lt hR)
    subst hS
    have hSR : S < R := Nat.lt_of_add_lt_add_left (n := R) (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (Nat.two_mul R)))
    have h2 : 2 * S ≤ R + S := Nat.le_trans (Nat.le_of_eq (Nat.two_mul S)) (Nat.add_le_add_right (Nat.le_of_lt hSR) S)
    cases hU with
    | inl hpos => exact ⟨zofNat (Q + 1), zneg (zofNat S), S, isometric_trans hpos (zofNat_lin' R S Q),
        Or.inr (isometric_refl _), h2⟩
    | inr hneg =>
      exact ⟨zneg (zofNat (Q + 1)), zofNat S, S, isometric_trans hneg (isometric_trans (zneg_congr (zofNat_lin' R S Q))
        (Ring.eqv_of_check zcring (Ring.env zcring [zofNat (Q + 1), zofNat (R + S), zofNat S]) (-(Ring.v 0 * Ring.v 1 + -Ring.v 2)) (-Ring.v 0 * Ring.v 1 + Ring.v 2) rfl)), Or.inl (isometric_refl _), h2⟩

theorem le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | Or.inl hlt => absurd h (Nat.not_le_of_gt (Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_refl c) hc))
  | Or.inr hge => hge

/-- **Euclidean division**, with the remainder of norm at most `N(w)/2`, for `w` not zero. -/
theorem div_half (z w : G) (hw : 0 < nrm w) : ∃ q r : G, Eqv z (add (mul q w) r) ∧ 2 * nrm r ≤ nrm w := by
  obtain ⟨q1, s1, S1, h1, hp1, hs1⟩ := round (mul z (conj w)).1 hw
  obtain ⟨q2, s2, S2, h2, hp2, hs2⟩ := round (mul z (conj w)).2 hw
  refine ⟨(q1, q2), add z (neg (mul (q1, q2) w)), Ring.eqv_of_check gcring (Ring.env gcring [z, (q1, q2), w]) (Ring.v 0) (Ring.v 1 * Ring.v 2 + (Ring.v 0 + -(Ring.v 1 * Ring.v 2))) rfl, ?_⟩
  have hn := nrmZ_eqv w
  have key : Eqv (mul (add z (neg (mul (q1, q2) w))) (conj w)) (s1, s2) := by
    constructor
    · refine isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [z.1, z.2, w.1, w.2, q1, q2]) ((Ring.v 0 + -(Ring.v 4 * Ring.v 2 + -(Ring.v 5 * Ring.v 3))) * Ring.v 2 + -((Ring.v 1 + -(Ring.v 4 * Ring.v 3 + Ring.v 5 * Ring.v 2)) * -Ring.v 3)) ((Ring.v 0 * Ring.v 2 + -(Ring.v 1 * -Ring.v 3)) + -(Ring.v 4 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3))) rfl) ?_
      refine isometric_trans (zadd_congr h1 (zneg_congr (zmul_congr (isometric_refl q1) hn))) ?_
      exact Ring.eqv_of_check zcring (Ring.env zcring [q1, zofNat (nrm w), s1]) ((Ring.v 0 * Ring.v 1 + Ring.v 2) + -(Ring.v 0 * Ring.v 1)) (Ring.v 2) rfl
    · refine isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [z.1, z.2, w.1, w.2, q1, q2]) ((Ring.v 0 + -(Ring.v 4 * Ring.v 2 + -(Ring.v 5 * Ring.v 3))) * -Ring.v 3 + (Ring.v 1 + -(Ring.v 4 * Ring.v 3 + Ring.v 5 * Ring.v 2)) * Ring.v 2) ((Ring.v 0 * -Ring.v 3 + Ring.v 1 * Ring.v 2) + -(Ring.v 5 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3))) rfl) ?_
      refine isometric_trans (zadd_congr h2 (zneg_congr (zmul_congr (isometric_refl q2) hn))) ?_
      exact Ring.eqv_of_check zcring (Ring.env zcring [q2, zofNat (nrm w), s2]) ((Ring.v 0 * Ring.v 1 + Ring.v 2) + -(Ring.v 0 * Ring.v 1)) (Ring.v 2) rfl
  have hnr : nrm (add z (neg (mul (q1, q2) w))) * nrm w = S1 * S1 + S2 * S2 := by
    rw [← nrm_conj w, ← nrm_mul, nrm_congr key]
    exact (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (nrmZ_eqv _))
      (isometric_trans (zadd_congr (zmul_self_of_isPM hp1) (zmul_self_of_isPM hp2)) (zofNat_add _ _)))
  have hsq : (2 * S1) * (2 * S1) + (2 * S2) * (2 * S2) ≤ nrm w * nrm w + nrm w * nrm w :=
    Nat.add_le_add (Nat.mul_le_mul hs1 hs1) (Nat.mul_le_mul hs2 hs2)
  have h4 : (2 * nrm (add z (neg (mul (q1, q2) w)))) * (2 * nrm w) ≤ nrm w * (2 * nrm w) := by
    have e1 : (2 * nrm (add z (neg (mul (q1, q2) w)))) * (2 * nrm w)
        = (2 * S1) * (2 * S1) + (2 * S2) * (2 * S2) := by
      have e4 : 2 * nrm (add z (neg (mul (q1, q2) w))) * (2 * nrm w) = 4 * (nrm (add z (neg (mul (q1, q2) w))) * nrm w) := nat_eq_of_check (nenv [nrm (add z (neg (mul (q1, q2) w))), nrm w]) ((2 * Ring.v 0) * (2 * Ring.v 1)) (4 * (Ring.v 0 * Ring.v 1)) rfl rfl rfl
      rw [e4, hnr]
      exact nat_eq_of_check (nenv [S1, S2]) (4 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1)) rfl rfl rfl
    rw [e1]
    exact Nat.le_trans hsq (Nat.le_of_eq (nat_eq_of_check (nenv [nrm w]) (Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0) (Ring.v 0 * (2 * Ring.v 0)) rfl rfl rfl))
  have h2r := le_of_mul_le_mul_right' h4 (Nat.mul_pos (Nat.zero_lt_succ 1) hw)
  exact h2r

/-- In particular the remainder has smaller norm. -/
theorem div_exists (z w : G) (hw : 0 < nrm w) : ∃ q r : G, Eqv z (add (mul q w) r) ∧ nrm r < nrm w :=
  let ⟨q, r, h, hr⟩ := div_half z w hw
  ⟨q, r, h, match Nat.lt_or_ge (nrm r) (nrm w) with
    | Or.inl hlt => hlt
    | Or.inr hge => absurd (Nat.le_trans (Nat.le_of_eq (Nat.two_mul (nrm w)).symm) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hge) hr))
        (Nat.not_le_of_gt (Nat.lt_add_of_pos_right hw))⟩

/-! ## A greatest common divisor, with Bézout's coefficients -/

theorem gcd_base {z w : G} (h0 : nrm w = 0) :
    ∃ g l m : G, Eqv g (add (mul l z) (mul m w)) ∧ Dvd g z ∧ Dvd g w :=
  ⟨z, one, zero, Ring.eqv_of_check gcring (Ring.env gcring [z, w]) (Ring.v 0) (1 * Ring.v 0 + 0 * Ring.v 1) rfl, ⟨one, Ring.eqv_of_check gcring (Ring.env gcring [z]) (Ring.v 0) (Ring.v 0 * 1) rfl⟩, ⟨zero, eqv_trans (eqv_zero_of_nrm h0) (Ring.eqv_of_check gcring (Ring.env gcring [z]) (0) (Ring.v 0 * 0) rfl)⟩⟩

/-- **Every two Gaussian integers have a common divisor that is a combination of them**, by the
Euclidean algorithm. -/
theorem gcd_exists : ∀ (n : Nat) (z w : G), nrm w ≤ n →
    ∃ g l m : G, Eqv g (add (mul l z) (mul m w)) ∧ Dvd g z ∧ Dvd g w := by
  intro n
  induction n with
  | zero => intro z w hn; exact gcd_base (Nat.eq_zero_of_le_zero hn)
  | succ n ih =>
    intro z w hn
    cases Nat.decEq (nrm w) 0 with
    | isTrue h0 => exact gcd_base h0
    | isFalse hne =>
      obtain ⟨q, r, hz, hr⟩ := div_exists z w (Nat.pos_of_ne_zero hne)
      obtain ⟨g, l, m, hg, ⟨h1, hw1⟩, ⟨h2, hr2⟩⟩ := ih w r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr hn))
      have hrz : Eqv r (add z (neg (mul q w))) :=
        eqv_trans (Ring.eqv_of_check gcring (Ring.env gcring [r, q, w]) (Ring.v 0) ((Ring.v 1 * Ring.v 2 + Ring.v 0) + -(Ring.v 1 * Ring.v 2)) rfl) (add_congr (eqv_symm hz) (eqv_refl _))
      refine ⟨g, m, add l (neg (mul m q)), ?_, ⟨add (mul q h1) h2, ?_⟩, ⟨h1, hw1⟩⟩
      · exact eqv_trans hg (eqv_trans (add_congr (eqv_refl _) (mul_congr (eqv_refl m) hrz)) (Ring.eqv_of_check gcring (Ring.env gcring [l, w, m, z, q]) (Ring.v 0 * Ring.v 1 + Ring.v 2 * (Ring.v 3 + -(Ring.v 4 * Ring.v 1))) (Ring.v 2 * Ring.v 3 + (Ring.v 0 + -(Ring.v 2 * Ring.v 4)) * Ring.v 1) rfl))
      · exact eqv_trans hz (eqv_trans (add_congr (mul_congr (eqv_refl q) hw1) hr2) (Ring.eqv_of_check gcring (Ring.env gcring [q, g, h1, h2]) (Ring.v 0 * (Ring.v 1 * Ring.v 2) + Ring.v 1 * Ring.v 3) (Ring.v 1 * (Ring.v 0 * Ring.v 2 + Ring.v 3)) rfl))

/-! ## Primes `4k + 1` through the Gaussian integers -/

theorem divisors_sq {p d e : Nat} (hp : IsPrime p) (h : d * e = p * p) : d = 1 ∨ d = p ∨ d = p * p := by
  have hp0 := prime_pos hp
  cases prime_dvd_mul hp ⟨p, h⟩ with
  | inl hd =>
    obtain ⟨d', hd'⟩ := hd
    subst hd'
    have h' : d' * e = p := Nat.eq_of_mul_eq_mul_left hp0 ((Distinction.mul_assoc' p d' e).symm.trans h)
    cases hp.2 d' e h' with
    | inl e1 => exact Or.inr (Or.inl (by rw [e1, Nat.mul_one]))
    | inr e1 => exact Or.inr (Or.inr (by rw [← h', e1, Nat.mul_one]))
  | inr he =>
    obtain ⟨e', he'⟩ := he
    subst he'
    have h' : d * e' = p := Nat.eq_of_mul_eq_mul_left hp0 ((Distinction.mul_left_comm' p d e').trans h)
    cases hp.2 d e' h' with
    | inl e1 => exact Or.inl e1
    | inr e1 => exact Or.inr (Or.inl (by rw [← h', e1, Nat.mul_one]))

/-- A multiple of a prime is never `±1`. -/
theorem not_pm_one {p : Nat} (hp : IsPrime p) (t : Weight)
    (h : Isometric (zofNat 1) (zmul (zofNat p) t) ∨ Isometric (zneg (zofNat 1)) (zmul (zofNat p) t)) : False := by
  have hpm : IsPM (zmul (zofNat p) t) (p * mag t) := isPM_zmul (Or.inl (isometric_refl _)) (isPM_mag t)
  have one_dvd : 1 = p * mag t → False := fun e => not_prime_dvd_one hp ⟨mag t, e⟩
  cases h with
  | inl h1 =>
    cases hpm with
    | inl hq => exact one_dvd ((zofNat_iso_iff _ _).1 (isometric_trans h1 hq))
    | inr hq =>
      have e : 1 + p * mag t = 0 + 0 := isometric_trans h1 hq
      exact Nat.noConfusion ((Nat.add_comm _ _).symm.trans e)
  | inr h1 =>
    cases hpm with
    | inl hq =>
      have e : 0 + 0 = 1 + p * mag t := isometric_trans h1 hq
      exact Nat.noConfusion (e.trans (Nat.add_comm _ _))
    | inr hq =>
      have e : 0 + p * mag t = 1 + 0 := isometric_trans h1 hq
      exact one_dvd ((Nat.add_zero 1).symm.trans (e.symm.trans (Nat.zero_add _)))

/-- **A prime dividing some `x² + 1` is a sum of two squares**: a common divisor `g` of `p` and `x + i`
that is a combination of them has norm `p`. -/
theorem two_squares_of_dvd {p x : Nat} (hp : IsPrime p) (hd : Divides p (x * x + 1)) :
    ∃ a b, a * a + b * b = p := by
  obtain ⟨c, hc⟩ := hd
  let P : G := ofZ (zofNat p)
  let W : G := (zofNat x, zofNat 1)
  let C : G := ofZ (zofNat c)
  have hWW : Eqv (mul (conj W) W) (mul P C) :=
    ⟨isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat x]) (Ring.v 0 * Ring.v 0 + -(-1 * 1)) (Ring.v 0 * Ring.v 0 + 1) rfl)
      (isometric_trans (zadd_congr (zofNat_mul x x) (isometric_refl _)) (isometric_trans (zofNat_add _ _)
        (isometric_trans (isometric_of_eq (congrArg (fun n => zofNat n false) hc) (congrArg (fun n => zofNat n true) hc))
          (isometric_trans (isometric_symm (zofNat_mul p c)) (Ring.eqv_of_check zcring (Ring.env zcring [zofNat p, zofNat c]) (Ring.v 0 * Ring.v 1) (Ring.v 0 * Ring.v 1 + -(0 * 0)) rfl))))),
     isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat x]) (Ring.v 0 * 1 + -1 * Ring.v 0) (0) rfl) (Ring.eqv_of_check zcring (Ring.env zcring [zofNat p, zofNat c]) (0) (Ring.v 0 * 0 + 0 * Ring.v 1) rfl)⟩
  obtain ⟨g, l, m, hg, ⟨h, hPh⟩, ⟨h', hWh⟩⟩ := gcd_exists (nrm W) P W (Nat.le_refl _)
  have hnorm : nrm g * nrm h = p * p := (nrm_mul g h).symm.trans (nrm_congr hPh).symm
  rcases divisors_sq hp hnorm with h1 | hpg | hpp
  · have hu : Eqv (mul (conj g) g) one := eqv_trans (eqv_trans (Ring.eqv_of_check gcring (Ring.env gcring [conj g, g]) (Ring.v 0 * Ring.v 1) (Ring.v 1 * Ring.v 0) rfl) (mul_conj g)) (by rw [h1]; exact eqv_refl _)
    have chain : Eqv (conj W) (mul P (add (mul (mul (conj W) (conj g)) l) (mul (mul (conj g) m) C))) :=
      eqv_trans (Ring.eqv_of_check gcring (Ring.env gcring [conj W]) (Ring.v 0) (Ring.v 0 * 1) rfl)
        (eqv_trans (mul_congr (eqv_refl _) (eqv_trans (eqv_symm hu) (mul_congr (eqv_refl _) hg)))
          (eqv_trans (Ring.eqv_of_check gcring (Ring.env gcring [conj W, conj g, l, P, m, W]) (Ring.v 0 * (Ring.v 1 * (Ring.v 2 * Ring.v 3 + Ring.v 4 * Ring.v 5))) (Ring.v 3 * (Ring.v 0 * Ring.v 1 * Ring.v 2) + Ring.v 1 * Ring.v 4 * (Ring.v 0 * Ring.v 5)) rfl) (eqv_trans (add_congr (eqv_refl _) (mul_congr (eqv_refl _) hWW)) (Ring.eqv_of_check gcring (Ring.env gcring [conj W, conj g, l, P, m, C]) (Ring.v 3 * (Ring.v 0 * Ring.v 1 * Ring.v 2) + Ring.v 1 * Ring.v 4 * (Ring.v 3 * Ring.v 5)) (Ring.v 3 * (Ring.v 0 * Ring.v 1 * Ring.v 2 + Ring.v 1 * Ring.v 4 * Ring.v 5)) rfl))))
    exact (not_pm_one hp _ (Or.inr (isometric_trans chain.2 (Ring.eqv_of_check zcring (Ring.env zcring [zofNat p, (add (mul (mul (conj W) (conj g)) l) (mul (mul (conj g) m) C)).1, (add (mul (mul (conj W) (conj g)) l) (mul (mul (conj g) m) C)).2]) (Ring.v 0 * Ring.v 2 + 0 * Ring.v 1) (Ring.v 0 * Ring.v 2) rfl)))).elim
  · exact ⟨mag g.1, mag g.2, hpg⟩
  · have hp0 := prime_pos hp
    have hh1 : nrm h = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp0 hp0)
      ((congrArg (· * nrm h) hpp).symm.trans (hnorm.trans (Nat.mul_one _).symm))
    have hu : Eqv (mul h (conj h)) one := eqv_trans (mul_conj h) (by rw [hh1]; exact eqv_refl _)
    have chain : Eqv W (mul P (mul (conj h) h')) :=
      eqv_trans hWh (eqv_trans (mul_congr (eqv_trans (Ring.eqv_of_check gcring (Ring.env gcring [g]) (Ring.v 0) (Ring.v 0 * 1) rfl) (mul_congr (eqv_refl g) (eqv_symm hu))) (eqv_refl h'))
        (eqv_trans (Ring.eqv_of_check gcring (Ring.env gcring [g, h, conj h, h']) (Ring.v 0 * (Ring.v 1 * Ring.v 2) * Ring.v 3) ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3)) rfl) (mul_congr (eqv_symm hPh) (eqv_refl _))))
    exact (not_pm_one hp _ (Or.inl (isometric_trans chain.2 (Ring.eqv_of_check zcring (Ring.env zcring [zofNat p, (mul (conj h) h').1, (mul (conj h) h').2]) (Ring.v 0 * Ring.v 2 + 0 * Ring.v 1) (Ring.v 0 * Ring.v 2) rfl)))).elim

/-- **Every prime `p = 4k + 1` is a sum of two squares, through the Gaussian integers**: such a `p`
divides `x² + 1` for `x = (2k)!` (module 62). -/
theorem two_squares_gauss {p k : Nat} (hp : IsPrime p) (hk : p = 4 * k + 1) : ∃ a b, a * a + b * b = p := by
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => rw [hk] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
    | succ k' => exact Nat.le_add_left 1 k'
  exact two_squares_of_dvd hp (minus_one_square hp hk hk1)

end Gauss

end Geometry

