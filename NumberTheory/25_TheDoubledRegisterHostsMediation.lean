import NumberTheory.«24_TheReadingsOfSelfRelationAreTheFactorials»

/-!
# 25 — The doubled register hosts mediation

The exchange on the rationals is negation (21). A **mediation** is a square root of it: an
operation that, applied twice, is the exchange.

* **No mediation among the rationals.** Every square is nonnegative (`zle_zero_zmul_self`,
  `SFrac.sq_nonneg`) and `−1` is negative (`SFrac.neg_one_not_nonneg`), so no rational squares to
  `−1` (`SFrac.no_sqrt_neg_one`), and no rational `r` has `r · (r · p) = −p` for every `p`
  (`SFrac.no_mediation`).
* **The doubled register.** A Gaussian rational is a pair of rationals, compared componentwise
  (`GQ`, `GQ.Eqv`). The quarter turn `rotate (a, b) := (−b, a)` applied twice *is* negation
  (`GQ.rotate_rotate`, by definition), so the doubled register hosts a mediation.
* **`i`.** With `i := (0, 1)` and the product of pairs, multiplying by `i` is the quarter turn
  (`GQ.mul_i_eqv_rotate`), `i · i = −1` (`GQ.i_mul_i`), and multiplying by `i` twice is negation
  (`GQ.mul_i_mul_i`). The rationals embed faithfully (`GQ.ofRat_eqv_iff`), `i` is not one of
  them (`GQ.i_not_rat`), and the embedded rationals still have no mediation
  (`GQ.no_rat_sqrt_neg_one`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Squares are nonnegative; there is no mediation among the rationals -/

/-- Every integer square is nonnegative. -/
theorem zle_zero_zmul_self (w : Weight) : zle zeroW (zmul w w) := by
  show 0 + (w false * w true + w true * w false) ≤ w false * w false + w true * w true + 0
  refine Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ?_
  cases Nat.le_total (w true) (w false) with
  | inl h => exact nonneg_mul_key _ _ _ _ h h
  | inr h =>
    have k := nonneg_mul_key (w true) (w false) (w true) (w false) h h
    rw [Nat.add_comm (w true * w false), Nat.add_comm (w true * w true)] at k
    exact k

namespace SFrac

/-- Every rational square is nonnegative. -/
theorem sq_nonneg (x : SFrac) : le zero (mul x x) :=
  (le_zero_iff (mul x x)).2 (zle_zero_zmul_self x.num)

/-- `−1` is negative. -/
theorem neg_one_not_nonneg : ¬ le zero (neg one) :=
  fun h => Nat.not_succ_le_zero 0 h

/-- No rational squares to `−1`. -/
theorem no_sqrt_neg_one (x : SFrac) : ¬ Eqv (mul x x) (neg one) :=
  fun h => neg_one_not_nonneg (le_congr (eqv_refl zero) h (sq_nonneg x))

/-- No rational is a mediation: multiplying by it twice is never negation. -/
theorem no_mediation : ¬ ∃ r : SFrac, ∀ p, Eqv (mul r (mul r p)) (neg p) :=
  fun ⟨r, h⟩ => no_sqrt_neg_one r
    (eqv_trans (mul_congr (eqv_refl r) (eqv_symm (mul_one r))) (h one))

/-! ### A few identities used below -/

theorem zero_mul (p : SFrac) : Eqv (mul zero p) zero :=
  (eqv_zero_iff _).2 (congrArg (· + 0) (Nat.add_comm _ _))

theorem one_mul (p : SFrac) : Eqv (mul one p) p := eqv_trans (mul_comm one p) (mul_one p)

theorem zero_add (p : SFrac) : Eqv (add zero p) p := eqv_trans (add_comm zero p) (add_zero p)

theorem neg_zero : Eqv (neg zero) zero := (eqv_zero_iff _).2 rfl

end SFrac

/-! ## The doubled register -/

/-- A Gaussian rational: a pair of rationals. -/
structure GQ where
  re : SFrac
  im : SFrac

namespace GQ

/-- Componentwise equality. -/
def Eqv (z w : GQ) : Prop := SFrac.Eqv z.re w.re ∧ SFrac.Eqv z.im w.im

theorem eqv_def (z w : GQ) : Eqv z w = (SFrac.Eqv z.re w.re ∧ SFrac.Eqv z.im w.im) := rfl

theorem eqv_refl (z : GQ) : Eqv z z := ⟨SFrac.eqv_refl _, SFrac.eqv_refl _⟩
theorem eqv_symm {z w : GQ} (h : Eqv z w) : Eqv w z := ⟨SFrac.eqv_symm h.1, SFrac.eqv_symm h.2⟩
theorem eqv_trans {z w v : GQ} (h₁ : Eqv z w) (h₂ : Eqv w v) : Eqv z v :=
  ⟨SFrac.eqv_trans h₁.1 h₂.1, SFrac.eqv_trans h₁.2 h₂.2⟩

/-- A rational, on the real axis. -/
def ofRat (r : SFrac) : GQ := ⟨r, SFrac.zero⟩

/-- The rationals embed faithfully. -/
theorem ofRat_eqv_iff (r s : SFrac) : Eqv (ofRat r) (ofRat s) ↔ SFrac.Eqv r s :=
  ⟨fun h => h.1, fun h => ⟨h, SFrac.eqv_refl _⟩⟩

/-- Negation: the exchange, componentwise. -/
def neg (z : GQ) : GQ := ⟨SFrac.neg z.re, SFrac.neg z.im⟩

/-- The quarter turn. -/
def rotate (z : GQ) : GQ := ⟨SFrac.neg z.im, z.re⟩

/-- The quarter turn applied twice is negation: a mediation, by definition. -/
theorem rotate_rotate (z : GQ) : rotate (rotate z) = neg z := rfl

/-- The quarter turn respects equality. -/
theorem rotate_congr {z w : GQ} (h : Eqv z w) : Eqv (rotate z) (rotate w) :=
  ⟨SFrac.neg_congr h.2, h.1⟩

/-- Sum. -/
def add (z w : GQ) : GQ := ⟨SFrac.add z.re w.re, SFrac.add z.im w.im⟩

/-- Product: `(a, b) · (c, d) = (a c − b d, a d + b c)`. -/
def mul (z w : GQ) : GQ :=
  ⟨SFrac.add (SFrac.mul z.re w.re) (SFrac.neg (SFrac.mul z.im w.im)),
   SFrac.add (SFrac.mul z.re w.im) (SFrac.mul z.im w.re)⟩

/-- The imaginary unit. -/
def i : GQ := ⟨SFrac.zero, SFrac.one⟩

/-- `i` is not a rational. -/
theorem i_not_rat (r : SFrac) : ¬ Eqv i (ofRat r) :=
  fun h => SFrac.zero_ne_one (SFrac.eqv_symm h.2)

/-- Multiplying by `i` is the quarter turn. -/
theorem mul_i_eqv_rotate (z : GQ) : Eqv (mul i z) (rotate z) :=
  ⟨SFrac.eqv_trans
      (SFrac.add_congr (SFrac.zero_mul z.re) (SFrac.neg_congr (SFrac.one_mul z.im)))
      (SFrac.zero_add _),
   SFrac.eqv_trans (SFrac.add_congr (SFrac.zero_mul z.im) (SFrac.one_mul z.re))
      (SFrac.zero_add _)⟩

/-- Multiplication respects equality in its second argument. -/
theorem mul_congr_right (z : GQ) {w w' : GQ} (h : Eqv w w') : Eqv (mul z w) (mul z w') :=
  ⟨SFrac.add_congr (SFrac.mul_congr (SFrac.eqv_refl _) h.1)
      (SFrac.neg_congr (SFrac.mul_congr (SFrac.eqv_refl _) h.2)),
   SFrac.add_congr (SFrac.mul_congr (SFrac.eqv_refl _) h.2)
      (SFrac.mul_congr (SFrac.eqv_refl _) h.1)⟩

/-- Multiplying by `i` twice is negation. -/
theorem mul_i_mul_i (z : GQ) : Eqv (mul i (mul i z)) (neg z) :=
  eqv_trans (mul_congr_right i (mul_i_eqv_rotate z))
    (eqv_trans (mul_i_eqv_rotate (rotate z)) (eqv_of_eq (rotate_rotate z)))
where
  eqv_of_eq {z w : GQ} (h : z = w) : Eqv z w := h ▸ eqv_refl z

/-- `i · i = −1`. -/
theorem i_mul_i : Eqv (mul i i) (ofRat (SFrac.neg SFrac.one)) :=
  eqv_trans (mul_i_eqv_rotate i) ⟨SFrac.eqv_refl _, SFrac.eqv_refl _⟩

/-- Among the embedded rationals there is still no square root of `−1`. -/
theorem no_rat_sqrt_neg_one (r : SFrac) :
    ¬ Eqv (mul (ofRat r) (ofRat r)) (ofRat (SFrac.neg SFrac.one)) :=
  fun h => SFrac.no_sqrt_neg_one r (SFrac.eqv_trans
    (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _)
      (SFrac.neg_congr (SFrac.zero_mul SFrac.zero))) (SFrac.eqv_trans
        (SFrac.add_congr (SFrac.eqv_refl _) SFrac.neg_zero) (SFrac.add_zero _)))) h.1)

end GQ

end NumberTheory
