import NumberTheory.«36_RadialHalvingIsTakingSquareRoots»

/-!
# 37 — Scale addressing carries the isometric mediator to the radial

`scaleAddress(s) = φ^{2s}` on the halving tower. A point of the isometric tower is `k / 2ⁿ`
(32); its scale address is `(radial n)ᵏ` (`Real.scaleDyad`), the `k`-th power of the `n`-th level
of the radial tower (36).

* **Well defined on the tower:** `2k / 2ⁿ⁺¹` and `k / 2ⁿ` have the same address
  (`Real.scaleDyad_double`).
* **One tower, two presentations:** the isometric level `1/2ⁿ` is carried to the radial level `n`
  (`Real.scaleDyad_one`), and `1` to `φ²` (`Real.scaleDyad_one_zero`).
* **Sums to products:** `scaleAddress(k/2ⁿ + l/2ⁿ) = scaleAddress(k/2ⁿ) · scaleAddress(l/2ⁿ)`
  (`Real.scaleDyad_add`).
* **The bridge between the mediators:** whenever `m` is the arithmetic mean of `k` and `l`, the
  address of `m/2ⁿ` is the geometric mean of the addresses of `k/2ⁿ` and `l/2ⁿ`
  (`Real.mid_scaleDyad`); in particular the isometric mediator `(2k+1)/2ⁿ⁺¹` of two consecutive
  points goes to the radial mediator of their addresses (`Real.mid_scaleDyad_consecutive`).

The extension of `scaleAddress` to all reals, and its being an isomorphism onto the positive
reals, are not proved here.

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

namespace Real

open SFrac

/-- Natural powers of a real. -/
def pow (x : Real) : Nat → Real
  | 0 => one
  | k + 1 => mul (pow x k) x

theorem pow_zero (x : Real) : pow x 0 = one := rfl

theorem pow_succ (x : Real) (k : Nat) : pow x (k + 1) = mul (pow x k) x := rfl

theorem pow_one (x : Real) : Eqv (pow x 1) x := Ring.CRing.one_mul cring x

theorem pow_congr {x y : Real} (h : Eqv x y) : ∀ k, Eqv (pow x k) (pow y k)
  | 0 => eqv_refl _
  | k + 1 => mul_congr (pow_congr h k) h

/-- `x^{k+l} = x^k · x^l`. -/
theorem pow_add (x : Real) (k : Nat) : ∀ l, Eqv (pow x (k + l)) (mul (pow x k) (pow x l))
  | 0 => eqv_symm (mul_one _)
  | l + 1 => eqv_trans (mul_congr (pow_add x k l) (eqv_refl x))
      (Ring.eqv_of_check cring (Ring.env cring [pow x k, pow x l, x])
        ((Ring.v 0 * Ring.v 1) * Ring.v 2) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) rfl)

/-- `x^{k+k} = (x · x)^k`. -/
theorem pow_add_self (x : Real) : ∀ k, Eqv (pow x (k + k)) (pow (mul x x) k)
  | 0 => eqv_refl _
  | k + 1 => by
    have e : k + 1 + (k + 1) = (k + k) + 2 := by
      rw [Nat.add_succ, Nat.succ_add]
    show Eqv (pow x (k + 1 + (k + 1))) (mul (pow (mul x x) k) (mul x x))
    rw [e]
    exact eqv_trans (mul_congr (mul_congr (pow_add_self x k) (eqv_refl x)) (eqv_refl x))
      (Ring.eqv_of_check cring (Ring.env cring [pow (mul x x) k, x])
        ((Ring.v 0 * Ring.v 1) * Ring.v 1) (Ring.v 0 * (Ring.v 1 * Ring.v 1)) rfl)

/-! ## Scale addresses on the tower -/

/-- The scale address of the point `k / 2ⁿ` of the isometric tower: `(radial n)ᵏ = φ^{2k/2ⁿ}`. -/
def scaleDyad (k n : Nat) : Real := pow (radial n) k

theorem scaleDyad_def (k n : Nat) : scaleDyad k n = pow (radial n) k := rfl

/-- The address is well defined on the tower: `2k / 2ⁿ⁺¹` and `k / 2ⁿ` have the same address. -/
theorem scaleDyad_double (k n : Nat) : Eqv (scaleDyad (k + k) (n + 1)) (scaleDyad k n) :=
  eqv_trans (pow_add_self _ k) (pow_congr (radial_succ_mul_self n) k)

/-- Every representation `(k · 2ᵐ) / 2ⁿ⁺ᵐ` of the same point has the same address. -/
theorem scaleDyad_shift (k n : Nat) : ∀ m, Eqv (scaleDyad (k * 2 ^ m) (n + m)) (scaleDyad k n)
  | 0 => by
    show Eqv (scaleDyad (k * 1) n) (scaleDyad k n)
    rw [Nat.mul_one]
    exact eqv_refl _
  | m + 1 => by
    have e : k * 2 ^ (m + 1) = k * 2 ^ m + k * 2 ^ m := by
      show k * (2 ^ m * 2) = k * 2 ^ m + k * 2 ^ m
      rw [Nat.mul_two, Nat.left_distrib]
    show Eqv (scaleDyad (k * 2 ^ (m + 1)) (n + m + 1)) (scaleDyad k n)
    rw [e]
    exact eqv_trans (scaleDyad_double _ _) (scaleDyad_shift k n m)

/-- One tower, two presentations: the isometric level `1/2ⁿ` is carried to the radial level
`n`. -/
theorem scaleDyad_one (n : Nat) : Eqv (scaleDyad 1 n) (radial n) := pow_one _

/-- The unit `1` is carried to `φ²`. -/
theorem scaleDyad_one_zero : Eqv (scaleDyad 1 0) (mul phi phi) := scaleDyad_one 0

/-- Sums to products: the address of `k/2ⁿ + l/2ⁿ` is the product of the addresses. -/
theorem scaleDyad_add (k l n : Nat) :
    Eqv (scaleDyad (k + l) n) (mul (scaleDyad k n) (scaleDyad l n)) :=
  pow_add _ k l

/-- The address of `0` is `1`. -/
theorem scaleDyad_zero (n : Nat) : scaleDyad 0 n = one := rfl

/-! ## The bridge between the mediators -/

/-- If `m` is the arithmetic mean of `k` and `l`, the address of `m/2ⁿ` is the geometric mean of
the addresses of `k/2ⁿ` and `l/2ⁿ`. -/
theorem mid_scaleDyad {k l m : Nat} (h : m + m = k + l) (n : Nat) :
    Mid Eqv mul (scaleDyad k n) (scaleDyad l n) (scaleDyad m n) :=
  eqv_trans (eqv_symm (scaleDyad_add m m n))
    (eqv_trans (by rw [h]; exact eqv_refl _) (scaleDyad_add k l n))

/-- The isometric mediator `(2k + 1)/2ⁿ⁺¹` of the consecutive points `k/2ⁿ` and `(k + 1)/2ⁿ` is
carried to the radial mediator (the geometric mean) of their addresses. -/
theorem mid_scaleDyad_consecutive (k n : Nat) :
    Mid Eqv mul (scaleDyad k n) (scaleDyad (k + 1) n) (scaleDyad (k + k + 1) (n + 1)) := by
  have hk : Eqv (scaleDyad k n) (scaleDyad (k + k) (n + 1)) := eqv_symm (scaleDyad_double k n)
  have hk1 : Eqv (scaleDyad (k + 1) n) (scaleDyad (k + 1 + (k + 1)) (n + 1)) :=
    eqv_symm (scaleDyad_double (k + 1) n)
  -- 1 + (2k + 1) = (k + 1) + (k + 1)
  have e1 : 1 + (k + k + 1) = k + 1 + (k + 1) :=
    ((Nat.add_assoc 1 (k + k) 1).symm.trans (congrArg (· + 1)
      ((Nat.add_assoc 1 k k).symm.trans (congrArg (· + k) (Nat.add_comm 1 k))))).trans
      (Nat.add_assoc (k + 1) k 1)
  have hm : (k + k + 1) + (k + k + 1) = (k + k) + (k + 1 + (k + 1)) :=
    (Nat.add_assoc (k + k) 1 (k + k + 1)).trans (congrArg ((k + k) + ·) e1)
  exact eqv_trans (mid_scaleDyad (n := n + 1) hm) (mul_congr (eqv_symm hk) (eqv_symm hk1))

end Real

end NumberTheory
