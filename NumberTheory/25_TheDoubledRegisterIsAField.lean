import NumberTheory.«24_TheDoubledRegisterHostsMediation»

/-!
# 25 — The doubled register is a field

Up to componentwise equality, the Gaussian rationals `GQ` (24) satisfy every field axiom:
`+` and `·` are associative and commutative (`GQ.add_assoc`, `GQ.add_comm`, `GQ.mul_assoc`,
`GQ.mul_comm`), `·` distributes over `+` (`GQ.mul_add`), `0` and `1` are identities and differ
(`GQ.add_zero`, `GQ.mul_one`, `GQ.zero_ne_one`), every element has a negative (`GQ.add_neg`),
the operations respect equality (`GQ.add_congr`, `GQ.mul_congr`, `GQ.neg_congr`), and every
nonzero element has an inverse (`GQ.exists_mul_inv`).

The inverse is the conjugate over the norm: for `z = (a, b)` with norm `N = a² + b²`, which is
nonzero when `z` is (`GQ.norm_eqv_zero`), the inverse is `(a, −b) · N⁻¹`.

The rational identities this needs (negation over sums and products, right distributivity,
regrouping four terms, squares and sums of squares vanishing only at zero) are proved first.
No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Rational identities -/

namespace SFrac

instance : Trans Eqv Eqv Eqv := ⟨eqv_trans⟩

local infix:50 " ≈q " => Eqv

theorem neg_add (p q : SFrac) : neg (add p q) ≈q add (neg p) (neg q) :=
  eqv_of_eq (fun | false => rfl | true => rfl) rfl

theorem neg_mul_left (p q : SFrac) : mul (neg p) q ≈q neg (mul p q) :=
  eqv_of_eq (fun | false => Nat.add_comm _ _ | true => Nat.add_comm _ _) rfl

theorem neg_neg (p : SFrac) : neg (neg p) ≈q p :=
  eqv_of_eq (fun | false => rfl | true => rfl) rfl

theorem neg_mul_right (p q : SFrac) : mul p (neg q) ≈q neg (mul p q) :=
  calc mul p (neg q) ≈q mul (neg q) p := mul_comm _ _
    _ ≈q neg (mul q p) := neg_mul_left _ _
    _ ≈q neg (mul p q) := neg_congr (mul_comm _ _)

theorem add_mul (p q r : SFrac) : mul (add p q) r ≈q add (mul p r) (mul q r) :=
  calc mul (add p q) r ≈q mul r (add p q) := mul_comm _ _
    _ ≈q add (mul r p) (mul r q) := mul_add r p q
    _ ≈q add (mul p r) (mul q r) := add_congr (mul_comm _ _) (mul_comm _ _)

theorem add_add_add_comm (p q r s : SFrac) :
    add (add p q) (add r s) ≈q add (add p r) (add q s) :=
  calc add (add p q) (add r s) ≈q add p (add q (add r s)) := add_assoc _ _ _
    _ ≈q add p (add (add q r) s) := add_congr (eqv_refl _) (eqv_symm (add_assoc _ _ _))
    _ ≈q add p (add (add r q) s) := add_congr (eqv_refl _) (add_congr (add_comm _ _) (eqv_refl _))
    _ ≈q add p (add r (add q s)) := add_congr (eqv_refl _) (add_assoc _ _ _)
    _ ≈q add (add p r) (add q s) := eqv_symm (add_assoc _ _ _)

theorem mul_zero (p : SFrac) : mul p zero ≈q zero := eqv_trans (mul_comm _ _) (zero_mul _)

theorem mul_left_comm (p q r : SFrac) : mul p (mul q r) ≈q mul q (mul p r) :=
  calc mul p (mul q r) ≈q mul (mul p q) r := eqv_symm (mul_assoc _ _ _)
    _ ≈q mul (mul q p) r := mul_congr (mul_comm _ _) (eqv_refl _)
    _ ≈q mul q (mul p r) := mul_assoc _ _ _

/-! ### Squares vanish only at zero -/

theorem mul_key (b k d m : Nat) :
    (b + k) * d + b * (d + m) + k * m = (b + k) * (d + m) + b * d := by
  have eL : (b + k) * d + b * (d + m) + k * m = b * d + k * d + (b * d + b * m) + k * m := by
    rw [add_mul' b k d, Nat.mul_add b d m]
  have eR : (b + k) * (d + m) + b * d = b * d + k * d + (b * m + k * m) + b * d := by
    rw [Nat.mul_add (b + k) d m, add_mul' b k d, add_mul' b k m]
  rw [eL, eR, Nat.add_assoc (b * d + k * d), Nat.add_assoc (b * d) (b * m),
    Nat.add_comm (b * d) (b * m + k * m), ← Nat.add_assoc (b * d + k * d)]

theorem eq_of_sq_sum_le {a b : Nat} (hba : b ≤ a) (h : a * a + b * b = a * b + b * a) : a = b := by
  obtain ⟨k, hk⟩ := Nat.le.dest hba
  subst hk
  have key := mul_key b k b k
  rw [h] at key
  have hk0 : k * k = 0 := add_left_cancel' _ _ _ (key.trans (Nat.add_zero _).symm)
  cases k with
  | zero => rfl
  | succ k => exact absurd hk0 (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ k)))

/-- `a² + b² = 2ab` forces `a = b`. -/
theorem eq_of_sq_sum {a b : Nat} (h : a * a + b * b = a * b + b * a) : a = b :=
  (Nat.le_total b a).elim (fun hba => eq_of_sq_sum_le hba h)
    (fun hab => (eq_of_sq_sum_le hab ((Nat.add_comm _ _).trans (h.trans (Nat.add_comm _ _)))).symm)

/-- An integer whose square is zero is zero. -/
theorem zmul_self_zero {w : Weight} (h : Isometric (zmul w w) zeroW) : Isometric w zeroW :=
  congrArg (· + 0) (eq_of_sq_sum (h : w false * w false + w true * w true + 0 =
    w false * w true + w true * w false + 0))

/-- A rational whose square is zero is zero. -/
theorem sq_eqv_zero {x : SFrac} (h : mul x x ≈q zero) : x ≈q zero :=
  (eqv_zero_iff x).2 (zmul_self_zero ((eqv_zero_iff (mul x x)).1 h))

theorem le_add_of_nonneg (x : SFrac) {y : SFrac} (hy : le zero y) : le x (add x y) :=
  le_congr (zero_add x) (add_comm y x) (add_le_add_right x hy)

/-- If a sum of nonnegatives is zero, its first term is zero. -/
theorem eqv_zero_of_add_left {x y : SFrac} (hx : le zero x) (hy : le zero y)
    (h : add x y ≈q zero) : x ≈q zero :=
  le_antisymm (le_congr (eqv_refl x) h (le_add_of_nonneg x hy)) hx

/-- If a sum of nonnegatives is zero, its second term is zero. -/
theorem eqv_zero_of_add_right {x y : SFrac} (hx : le zero x) (hy : le zero y)
    (h : add x y ≈q zero) : y ≈q zero :=
  eqv_zero_of_add_left hy hx (eqv_trans (add_comm y x) h)

/-- Four signed triple products, regrouped. -/
theorem regroup (A B C D : SFrac) :
    SFrac.add (SFrac.add A B) (SFrac.add C D) ≈q SFrac.add (SFrac.add A C) (SFrac.add D B) :=
  SFrac.eqv_trans (SFrac.add_add_add_comm A B C D)
    (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.add_comm _ _))

theorem re_assoc (a b c d e f : SFrac) :
    add (mul (add (mul a c) (neg (mul b d))) e) (neg (mul (add (mul a d) (mul b c)) f)) ≈q
      add (mul a (add (mul c e) (neg (mul d f)))) (neg (mul b (add (mul c f) (mul d e)))) := by
  have L1 : mul (add (mul a c) (neg (mul b d))) e ≈q add (mul a (mul c e)) (neg (mul b (mul d e))) :=
    calc mul (add (mul a c) (neg (mul b d))) e ≈q add (mul (mul a c) e) (mul (neg (mul b d)) e) :=
          SFrac.add_mul _ _ _
      _ ≈q add (mul a (mul c e)) (neg (mul (mul b d) e)) :=
          SFrac.add_congr (SFrac.mul_assoc _ _ _) (SFrac.neg_mul_left _ _)
      _ ≈q add (mul a (mul c e)) (neg (mul b (mul d e))) :=
          SFrac.add_congr (SFrac.eqv_refl _) (SFrac.neg_congr (SFrac.mul_assoc _ _ _))
  have L2 : neg (mul (add (mul a d) (mul b c)) f) ≈q add (neg (mul a (mul d f))) (neg (mul b (mul c f))) :=
    calc neg (mul (add (mul a d) (mul b c)) f) ≈q neg (add (mul (mul a d) f) (mul (mul b c) f)) :=
          SFrac.neg_congr (SFrac.add_mul _ _ _)
      _ ≈q add (neg (mul (mul a d) f)) (neg (mul (mul b c) f)) := SFrac.neg_add _ _
      _ ≈q add (neg (mul a (mul d f))) (neg (mul b (mul c f))) :=
          SFrac.add_congr (SFrac.neg_congr (SFrac.mul_assoc _ _ _)) (SFrac.neg_congr (SFrac.mul_assoc _ _ _))
  have R1 : mul a (add (mul c e) (neg (mul d f))) ≈q add (mul a (mul c e)) (neg (mul a (mul d f))) :=
    SFrac.eqv_trans (SFrac.mul_add _ _ _) (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.neg_mul_right _ _))
  have R2 : neg (mul b (add (mul c f) (mul d e))) ≈q add (neg (mul b (mul c f))) (neg (mul b (mul d e))) :=
    SFrac.eqv_trans (SFrac.neg_congr (SFrac.mul_add _ _ _)) (SFrac.neg_add _ _)
  exact SFrac.eqv_trans (SFrac.add_congr L1 L2)
    (SFrac.eqv_trans (regroup _ _ _ _) (SFrac.eqv_symm (SFrac.add_congr R1 R2)))

theorem im_assoc (a b c d e f : SFrac) :
    add (mul (add (mul a c) (neg (mul b d))) f) (mul (add (mul a d) (mul b c)) e) ≈q
      add (mul a (add (mul c f) (mul d e))) (mul b (add (mul c e) (neg (mul d f)))) := by
  have L1 : mul (add (mul a c) (neg (mul b d))) f ≈q add (mul a (mul c f)) (neg (mul b (mul d f))) :=
    calc mul (add (mul a c) (neg (mul b d))) f ≈q add (mul (mul a c) f) (mul (neg (mul b d)) f) :=
          SFrac.add_mul _ _ _
      _ ≈q add (mul a (mul c f)) (neg (mul (mul b d) f)) :=
          SFrac.add_congr (SFrac.mul_assoc _ _ _) (SFrac.neg_mul_left _ _)
      _ ≈q add (mul a (mul c f)) (neg (mul b (mul d f))) :=
          SFrac.add_congr (SFrac.eqv_refl _) (SFrac.neg_congr (SFrac.mul_assoc _ _ _))
  have L2 : mul (add (mul a d) (mul b c)) e ≈q add (mul a (mul d e)) (mul b (mul c e)) :=
    SFrac.eqv_trans (SFrac.add_mul _ _ _) (SFrac.add_congr (SFrac.mul_assoc _ _ _) (SFrac.mul_assoc _ _ _))
  have R1 : mul a (add (mul c f) (mul d e)) ≈q add (mul a (mul c f)) (mul a (mul d e)) :=
    SFrac.mul_add _ _ _
  have R2 : mul b (add (mul c e) (neg (mul d f))) ≈q add (mul b (mul c e)) (neg (mul b (mul d f))) :=
    SFrac.eqv_trans (SFrac.mul_add _ _ _) (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.neg_mul_right _ _))
  exact SFrac.eqv_trans (SFrac.add_congr L1 L2)
    (SFrac.eqv_trans (regroup _ _ _ _) (SFrac.eqv_symm (SFrac.add_congr R1 R2)))

end SFrac

/-! ## Field laws for the doubled register -/

namespace GQ

instance : Trans Eqv Eqv Eqv := ⟨eqv_trans⟩

local infix:50 " ≈q " => SFrac.Eqv

/-- Zero. -/
def zero : GQ := ofRat SFrac.zero

/-- One. -/
def one : GQ := ofRat SFrac.one

theorem add_congr {z z' w w' : GQ} (hz : Eqv z z') (hw : Eqv w w') : Eqv (add z w) (add z' w') :=
  ⟨SFrac.add_congr hz.1 hw.1, SFrac.add_congr hz.2 hw.2⟩

theorem neg_congr {z w : GQ} (h : Eqv z w) : Eqv (neg z) (neg w) :=
  ⟨SFrac.neg_congr h.1, SFrac.neg_congr h.2⟩

theorem mul_congr {z z' w w' : GQ} (hz : Eqv z z') (hw : Eqv w w') : Eqv (mul z w) (mul z' w') :=
  ⟨SFrac.add_congr (SFrac.mul_congr hz.1 hw.1) (SFrac.neg_congr (SFrac.mul_congr hz.2 hw.2)),
   SFrac.add_congr (SFrac.mul_congr hz.1 hw.2) (SFrac.mul_congr hz.2 hw.1)⟩

theorem add_comm (z w : GQ) : Eqv (add z w) (add w z) :=
  ⟨SFrac.add_comm _ _, SFrac.add_comm _ _⟩

theorem add_assoc (z w v : GQ) : Eqv (add (add z w) v) (add z (add w v)) :=
  ⟨SFrac.add_assoc _ _ _, SFrac.add_assoc _ _ _⟩

theorem add_zero (z : GQ) : Eqv (add z zero) z := ⟨SFrac.add_zero _, SFrac.add_zero _⟩

theorem add_neg (z : GQ) : Eqv (add z (neg z)) zero := ⟨SFrac.add_neg _, SFrac.add_neg _⟩

theorem mul_comm (z w : GQ) : Eqv (mul z w) (mul w z) :=
  ⟨SFrac.add_congr (SFrac.mul_comm _ _) (SFrac.neg_congr (SFrac.mul_comm _ _)),
   SFrac.eqv_trans (SFrac.add_comm _ _) (SFrac.add_congr (SFrac.mul_comm _ _) (SFrac.mul_comm _ _))⟩

theorem mul_one (z : GQ) : Eqv (mul z one) z :=
  ⟨calc SFrac.add (SFrac.mul z.re SFrac.one) (SFrac.neg (SFrac.mul z.im SFrac.zero))
        ≈q SFrac.add z.re (SFrac.neg SFrac.zero) :=
          SFrac.add_congr (SFrac.mul_one _) (SFrac.neg_congr (SFrac.mul_zero _))
      _ ≈q SFrac.add z.re SFrac.zero := SFrac.add_congr (SFrac.eqv_refl _) SFrac.neg_zero
      _ ≈q z.re := SFrac.add_zero _,
   calc SFrac.add (SFrac.mul z.re SFrac.zero) (SFrac.mul z.im SFrac.one)
        ≈q SFrac.add SFrac.zero z.im := SFrac.add_congr (SFrac.mul_zero _) (SFrac.mul_one _)
      _ ≈q z.im := SFrac.zero_add _⟩

theorem zero_ne_one : ¬ Eqv zero one := fun h => SFrac.zero_ne_one h.1

/-- Multiplication is associative. -/
theorem mul_assoc (z w v : GQ) : Eqv (mul (mul z w) v) (mul z (mul w v)) :=
  ⟨SFrac.re_assoc z.re z.im w.re w.im v.re v.im, SFrac.im_assoc z.re z.im w.re w.im v.re v.im⟩

/-- Multiplication distributes over addition. -/
theorem mul_add (z w v : GQ) : Eqv (mul z (add w v)) (add (mul z w) (mul z v)) :=
  ⟨calc SFrac.add (SFrac.mul z.re (SFrac.add w.re v.re)) (SFrac.neg (SFrac.mul z.im (SFrac.add w.im v.im)))
        ≈q SFrac.add (SFrac.add (SFrac.mul z.re w.re) (SFrac.mul z.re v.re))
            (SFrac.add (SFrac.neg (SFrac.mul z.im w.im)) (SFrac.neg (SFrac.mul z.im v.im))) :=
          SFrac.add_congr (SFrac.mul_add _ _ _)
            (SFrac.eqv_trans (SFrac.neg_congr (SFrac.mul_add _ _ _)) (SFrac.neg_add _ _))
      _ ≈q _ := SFrac.add_add_add_comm _ _ _ _,
   SFrac.eqv_trans (SFrac.add_congr (SFrac.mul_add _ _ _) (SFrac.mul_add _ _ _))
     (SFrac.add_add_add_comm _ _ _ _)⟩

/-! ## Inverses: the conjugate over the norm -/

/-- The norm `a² + b²`. -/
def norm (z : GQ) : SFrac := SFrac.add (SFrac.mul z.re z.re) (SFrac.mul z.im z.im)

/-- The norm vanishes only at zero. -/
theorem norm_eqv_zero {z : GQ} (h : norm z ≈q SFrac.zero) : Eqv z zero :=
  have ha := SFrac.sq_nonneg z.re
  have hb := SFrac.sq_nonneg z.im
  ⟨SFrac.sq_eqv_zero (SFrac.eqv_zero_of_add_left ha hb h),
   SFrac.sq_eqv_zero (SFrac.eqv_zero_of_add_right ha hb h)⟩

/-- The conjugate. -/
def conj (z : GQ) : GQ := ⟨z.re, SFrac.neg z.im⟩

/-- Every nonzero Gaussian rational has an inverse: the conjugate over the norm. -/
theorem exists_mul_inv (z : GQ) (hz : ¬ Eqv z zero) : ∃ w, Eqv (mul z w) one := by
  obtain ⟨q, hq⟩ := SFrac.exists_mul_inv (norm z) (fun h => hz (norm_eqv_zero h))
  refine ⟨⟨SFrac.mul z.re q, SFrac.neg (SFrac.mul z.im q)⟩, ?_, ?_⟩
  · show SFrac.add (SFrac.mul z.re (SFrac.mul z.re q))
      (SFrac.neg (SFrac.mul z.im (SFrac.neg (SFrac.mul z.im q)))) ≈q SFrac.one
    calc SFrac.add (SFrac.mul z.re (SFrac.mul z.re q))
          (SFrac.neg (SFrac.mul z.im (SFrac.neg (SFrac.mul z.im q))))
        ≈q SFrac.add (SFrac.mul (SFrac.mul z.re z.re) q) (SFrac.mul (SFrac.mul z.im z.im) q) :=
          SFrac.add_congr (SFrac.eqv_symm (SFrac.mul_assoc _ _ _))
            (SFrac.eqv_trans (SFrac.neg_congr (SFrac.neg_mul_right _ _))
              (SFrac.eqv_trans (SFrac.neg_neg _) (SFrac.eqv_symm (SFrac.mul_assoc _ _ _))))
      _ ≈q SFrac.mul (norm z) q := SFrac.eqv_symm (SFrac.add_mul _ _ _)
      _ ≈q SFrac.one := hq
  · show SFrac.add (SFrac.mul z.re (SFrac.neg (SFrac.mul z.im q))) (SFrac.mul z.im (SFrac.mul z.re q))
      ≈q SFrac.zero
    calc SFrac.add (SFrac.mul z.re (SFrac.neg (SFrac.mul z.im q))) (SFrac.mul z.im (SFrac.mul z.re q))
        ≈q SFrac.add (SFrac.neg (SFrac.mul z.re (SFrac.mul z.im q))) (SFrac.mul z.re (SFrac.mul z.im q)) :=
          SFrac.add_congr (SFrac.neg_mul_right _ _) (SFrac.mul_left_comm _ _ _)
      _ ≈q SFrac.add (SFrac.mul z.re (SFrac.mul z.im q)) (SFrac.neg (SFrac.mul z.re (SFrac.mul z.im q))) :=
          SFrac.add_comm _ _
      _ ≈q SFrac.zero := SFrac.add_neg _

/-- A nonzero element times the conjugate is the norm, a rational. -/
theorem mul_conj (z : GQ) : Eqv (mul z (conj z)) (ofRat (norm z)) :=
  ⟨SFrac.add_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (SFrac.neg_congr (SFrac.neg_mul_right _ _)) (SFrac.neg_neg _)),
   calc SFrac.add (SFrac.mul z.re (SFrac.neg z.im)) (SFrac.mul z.im z.re)
        ≈q SFrac.add (SFrac.neg (SFrac.mul z.re z.im)) (SFrac.mul z.re z.im) :=
          SFrac.add_congr (SFrac.neg_mul_right _ _) (SFrac.mul_comm _ _)
      _ ≈q SFrac.add (SFrac.mul z.re z.im) (SFrac.neg (SFrac.mul z.re z.im)) := SFrac.add_comm _ _
      _ ≈q SFrac.zero := SFrac.add_neg _⟩

end GQ

end NumberTheory
