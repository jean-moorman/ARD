import NumberTheory.«25_TheDoubledRegisterIsAField»

/-!
# 26 — The doubled register has exactly two scalar mediations

Among the Gaussian rationals, the square roots of `−1` are exactly `i` and `−i`
(`GQ.sq_eqv_neg_one_iff`): the doubled register hosts a mediation (24), and exactly two scalar
ones, multiplication by `±i` (`GQ.opMediator_mul_iff`, 29). Square roots of negation that are not
multiplications also exist (`GQ.stretchRotate`, 30).

The proof needs three facts about the rationals, proved here without axioms:
* `x + x = 0` only for `x = 0` (`SFrac.add_self_eqv_zero`);
* a product is zero only if a factor is (`SFrac.mul_eqv_zero`), from the integer case
  (`zmul_eqv_zero`), using that every integer is `±m` for a natural `m` (`Signed`);
* `x · x = 1` only for `x = ±1` (`SFrac.sq_eqv_one`).
No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Signed integers -/

/-- `w` is the integer `+m` or `−m`. -/
def Signed (w : Weight) (m : Nat) : Prop :=
  Isometric w (zofNat m) ∨ Isometric w (zneg (zofNat m))

theorem exists_signed (w : Weight) : ∃ m, Signed w m :=
  let ⟨m, h⟩ := exists_zofNat_or_zneg (w false) (w true)
  ⟨m, h.elim (fun h => Or.inl (isometric_congr (SFrac.mkW_eq w) (fun _ => rfl) h))
    (fun h => Or.inr (isometric_congr (SFrac.mkW_eq w) (fun _ => rfl) h))⟩

theorem signed_mul {w v : Weight} {m k : Nat} (hw : Signed w m) (hv : Signed v k) :
    Signed (zmul w v) (m * k) := by
  rcases hw with hw | hw <;> rcases hv with hv | hv
  · exact Or.inl (isometric_trans (zmul_congr hw hv) (zofNat_mul m k))
  · refine Or.inr (isometric_trans (zmul_congr hw hv) (isometric_trans (zmul_comm _ _)
      (isometric_trans (zmul_zneg_left _ _) (zneg_congr ?_))))
    rw [Nat.mul_comm m k]; exact zofNat_mul k m
  · exact Or.inr (isometric_trans (zmul_congr hw hv)
      (isometric_trans (zmul_zneg_left _ _) (zneg_congr (zofNat_mul m k))))
  · exact Or.inl (isometric_trans (zmul_congr hw hv)
      (isometric_trans (zmul_zneg_zneg _ _) (zofNat_mul m k)))

theorem signed_eq_zero {w : Weight} {m : Nat} (hw : Signed w m) (h0 : Isometric w zeroW) :
    m = 0 :=
  hw.elim (fun h => (zofNat_iso_iff m 0).1 (isometric_trans (isometric_symm h) h0))
    (fun h => (zofNat_iso_iff m 0).1 (zneg_congr (isometric_trans (isometric_symm h) h0)))

theorem eqv_zero_of_signed_zero {w : Weight} (hw : Signed w 0) : Isometric w zeroW :=
  hw.elim id id

/-- An integer product is zero only if a factor is. -/
theorem zmul_eqv_zero {w v : Weight} (h : Isometric (zmul w v) zeroW) :
    Isometric w zeroW ∨ Isometric v zeroW :=
  let ⟨m, hm⟩ := exists_signed w
  let ⟨k, hk⟩ := exists_signed v
  have hmk : m * k = 0 := signed_eq_zero (signed_mul hm hk) h
  match m, hm, hmk with
  | 0, hm, _ => Or.inl (eqv_zero_of_signed_zero hm)
  | m + 1, _, hmk =>
    Or.inr (eqv_zero_of_signed_zero (eq_zero_of_mul_eq_zero_left (Nat.zero_lt_succ m) hmk ▸ hk))

/-! ## Rational facts -/

namespace SFrac

local infix:50 " ≈q " => Eqv

/-- `x + x = 0` only for `x = 0`. -/
theorem add_self_eqv_zero {x : SFrac} (h : add x x ≈q zero) : x ≈q zero := by
  have h' : x.num false * x.den + x.num false * x.den + 0 =
      x.num true * x.den + x.num true * x.den + 0 := (eqv_zero_iff _).1 h
  exact (eqv_zero_iff x).2 (congrArg (· + 0)
    (Nat.eq_of_mul_eq_mul_right x.den_pos (add_self_inj' h')))

/-- A product of rationals is zero only if a factor is. -/
theorem mul_eqv_zero {x y : SFrac} (h : mul x y ≈q zero) : x ≈q zero ∨ y ≈q zero :=
  (zmul_eqv_zero ((eqv_zero_iff _).1 h)).elim (fun h => Or.inl ((eqv_zero_iff x).2 h))
    (fun h => Or.inr ((eqv_zero_iff y).2 h))

theorem neg_mul_neg (p q : SFrac) : mul (neg p) (neg q) ≈q mul p q :=
  eqv_trans (neg_mul_left _ _) (eqv_trans (neg_congr (neg_mul_right _ _)) (neg_neg _))

/-- `x · x = 1` only for `x = ±1`. -/
theorem sq_eqv_one {x : SFrac} (h : mul x x ≈q one) : x ≈q one ∨ x ≈q neg one := by
  obtain ⟨m, hm⟩ := exists_signed x.num
  have hsq : Isometric (zmul x.num x.num) (zofNat (m * m)) :=
    (signed_mul hm hm).elim id (fun h' => by
      rcases hm with hm | hm
      · exact isometric_trans (zmul_congr hm hm) (zofNat_mul m m)
      · exact isometric_trans (zmul_congr hm hm)
          (isometric_trans (zmul_zneg_zneg _ _) (zofNat_mul m m)))
  have h1 : Isometric (scale (zmul x.num x.num) 1) (scale (zofNat 1) (x.den * x.den)) := h
  have h2 : Isometric (zofNat (m * m)) (scale (zofNat 1) (x.den * x.den)) :=
    isometric_trans (isometric_symm hsq) (isometric_congr (scale_one _) (fun _ => rfl) h1)
  have hmd : m * m = x.den * x.den := by
    have e : m * m + 0 * (x.den * x.den) = 0 + 1 * (x.den * x.den) := h2
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e
    exact e
  have hd : m = x.den := mul_self_inj' hmd
  subst hd
  rcases hm with hm | hm
  · exact Or.inl (isometric_congr (fun b => (scale_one _ b).symm)
      (fun | false => (Nat.one_mul _).symm | true => (Nat.zero_mul _).symm) hm)
  · exact Or.inr (isometric_congr (fun b => (scale_one _ b).symm)
      (fun | false => (Nat.zero_mul _).symm | true => (Nat.one_mul _).symm) hm)

end SFrac

/-! ## Exactly two mediations -/

namespace GQ

local infix:50 " ≈q " => SFrac.Eqv

theorem neg_i_mul_neg_i : Eqv (mul (neg i) (neg i)) (ofRat (SFrac.neg SFrac.one)) :=
  ⟨SFrac.eqv_trans
      (SFrac.add_congr (SFrac.eqv_trans (SFrac.neg_mul_neg _ _) (SFrac.zero_mul _))
        (SFrac.neg_congr (SFrac.eqv_trans (SFrac.neg_mul_neg _ _) (SFrac.one_mul _))))
      (SFrac.zero_add _),
   SFrac.eqv_trans
      (SFrac.add_congr (SFrac.eqv_trans (SFrac.neg_mul_neg _ _) (SFrac.zero_mul _))
        (SFrac.eqv_trans (SFrac.neg_mul_neg _ _) (SFrac.mul_zero _)))
      (SFrac.zero_add _)⟩

/-- The square roots of `−1` in the doubled register are exactly `i` and `−i`. -/
theorem sq_eqv_neg_one_iff (z : GQ) :
    Eqv (mul z z) (ofRat (SFrac.neg SFrac.one)) ↔ Eqv z i ∨ Eqv z (neg i) := by
  constructor
  · intro h
    have him : SFrac.add (SFrac.mul z.re z.im) (SFrac.mul z.im z.re) ≈q SFrac.zero := h.2
    have hre : SFrac.add (SFrac.mul z.re z.re) (SFrac.neg (SFrac.mul z.im z.im)) ≈q
        SFrac.neg SFrac.one := h.1
    have hab : SFrac.mul z.re z.im ≈q SFrac.zero := SFrac.add_self_eqv_zero
      (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.mul_comm _ _)) him)
    rcases SFrac.mul_eqv_zero hab with ha | hb
    · have hbb : SFrac.mul z.im z.im ≈q SFrac.one := by
        have e : SFrac.neg (SFrac.mul z.im z.im) ≈q SFrac.neg SFrac.one :=
          SFrac.eqv_trans (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.add_congr
            (SFrac.eqv_trans (SFrac.mul_congr ha ha) (SFrac.zero_mul _)) (SFrac.eqv_refl _))
            (SFrac.zero_add _))) hre
        exact SFrac.eqv_trans (SFrac.eqv_symm (SFrac.neg_neg _))
          (SFrac.eqv_trans (SFrac.neg_congr e) (SFrac.neg_neg _))
      rcases SFrac.sq_eqv_one hbb with h1 | h1
      · exact Or.inl ⟨ha, h1⟩
      · exact Or.inr ⟨SFrac.eqv_trans ha (SFrac.eqv_symm SFrac.neg_zero), h1⟩
    · exfalso
      exact SFrac.no_sqrt_neg_one z.re (SFrac.eqv_trans (SFrac.eqv_symm
        (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.eqv_trans
          (SFrac.neg_congr (SFrac.eqv_trans (SFrac.mul_congr hb hb) (SFrac.zero_mul _)))
          SFrac.neg_zero)) (SFrac.add_zero _))) hre)
  · rintro (h | h)
    · exact eqv_trans (mul_congr h h) i_mul_i
    · exact eqv_trans (mul_congr h h) neg_i_mul_neg_i

end GQ

end NumberTheory
