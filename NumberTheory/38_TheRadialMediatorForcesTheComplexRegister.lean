import NumberTheory.«37_ScaleAddressingCarriesTheIsometricMediatorToTheRadial»

/-!
# 38 — The radial mediator forces the complex register

* **The reals do not host the radial mediator of the golden binary.** No real squares to `−1`
  (`Real.no_sqrt_neg_one`); with `ψ = 1 − φ`, `φ ψ = −1` (`Real.phi_mul_psi`), so `φ` and `ψ` have
  no geometric mean among the reals (`Real.no_mid_phi_psi`), while their arithmetic mean `½` is
  real (`Real.phi_add_psi`, `Real.mid_phi_psi_half`).
* **The complex register** `Cpx`: pairs of reals, compared componentwise, with
  `(a, b)(c, d) = (ac − bd, ad + bc)`. It is a commutative ring (`Cpx.cring`), and `i = (0, 1)`
  squares to `−1` (`Cpx.i_mul_i`).
* **Exactly two radial mediators.** The square roots of `−1` in `Cpx` are exactly `i` and `−i`
  (`Cpx.mul_self_eqv_neg_one_iff`), and so are the geometric means of `φ` and `ψ`
  (`Cpx.mid_phi_psi_iff`). The case split uses apartness, not decided equality: from `z² = −1`,
  the imaginary part `b` has `b² = 1 + a² > 0`, so `b` is invertible, hence apart from `0`, hence
  positive or negative.

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

namespace Real

open SFrac

/-- No real squares to `−1`. -/
theorem no_sqrt_neg_one (x : Real) : ¬ Eqv (mul x x) (neg one) := fun h => by
  -- at index 2: 0 ≤ (x x)₂ and |(x x)₂ + 1| ≤ 1/2, so 1 ≤ 1/2
  let sq := (mul x x).seq 2
  have hsq : le SFrac.zero sq := sq_nonneg _
  have hc : le (dist sq (SFrac.neg SFrac.one)) (SFrac.add (dyadic 2) (dyadic 2)) :=
    close_of_eqv h 2
  have h1 : le (SFrac.add sq SFrac.one) (dyadic 1) :=
    le_congr (SFrac.add_congr (SFrac.eqv_refl _) (neg_neg _)) (dyadic_add_dyadic 1)
      (le_trans (le_abs _) hc)
  have h2 : le SFrac.one (SFrac.add sq SFrac.one) :=
    le_congr (zero_add _) (SFrac.eqv_refl _) (add_le_add_right _ hsq)
  exact (fun h' => Nat.not_succ_le_self 1 h' : lt (dyadic 1) SFrac.one) (le_trans h2 h1)

/-- `ψ = 1 − φ = (1 − √5)/2`. -/
def psi : Real := add one (neg phi)

/-- `φ ψ = −1`. -/
theorem phi_mul_psi : Eqv (mul phi psi) (neg one) :=
  -- φ (1 − φ) = φ − φ² = φ − (φ + 1)
  eqv_trans (Ring.eqv_of_check cring (Ring.env cring [phi])
      (Ring.v 0 * (1 - Ring.v 0)) (Ring.v 0 - Ring.v 0 * Ring.v 0) rfl)
    (eqv_trans (add_congr (eqv_refl _) (neg_congr phi_mul_self))
      (Ring.eqv_of_check cring (Ring.env cring [phi]) (Ring.v 0 - (Ring.v 0 + 1)) (-1) rfl))

/-- `φ` and `ψ` have no geometric mean among the reals. -/
theorem no_mid_phi_psi (m : Real) : ¬ Mid Eqv mul phi psi m := fun h =>
  no_sqrt_neg_one m (eqv_trans h phi_mul_psi)

/-- `φ + ψ = 1`. -/
theorem phi_add_psi : Eqv (add phi psi) one :=
  Ring.eqv_of_check cring (Ring.env cring [phi]) (Ring.v 0 + (1 - Ring.v 0)) 1 rfl

/-- `½` is the arithmetic mean of `φ` and `ψ` among the reals. -/
theorem mid_phi_psi_half : Mid Eqv add phi psi (ofRat SFrac.half) :=
  eqv_trans (eqv_of_pointwise (x := add (ofRat SFrac.half) (ofRat SFrac.half)) (y := one)
    fun _ => rfl) (eqv_symm phi_add_psi)

end Real

/-! ## The complex register -/

/-- `a + b i` with `a, b` real, as a pair. -/
structure Cpx where
  re : Real
  im : Real

namespace Cpx

/-- Componentwise equality. -/
def Eqv (z w : Cpx) : Prop := Real.Eqv z.re w.re ∧ Real.Eqv z.im w.im

theorem eqv_def (z w : Cpx) : Eqv z w = (Real.Eqv z.re w.re ∧ Real.Eqv z.im w.im) := rfl

theorem eqv_refl (z : Cpx) : Eqv z z := ⟨Real.eqv_refl _, Real.eqv_refl _⟩
theorem eqv_symm {z w : Cpx} (h : Eqv z w) : Eqv w z := ⟨Real.eqv_symm h.1, Real.eqv_symm h.2⟩
theorem eqv_trans {z w v : Cpx} (h₁ : Eqv z w) (h₂ : Eqv w v) : Eqv z v :=
  ⟨Real.eqv_trans h₁.1 h₂.1, Real.eqv_trans h₁.2 h₂.2⟩

/-- A real, on the line. -/
def ofReal (x : Real) : Cpx := ⟨x, Real.zero⟩

def zero : Cpx := ofReal Real.zero
def one : Cpx := ofReal Real.one

/-- Sum. -/
def add (z w : Cpx) : Cpx := ⟨Real.add z.re w.re, Real.add z.im w.im⟩

/-- Negation. -/
def neg (z : Cpx) : Cpx := ⟨Real.neg z.re, Real.neg z.im⟩

/-- Product: `(a + b i)(c + d i) = (ac − bd) + (ad + bc) i`. -/
def mul (z w : Cpx) : Cpx :=
  ⟨Real.add (Real.mul z.re w.re) (Real.neg (Real.mul z.im w.im)),
   Real.add (Real.mul z.re w.im) (Real.mul z.im w.re)⟩

/-- The imaginary unit. -/
def i : Cpx := ⟨Real.zero, Real.one⟩

section Laws

open Ring (v env eqv_of_check)

theorem add_congr {z z' w w' : Cpx} (hz : Eqv z z') (hw : Eqv w w') : Eqv (add z w) (add z' w') :=
  ⟨Real.add_congr hz.1 hw.1, Real.add_congr hz.2 hw.2⟩

theorem neg_congr {z w : Cpx} (h : Eqv z w) : Eqv (neg z) (neg w) :=
  ⟨Real.neg_congr h.1, Real.neg_congr h.2⟩

theorem mul_congr {z z' w w' : Cpx} (hz : Eqv z z') (hw : Eqv w w') : Eqv (mul z w) (mul z' w') :=
  ⟨Real.add_congr (Real.mul_congr hz.1 hw.1) (Real.neg_congr (Real.mul_congr hz.2 hw.2)),
   Real.add_congr (Real.mul_congr hz.1 hw.2) (Real.mul_congr hz.2 hw.1)⟩

theorem add_assoc (z w u : Cpx) : Eqv (add (add z w) u) (add z (add w u)) :=
  ⟨Real.add_assoc _ _ _, Real.add_assoc _ _ _⟩

theorem add_comm (z w : Cpx) : Eqv (add z w) (add w z) := ⟨Real.add_comm _ _, Real.add_comm _ _⟩

theorem add_zero (z : Cpx) : Eqv (add z zero) z := ⟨Real.add_zero _, Real.add_zero _⟩

theorem add_neg (z : Cpx) : Eqv (add z (neg z)) zero := ⟨Real.add_neg _, Real.add_neg _⟩

theorem mul_comm (z w : Cpx) : Eqv (mul z w) (mul w z) :=
  ⟨eqv_of_check Real.cring (env Real.cring [z.re, z.im, w.re, w.im])
      (v 0 * v 2 - v 1 * v 3) (v 2 * v 0 - v 3 * v 1) rfl,
   eqv_of_check Real.cring (env Real.cring [z.re, z.im, w.re, w.im])
      (v 0 * v 3 + v 1 * v 2) (v 2 * v 1 + v 3 * v 0) rfl⟩

theorem mul_one (z : Cpx) : Eqv (mul z one) z :=
  ⟨eqv_of_check Real.cring (env Real.cring [z.re, z.im]) (v 0 * 1 - v 1 * 0) (v 0) rfl,
   eqv_of_check Real.cring (env Real.cring [z.re, z.im]) (v 0 * 0 + v 1 * 1) (v 1) rfl⟩

theorem mul_assoc (z w u : Cpx) : Eqv (mul (mul z w) u) (mul z (mul w u)) :=
  ⟨eqv_of_check Real.cring (env Real.cring [z.re, z.im, w.re, w.im, u.re, u.im])
      ((v 0 * v 2 - v 1 * v 3) * v 4 - (v 0 * v 3 + v 1 * v 2) * v 5)
      (v 0 * (v 2 * v 4 - v 3 * v 5) - v 1 * (v 2 * v 5 + v 3 * v 4)) rfl,
   eqv_of_check Real.cring (env Real.cring [z.re, z.im, w.re, w.im, u.re, u.im])
      ((v 0 * v 2 - v 1 * v 3) * v 5 + (v 0 * v 3 + v 1 * v 2) * v 4)
      (v 0 * (v 2 * v 5 + v 3 * v 4) + v 1 * (v 2 * v 4 - v 3 * v 5)) rfl⟩

theorem mul_add (z w u : Cpx) : Eqv (mul z (add w u)) (add (mul z w) (mul z u)) :=
  ⟨eqv_of_check Real.cring (env Real.cring [z.re, z.im, w.re, w.im, u.re, u.im])
      (v 0 * (v 2 + v 4) - v 1 * (v 3 + v 5))
      ((v 0 * v 2 - v 1 * v 3) + (v 0 * v 4 - v 1 * v 5)) rfl,
   eqv_of_check Real.cring (env Real.cring [z.re, z.im, w.re, w.im, u.re, u.im])
      (v 0 * (v 3 + v 5) + v 1 * (v 2 + v 4))
      ((v 0 * v 3 + v 1 * v 2) + (v 0 * v 5 + v 1 * v 4)) rfl⟩

end Laws

/-- The complex register, as a commutative ring up to componentwise equality. -/
def cring : Ring.CRing Cpx where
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

/-- The reals embed faithfully, as a subring. -/
theorem ofReal_eqv_iff (x y : Real) : Eqv (ofReal x) (ofReal y) ↔ Real.Eqv x y :=
  ⟨fun h => h.1, fun h => ⟨h, Real.eqv_refl _⟩⟩

theorem ofReal_mul (x y : Real) : Eqv (ofReal (Real.mul x y)) (mul (ofReal x) (ofReal y)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (Ring.v 0 * Ring.v 1)
      (Ring.v 0 * Ring.v 1 - 0 * 0) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) 0
      (Ring.v 0 * 0 + 0 * Ring.v 1) rfl⟩

/-- `i · i = −1`. -/
theorem i_mul_i : Eqv (mul i i) (ofReal (Real.neg Real.one)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 - 1 * 1) (-1) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 1 + 1 * 0) 0 rfl⟩

/-- `i` is not on the line. -/
theorem i_not_real (x : Real) : ¬ Eqv i (ofReal x) := fun h =>
  Real.zero_ne_one (Real.eqv_symm h.2)

/-! ## Exactly two radial mediators -/

/-- A real with a square apart from... : if `b·b = 1 + a·a`, then `b` is apart from `0`. -/
theorem apart_zero_of_mul_self_eqv {a b : Real}
    (h : Real.Eqv (Real.mul b b) (Real.add Real.one (Real.mul a a))) : Real.Apart b Real.zero :=
  have hpos : Real.Pos (Real.mul b b) :=
    Real.pos_congr (Real.eqv_symm h) (Real.pos_add_nonneg Real.pos_one (Real.nonNeg_mul_self a))
  let ⟨c, hc⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 hpos))
  Real.apart_zero_of_mul_eqv_one (y := Real.mul b c)
    (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _)) hc)

/-- If `u v = 0` and `v` is invertible, then `u = 0`. -/
theorem eqv_zero_of_mul_eqv_zero {u v w : Real} (huv : Real.Eqv (Real.mul u v) Real.zero)
    (hvw : Real.Eqv (Real.mul v w) Real.one) : Real.Eqv u Real.zero :=
  Real.eqv_trans (Real.eqv_symm (Real.mul_one u))
    (Real.eqv_trans (Real.mul_congr (Real.eqv_refl u) (Real.eqv_symm hvw))
      (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _))
        (Real.eqv_trans (Real.mul_congr huv (Real.eqv_refl w))
          (Ring.CRing.zero_mul Real.cring w))))

/-- `(−i)(−i) = i · i`. -/
theorem neg_i_mul_neg_i : Eqv (mul (neg i) (neg i)) (mul i i) :=
  have hre : Real.Eqv (Real.add (Real.mul (Real.neg Real.zero) (Real.neg Real.zero))
      (Real.neg (Real.mul (Real.neg Real.one) (Real.neg Real.one))))
      (Real.add (Real.mul Real.zero Real.zero) (Real.neg (Real.mul Real.one Real.one))) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [])
      ((-0) * (-0) - (-1) * (-1)) (0 * 0 - 1 * 1) rfl
  have him : Real.Eqv (Real.add (Real.mul (Real.neg Real.zero) (Real.neg Real.one))
      (Real.mul (Real.neg Real.one) (Real.neg Real.zero)))
      (Real.add (Real.mul Real.zero Real.one) (Real.mul Real.one Real.zero)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [])
      ((-0) * (-1) + (-1) * (-0)) (0 * 1 + 1 * 0) rfl
  ⟨hre, him⟩

/-- The square roots of `−1` in the complex register are exactly `i` and `−i`. -/
theorem mul_self_eqv_neg_one_iff (z : Cpx) :
    Eqv (mul z z) (ofReal (Real.neg Real.one)) ↔ Eqv z i ∨ Eqv z (neg i) := by
  constructor
  · intro h
    let a := z.re
    let b := z.im
    have hre : Real.Eqv (Real.add (Real.mul a a) (Real.neg (Real.mul b b)))
        (Real.neg Real.one) := h.1
    have him : Real.Eqv (Real.add (Real.mul a b) (Real.mul b a)) Real.zero := h.2
    -- b² = 1 + a²
    have hb2 : Real.Eqv (Real.mul b b) (Real.add Real.one (Real.mul a a)) :=
      Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b])
          (Ring.v 1 * Ring.v 1)
          ((1 + Ring.v 0 * Ring.v 0) - ((Ring.v 0 * Ring.v 0 - Ring.v 1 * Ring.v 1) + 1)) rfl)
        (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
            (Real.neg_congr (Real.eqv_trans (Real.add_congr hre (Real.eqv_refl _))
              (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 + 1) 0 rfl))))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) ((1 + Ring.v 0 * Ring.v 0) - 0)
            (1 + Ring.v 0 * Ring.v 0) rfl))
    -- b is invertible: b · (b c) = 1
    have hpos : Real.Pos (Real.mul b b) :=
      Real.pos_congr (Real.eqv_symm hb2) (Real.pos_add_nonneg Real.pos_one (Real.nonNeg_mul_self a))
    obtain ⟨c, hc⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 hpos))
    have hbinv : Real.Eqv (Real.mul b (Real.mul b c)) Real.one :=
      Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _)) hc
    -- a b = 0, so a = 0
    let h2 := Real.ofRat SFrac.half
    have zh : Real.Eqv (Real.add (Real.add h2 h2) (Real.neg Real.one)) Real.zero :=
      Real.eqv_of_pointwise fun _ => rfl
    have hab : Real.Eqv (Real.mul a b) Real.zero :=
      Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, h2])
          (Ring.v 0 * Ring.v 1)
          (Ring.v 2 * (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0) -
            (Ring.v 0 * Ring.v 1) * ((Ring.v 2 + Ring.v 2) - 1)) rfl)
        (Real.eqv_trans (Real.add_congr (Real.mul_congr (Real.eqv_refl _) him)
            (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) zh)))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h2, Real.mul a b])
            (Ring.v 0 * 0 - Ring.v 1 * 0) 0 rfl))
    have ha : Real.Eqv a Real.zero := eqv_zero_of_mul_eqv_zero hab hbinv
    -- b² = 1
    have hbb : Real.Eqv (Real.mul b b) Real.one :=
      Real.eqv_trans hb2 (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
          (Real.eqv_trans (Real.mul_congr ha ha) (Ring.CRing.zero_mul Real.cring _)))
        (Real.add_zero _))
    have hnn1 : Real.NonNeg Real.one := Real.nonNeg_ofRat SFrac.zero_le_one
    rcases Real.apart_zero_of_mul_eqv_one hbinv with hneg | hposb
    · -- b < 0: 1 − b > 0 is invertible and (b + 1)(1 − b) = 1 − b² = 0, so b = −1
      have hp : Real.Pos (Real.add (Real.neg b) Real.one) :=
        Real.pos_add_nonneg (Real.pos_congr (Ring.eqv_of_check Real.cring
          (Ring.env Real.cring [b]) (0 - Ring.v 0) (-Ring.v 0) rfl) hneg) hnn1
      obtain ⟨e, he⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 hp))
      have h0 : Real.Eqv (Real.mul (Real.add b Real.one) (Real.add (Real.neg b) Real.one))
          Real.zero :=
        Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b])
            ((Ring.v 0 + 1) * (-Ring.v 0 + 1)) (1 - Ring.v 0 * Ring.v 0) rfl)
          (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr hbb))
            (Real.add_neg _))
      have hb1 : Real.Eqv (Real.add b Real.one) Real.zero := eqv_zero_of_mul_eqv_zero h0 he
      refine Or.inr ⟨Real.eqv_trans ha (Real.eqv_symm (Ring.CRing.neg_zero Real.cring)), ?_⟩
      exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b])
          (Ring.v 0) ((Ring.v 0 + 1) - 1) rfl)
        (Real.eqv_trans (Real.add_congr hb1 (Real.eqv_refl _))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 - 1) (-1) rfl))
    · -- b > 0: b + 1 > 0 is invertible and (b − 1)(b + 1) = b² − 1 = 0, so b = 1
      have hp : Real.Pos (Real.add b Real.one) :=
        Real.pos_add_nonneg ((Real.pos_iff_lt b).2 hposb) hnn1
      obtain ⟨e, he⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 hp))
      have h0 : Real.Eqv (Real.mul (Real.add b (Real.neg Real.one)) (Real.add b Real.one))
          Real.zero :=
        Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b])
            ((Ring.v 0 - 1) * (Ring.v 0 + 1)) (Ring.v 0 * Ring.v 0 - 1) rfl)
          (Real.eqv_trans (Real.add_congr hbb (Real.eqv_refl _)) (Real.add_neg _))
      have hb1 : Real.Eqv (Real.add b (Real.neg Real.one)) Real.zero :=
        eqv_zero_of_mul_eqv_zero h0 he
      refine Or.inl ⟨ha, ?_⟩
      exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b])
          (Ring.v 0) ((Ring.v 0 - 1) + 1) rfl)
        (Real.eqv_trans (Real.add_congr hb1 (Real.eqv_refl _))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 + 1) 1 rfl))
  · rintro (h | h)
    · exact eqv_trans (mul_congr h h) i_mul_i
    · exact eqv_trans (mul_congr h h) (eqv_trans (neg_i_mul_neg_i) i_mul_i)

/-- The geometric means of `φ` and `ψ` in the complex register are exactly `i` and `−i`. -/
theorem mid_phi_psi_iff (z : Cpx) :
    Mid Eqv mul (ofReal Real.phi) (ofReal Real.psi) z ↔ Eqv z i ∨ Eqv z (neg i) :=
  have e : Eqv (mul (ofReal Real.phi) (ofReal Real.psi)) (ofReal (Real.neg Real.one)) :=
    -- Explicit arguments: inferring them makes the elaborator unfold `Real.phi` (a computed
    -- square-root sequence), which exhausts memory.
    eqv_trans (eqv_symm (ofReal_mul Real.phi Real.psi)) ⟨Real.phi_mul_psi, Real.eqv_refl Real.zero⟩
  ⟨fun h => (mul_self_eqv_neg_one_iff z).1 (eqv_trans h e),
   fun h => eqv_trans ((mul_self_eqv_neg_one_iff z).2 h) (eqv_symm e)⟩

end Cpx

end NumberTheory
