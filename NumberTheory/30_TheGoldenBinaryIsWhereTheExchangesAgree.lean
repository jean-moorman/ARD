import NumberTheory.«29_EachRegisterHostsTheOthersMediator»
import NumberTheory.RingInstances

/-!
# 30 — The golden binary is where the exchanges agree

`Q5` is `ℚ(√5)` as pairs of rationals `(a, b)`, read `a + b√5`, compared componentwise, with
`(a, b) · (c, d) = (ac + 5bd, ad + bc)`. Then `√5 := (0, 1)` squares to `5` (`Q5.sqrt5_sq`),
and no rational does (`SFrac.no_sq_eqv_five`; generally `SFrac.no_sq_eqv_prime`, by descent
through Euclid's lemma, with `5` prime by the computed decision of 22: `prime_five`), so the
pairs are a genuine extension of the rationals. Moreover

* **Where the golden binary comes from.** The isometric exchange `x ↦ 1 − x` (fixing `½`) and
  the radial exchange `x ↦ −1/x` (fixing `±i`) agree at `x` exactly when `x² = x + 1`
  (`SFrac.exchanges_agree_iff`, stated as `x (1 − x) = −1`). No rational is such a point
  (`SFrac.no_exchanges_agree`): `φ` is irrational (`SFrac.no_golden_root`, since
  `(2x − 1)² = 5` would follow). In `ℚ(√5)` the two points are `φ := (½, ½)` and
  `ψ := (½, −½)`, and both exchanges swap them (`Q5.one_sub_phi`, `Q5.one_sub_psi`,
  `Q5.phi_mul_one_sub_phi`). So `{φ, ψ}` is the binary swapped by both exchanges at once;
  `φ + ψ = 1` (`Q5.phi_add_psi`), `φ · ψ = −1` (`Q5.phi_mul_psi`), `φ² = φ + 1`, `ψ² = ψ + 1`
  (`Q5.phi_sq`, `Q5.psi_sq`);
* **the isometric mediator is hosted:** `½` is the arithmetic mean of `φ` and `ψ`
  (`Q5.mid_phi_psi_half`);
* **the radial mediators are not:** `φ` and `ψ` have no geometric mean in `Q5`
  (`Q5.no_mid_phi_psi`), since `a² + 5b²` is never `−1`: their geometric mean `±i` forces
  leaving the line (cf. `GQ.mid_one_neg_one_i`, 29);
* **non-scalar mediations exist:** the stretched quarter turn `(a, b) ↦ (−2b, a/2)` is a square
  root of negation on the Gaussian rationals (`GQ.opMediator_stretchRotate`) that is not a
  multiplication (`GQ.stretchRotate_not_mul`); so the two mediations `±i` of 26 are the two
  *scalar* ones;
* **adjoining `i` hosts it, exactly as `±i`:** in `ℚ(√5, i)` (`Q5i`, read `u + v√5` with `u, v`
  Gaussian rationals), the geometric means of `φ` and `ψ` are exactly `i` and `−i`
  (`Q5i.mid_phi_psi_iff`), and `i` is not in `ℚ(√5)` (`Q5i.i_not_Q5`). The proof reduces to
  the doubled register: `z² = −1` forces `uv = 0` (`GQ.mul_eqv_zero`); `v = 0` leaves `u² = −1`,
  so `u = ±i` (26); `u = 0` leaves `5v² = −1`, which has no solution
  (`GQ.no_five_sq_eqv_neg_one`, by `√5` irrational and squares nonnegative);
* **`√φ` is not in `ℚ(√5)`** (`Q5.no_sqrt_phi`), and neither is a geometric mean of `1` and `φ`
  (`Q5.no_mid_one_phi`). The binary `{1, φ}` lies in `Q5`, but its radial mediator does not.
  The obstruction is the norm: `N(φ) = φψ = −1`, and a square's norm is a rational square. In
  the proof, `x² = φ` for `x = (a, b)` gives `(a² − 5b²)² = −1`, by a normalizer identity.

`ℚ(√5)` is a commutative ring up to componentwise equality (`Q5.cring`). Its laws and the ring
identities inside `SFrac.no_golden_root` and `Q5.no_sqrt_phi` are proved by the normalizer of
`NumberTheory.Ring`, as are the auxiliary identities `SFrac.sq_add_eqv`, `SFrac.sq_sub_eqv` and
`SFrac.mul_sq_sq` (not used by the theorems). The agreement of the exchanges holds in every
commutative ring up to a relation (`exchanges_agree_iff_cring`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## `√5` is irrational -/

/-- `5` is prime, by the computed decision of 22. -/
theorem prime_five : IsPrime 5 := of_toBool (decIsPrime 5) rfl

theorem mul_mul_self_comm (p k : Nat) : p * k * (p * k) = p * (p * (k * k)) :=
  (mul_assoc' p k (p * k)).trans (congrArg (p * ·) (mul_left_comm' k p k))

/-- If `n · n = p · d · d` for a prime `p`, then `n = p k` and `d · d = p · k · k`. -/
theorem prime_sq_step {p n d : Nat} (hp : IsPrime p) (h : n * n = p * (d * d)) :
    ∃ k, n = p * k ∧ d * d = p * (k * k) := by
  obtain ⟨k, hk⟩ : Divides p n := (prime_dvd_mul hp ⟨d * d, h⟩).elim id id
  refine ⟨k, hk, ?_⟩
  have e : p * (p * (k * k)) = p * (d * d) := by
    rw [← h, hk]; exact (mul_mul_self_comm p k).symm
  exact (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans Nat.zero_lt_one hp.1) e).symm

theorem no_sq_eq_prime_sq_aux {p : Nat} (hp : IsPrime p) :
    ∀ (fuel n d : Nat), d ≤ fuel → 0 < d → n * n ≠ p * (d * d)
  | 0, _, _, hd, hpos, _ => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hpos hd)
  | fuel + 1, _, d, hd, hpos, h => by
    obtain ⟨k, _, hdk⟩ := prime_sq_step hp h
    obtain ⟨j, hj, hkj⟩ := prime_sq_step hp hdk
    cases j with
    | zero => rw [hj] at hpos; exact Nat.lt_irrefl 0 hpos
    | succ j =>
      have h2 : j + 1 + 1 ≤ (j + 1) + (j + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) (j + 1)
      have h3 : (j + 1) + (j + 1) ≤ d := by
        rw [hj, ← Nat.two_mul]; exact Nat.mul_le_mul_right (j + 1) hp.1
      have hle : j + 1 + 1 ≤ fuel + 1 := Nat.le_trans (Nat.le_trans h2 h3) hd
      exact no_sq_eq_prime_sq_aux hp fuel k (j + 1) (Nat.le_of_succ_le_succ hle)
        (Nat.zero_lt_succ j) hkj

/-- For a prime `p` and positive `d`, `n · n ≠ p · d · d`. -/
theorem no_sq_eq_prime_sq {p n d : Nat} (hp : IsPrime p) (hd : 0 < d) : n * n ≠ p * (d * d) :=
  no_sq_eq_prime_sq_aux hp d n d (Nat.le_refl d) hd

/-! ## Rational identities -/

namespace SFrac

local infix:50 " ≈q " => Eqv

/-- Five. -/
def five : SFrac := ⟨zofNat 5, 1, Nat.zero_lt_one⟩

theorem five_nonneg : le zero five := Nat.zero_le _

/-- No rational squares to a prime. -/
theorem no_sq_eqv_prime {p : Nat} (hp : IsPrime p) (x : SFrac) :
    ¬ mul x x ≈q ofInt (zofNat p) := fun h => by
  obtain ⟨m, hm⟩ := exists_signed x.num
  have hsq : Isometric (zmul x.num x.num) (zofNat (m * m)) :=
    (signed_mul hm hm).elim id (fun _ => by
      rcases hm with hm | hm
      · exact isometric_trans (zmul_congr hm hm) (zofNat_mul m m)
      · exact isometric_trans (zmul_congr hm hm)
          (isometric_trans (zmul_zneg_zneg _ _) (zofNat_mul m m)))
  have h1 : Isometric (scale (zmul x.num x.num) 1) (scale (zofNat p) (x.den * x.den)) := h
  have h2 : Isometric (zofNat (m * m)) (scale (zofNat p) (x.den * x.den)) :=
    isometric_trans (isometric_symm hsq) (isometric_congr (scale_one _) (fun _ => rfl) h1)
  have e : m * m + 0 * (x.den * x.den) = 0 + p * (x.den * x.den) := h2
  rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at e
  exact no_sq_eq_prime_sq hp x.den_pos e

/-- `√5` is irrational: no rational squares to `5`. -/
theorem no_sq_eqv_five (x : SFrac) : ¬ mul x x ≈q five := no_sq_eqv_prime prime_five x

/-- `(p + q)² = (p² + q²) + (pq + pq)`. -/
theorem sq_add_eqv (p q : SFrac) :
    mul (add p q) (add p q) ≈q add (add (mul p p) (mul q q)) (add (mul p q) (mul p q)) :=
  Ring.eqv_of_check cring (Ring.env cring [p, q]) ((Ring.v 0 + Ring.v 1) * (Ring.v 0 + Ring.v 1))
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1)) rfl

/-- `(p − q)² = (p + q)² − 2(pq + pq)`. -/
theorem sq_sub_eqv (p q : SFrac) :
    mul (add p (neg q)) (add p (neg q)) ≈q
      add (mul (add p q) (add p q))
        (neg (add (add (mul p q) (mul p q)) (add (mul p q) (mul p q)))) :=
  Ring.eqv_of_check cring (Ring.env cring [p, q]) ((Ring.v 0 - Ring.v 1) * (Ring.v 0 - Ring.v 1))
    ((Ring.v 0 + Ring.v 1) * (Ring.v 0 + Ring.v 1) -
      ((Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1)))
    rfl

/-- `(a a)(b b) = (a b)(a b)`. -/
theorem mul_sq_sq (a b : SFrac) : mul (mul a a) (mul b b) ≈q mul (mul a b) (mul a b) :=
  Ring.eqv_of_check cring (Ring.env cring [a, b]) ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1))
    ((Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1)) rfl

/-- `a − b = c` iff `a = c + b`. -/
theorem add_neg_eqv_iff (a b c : SFrac) : add a (neg b) ≈q c ↔ a ≈q add c b :=
  ⟨fun h =>
    calc a ≈q add a zero := eqv_symm (add_zero a)
      _ ≈q add a (add (neg b) b) :=
          add_congr (eqv_refl a) (eqv_symm (eqv_trans (add_comm _ _) (add_neg b)))
      _ ≈q add (add a (neg b)) b := eqv_symm (add_assoc _ _ _)
      _ ≈q add c b := add_congr h (eqv_refl b),
   fun h =>
    calc add a (neg b) ≈q add (add c b) (neg b) := add_congr h (eqv_refl _)
      _ ≈q add c (add b (neg b)) := add_assoc _ _ _
      _ ≈q add c zero := add_congr (eqv_refl c) (add_neg b)
      _ ≈q c := add_zero c⟩

/-- The two exchanges agree at `x` (`1 − x = −1/x`, i.e. `x (1 − x) = −1`) iff `x² = x + 1`. -/
theorem exchanges_agree_iff (x : SFrac) :
    mul x (add one (neg x)) ≈q neg one ↔ mul x x ≈q add x one :=
  have hL : mul x (add one (neg x)) ≈q add x (neg (mul x x)) :=
    eqv_trans (mul_add _ _ _) (add_congr (mul_one x) (neg_mul_right x x))
  calc mul x (add one (neg x)) ≈q neg one
      ↔ add x (neg (mul x x)) ≈q neg one :=
        ⟨fun h => eqv_trans (eqv_symm hL) h, fun h => eqv_trans hL h⟩
    _ ↔ x ≈q add (neg one) (mul x x) := add_neg_eqv_iff _ _ _
    _ ↔ add (mul x x) (neg one) ≈q x :=
        ⟨fun h => eqv_symm (eqv_trans h (add_comm _ _)),
         fun h => eqv_trans (eqv_symm h) (add_comm _ _)⟩
    _ ↔ mul x x ≈q add x one := add_neg_eqv_iff _ _ _

/-- `φ` is irrational: no rational solves `x² = x + 1`, since `(2x − 1)² = 5` would follow. -/
theorem no_golden_root (r : SFrac) : ¬ mul r r ≈q add r one := fun h => by
  -- `(2r − 1)² = 5 + 4 (r² − (r + 1))`, a ring identity.
  have e : mul (add (add r r) (neg one)) (add (add r r) (neg one)) ≈q
      add (add (add (add (add one one) one) one) one)
        (mul (add (add (add one one) one) one) (add (mul r r) (neg (add r one)))) :=
    Ring.eqv_of_check cring (Ring.env cring [r])
      ((Ring.v 0 + Ring.v 0 - 1) * (Ring.v 0 + Ring.v 0 - 1))
      ((1 + 1 + 1 + 1 + 1) + (1 + 1 + 1 + 1) * (Ring.v 0 * Ring.v 0 - (Ring.v 0 + 1))) rfl
  have e0 : add (mul r r) (neg (add r one)) ≈q zero :=
    eqv_trans (add_congr h (eqv_refl _)) (add_neg _)
  exact no_sq_eqv_five _ (eqv_trans e (eqv_trans (add_congr (eqv_refl _)
    (eqv_trans (mul_congr (eqv_refl _) e0) (mul_zero _))) (add_zero _)))

/-- No rational is a point where the two exchanges `x ↦ 1 − x` and `x ↦ −1/x` agree. -/
theorem no_exchanges_agree (x : SFrac) : ¬ mul x (add one (neg x)) ≈q neg one := fun h =>
  no_golden_root x ((exchanges_agree_iff x).1 h)

end SFrac

/-- In every commutative ring up to a relation, the two exchanges agree at `x`
(`x (1 − x) = −1`) exactly when `x² = x + 1`. -/
theorem exchanges_agree_iff_cring {R : Type} (K : Ring.CRing R) (x : R) :
    K.eqv (K.mul x (K.add K.one (K.neg x))) (K.neg K.one) ↔
      K.eqv (K.mul x x) (K.add x K.one) := by
  have e : K.eqv (K.add (K.mul x (K.add K.one (K.neg x))) (K.neg (K.neg K.one)))
      (K.neg (K.add (K.mul x x) (K.neg (K.add x K.one)))) :=
    Ring.eqv_of_check K (Ring.env K [x]) (Ring.v 0 * (1 - Ring.v 0) - (-1))
      (-(Ring.v 0 * Ring.v 0 - (Ring.v 0 + 1))) rfl
  have sub0 : ∀ a b : R, K.eqv a b → K.eqv (K.add a (K.neg b)) K.zero := fun a b h =>
    K.trans (K.add_congr h (K.refl _)) (K.add_neg b)
  constructor
  · intro h
    exact K.eqv_of_add_neg_eqv_zero (K.trans (K.symm (K.neg_neg _))
      (K.trans (K.neg_congr (K.trans (K.symm e) (sub0 _ _ h))) K.neg_zero))
  · intro h
    exact K.eqv_of_add_neg_eqv_zero (K.trans e (K.trans (K.neg_congr (sub0 _ _ h)) K.neg_zero))

/-! ## `ℚ(√5)` as pairs -/

/-- `a + b√5`, as a pair of rationals. -/
structure Q5 where
  re : SFrac
  im : SFrac

namespace Q5

local infix:50 " ≈q " => SFrac.Eqv

/-- Componentwise equality. -/
def Eqv (z w : Q5) : Prop := z.re ≈q w.re ∧ z.im ≈q w.im

theorem eqv_def (z w : Q5) : Eqv z w = (z.re ≈q w.re ∧ z.im ≈q w.im) := rfl

theorem eqv_refl (z : Q5) : Eqv z z := ⟨SFrac.eqv_refl _, SFrac.eqv_refl _⟩
theorem eqv_symm {z w : Q5} (h : Eqv z w) : Eqv w z := ⟨SFrac.eqv_symm h.1, SFrac.eqv_symm h.2⟩
theorem eqv_trans {z w v : Q5} (h₁ : Eqv z w) (h₂ : Eqv w v) : Eqv z v :=
  ⟨SFrac.eqv_trans h₁.1 h₂.1, SFrac.eqv_trans h₁.2 h₂.2⟩

/-- A rational, with no `√5` part. -/
def ofRat (r : SFrac) : Q5 := ⟨r, SFrac.zero⟩

/-- The rationals embed faithfully. -/
theorem ofRat_eqv_iff (r s : SFrac) : Eqv (ofRat r) (ofRat s) ↔ r ≈q s :=
  ⟨fun h => h.1, fun h => ⟨h, SFrac.eqv_refl _⟩⟩

def one : Q5 := ofRat SFrac.one

/-- Sum. -/
def add (z w : Q5) : Q5 := ⟨SFrac.add z.re w.re, SFrac.add z.im w.im⟩

/-- Negation. -/
def neg (z : Q5) : Q5 := ⟨SFrac.neg z.re, SFrac.neg z.im⟩

/-- Product: `(a + b√5)(c + d√5) = (ac + 5bd) + (ad + bc)√5`. -/
def mul (z w : Q5) : Q5 :=
  ⟨SFrac.add (SFrac.mul z.re w.re) (SFrac.mul SFrac.five (SFrac.mul z.im w.im)),
   SFrac.add (SFrac.mul z.re w.im) (SFrac.mul z.im w.re)⟩

/-- `√5`. -/
def sqrt5 : Q5 := ⟨SFrac.zero, SFrac.one⟩

/-- `φ = (1 + √5) / 2`. -/
def phi : Q5 := ⟨SFrac.half, SFrac.half⟩

/-- `ψ = (1 − √5) / 2`. -/
def psi : Q5 := ⟨SFrac.half, SFrac.neg SFrac.half⟩

theorem sqrt5_sq : Eqv (mul sqrt5 sqrt5) (ofRat SFrac.five) := ⟨rfl, rfl⟩

/-! ### `ℚ(√5)` is a commutative ring

Each law is a pair of rational identities, proved by the normalizer (`Ring.eqv_of_check`), with
`5` as one more variable. -/

def zero : Q5 := ofRat SFrac.zero

section Laws

open Ring (v env eqv_of_check)

theorem add_congr {z z' w w' : Q5} (hz : Eqv z z') (hw : Eqv w w') : Eqv (add z w) (add z' w') :=
  ⟨SFrac.add_congr hz.1 hw.1, SFrac.add_congr hz.2 hw.2⟩

theorem neg_congr {z w : Q5} (h : Eqv z w) : Eqv (neg z) (neg w) :=
  ⟨SFrac.neg_congr h.1, SFrac.neg_congr h.2⟩

theorem mul_congr {z z' w w' : Q5} (hz : Eqv z z') (hw : Eqv w w') : Eqv (mul z w) (mul z' w') :=
  ⟨SFrac.add_congr (SFrac.mul_congr hz.1 hw.1)
      (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.mul_congr hz.2 hw.2)),
   SFrac.add_congr (SFrac.mul_congr hz.1 hw.2) (SFrac.mul_congr hz.2 hw.1)⟩

theorem add_assoc (z w u : Q5) : Eqv (add (add z w) u) (add z (add w u)) :=
  ⟨SFrac.add_assoc _ _ _, SFrac.add_assoc _ _ _⟩

theorem add_comm (z w : Q5) : Eqv (add z w) (add w z) :=
  ⟨SFrac.add_comm _ _, SFrac.add_comm _ _⟩

theorem add_zero (z : Q5) : Eqv (add z zero) z := ⟨SFrac.add_zero _, SFrac.add_zero _⟩

theorem add_neg (z : Q5) : Eqv (add z (neg z)) zero := ⟨SFrac.add_neg _, SFrac.add_neg _⟩

theorem mul_comm (z w : Q5) : Eqv (mul z w) (mul w z) :=
  ⟨eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, w.re, w.im, SFrac.five])
      (v 0 * v 2 + v 4 * (v 1 * v 3)) (v 2 * v 0 + v 4 * (v 3 * v 1)) rfl,
   eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, w.re, w.im, SFrac.five])
      (v 0 * v 3 + v 1 * v 2) (v 2 * v 1 + v 3 * v 0) rfl⟩

theorem mul_one (z : Q5) : Eqv (mul z one) z :=
  ⟨eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, SFrac.five]) (v 0 * 1 + v 2 * (v 1 * 0)) (v 0) rfl,
   eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, SFrac.five]) (v 0 * 0 + v 1 * 1) (v 1) rfl⟩

theorem mul_assoc (z w u : Q5) : Eqv (mul (mul z w) u) (mul z (mul w u)) :=
  ⟨eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, w.re, w.im, u.re, u.im, SFrac.five])
      ((v 0 * v 2 + v 6 * (v 1 * v 3)) * v 4 + v 6 * ((v 0 * v 3 + v 1 * v 2) * v 5))
      (v 0 * (v 2 * v 4 + v 6 * (v 3 * v 5)) + v 6 * (v 1 * (v 2 * v 5 + v 3 * v 4))) rfl,
   eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, w.re, w.im, u.re, u.im, SFrac.five])
      ((v 0 * v 2 + v 6 * (v 1 * v 3)) * v 5 + (v 0 * v 3 + v 1 * v 2) * v 4)
      (v 0 * (v 2 * v 5 + v 3 * v 4) + v 1 * (v 2 * v 4 + v 6 * (v 3 * v 5))) rfl⟩

theorem mul_add (z w u : Q5) : Eqv (mul z (add w u)) (add (mul z w) (mul z u)) :=
  ⟨eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, w.re, w.im, u.re, u.im, SFrac.five])
      (v 0 * (v 2 + v 4) + v 6 * (v 1 * (v 3 + v 5)))
      ((v 0 * v 2 + v 6 * (v 1 * v 3)) + (v 0 * v 4 + v 6 * (v 1 * v 5))) rfl,
   eqv_of_check SFrac.cring (env SFrac.cring
      [z.re, z.im, w.re, w.im, u.re, u.im, SFrac.five])
      (v 0 * (v 3 + v 5) + v 1 * (v 2 + v 4))
      ((v 0 * v 3 + v 1 * v 2) + (v 0 * v 5 + v 1 * v 4)) rfl⟩

end Laws

/-- `ℚ(√5)` as a commutative ring up to componentwise equality. -/
def cring : Ring.CRing Q5 where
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

/-- `φ + ψ = 1`. -/
theorem phi_add_psi : Eqv (add phi psi) one := ⟨rfl, rfl⟩

/-- `φ · ψ = −1`. -/
theorem phi_mul_psi : Eqv (mul phi psi) (ofRat (SFrac.neg SFrac.one)) := ⟨rfl, rfl⟩

/-- `φ² = φ + 1`. -/
theorem phi_sq : Eqv (mul phi phi) (add phi one) := ⟨rfl, rfl⟩

/-- `ψ² = ψ + 1`. -/
theorem psi_sq : Eqv (mul psi psi) (add psi one) := ⟨rfl, rfl⟩

/-- `½` is the arithmetic mean of `φ` and `ψ`. -/
theorem mid_phi_psi_half : Mid Eqv add phi psi (ofRat SFrac.half) := ⟨rfl, rfl⟩

/-- The rational part of a square, `a² + 5b²`, is nonnegative. -/
theorem re_sq_nonneg (x : Q5) : SFrac.le SFrac.zero (mul x x).re :=
  SFrac.le_trans (SFrac.sq_nonneg x.re)
    (SFrac.le_add_of_nonneg _ (SFrac.mul_nonneg SFrac.five_nonneg (SFrac.sq_nonneg x.im)))

/-- No square in `ℚ(√5)` is `−1`. -/
theorem no_sq_eqv_neg_one (x : Q5) : ¬ Eqv (mul x x) (ofRat (SFrac.neg SFrac.one)) := fun h =>
  SFrac.neg_one_not_nonneg (SFrac.le_congr (SFrac.eqv_refl _) h.1 (re_sq_nonneg x))

/-- `φ` and `ψ` have no geometric mean in `ℚ(√5)`. -/
theorem no_mid_phi_psi (m : Q5) : ¬ Mid Eqv mul phi psi m := fun h =>
  no_sq_eqv_neg_one m (eqv_trans h phi_mul_psi)

/-- `√φ` is not in `ℚ(√5)`: no element squares to `φ`. -/
theorem no_sqrt_phi (x : Q5) : ¬ Eqv (mul x x) phi := fun h => by
  -- With `p = a² + 5b²` and `s = ab + ba`: `(a² − 5b²)² = p² − 5s²`, a ring identity; and
  -- `x² = φ` makes `p = s = ½`, so `(a² − 5b²)² = ¼ − 5/4 = −1`.
  let a := x.re
  let b := x.im
  let p := SFrac.add (SFrac.mul a a) (SFrac.mul SFrac.five (SFrac.mul b b))
  let s := SFrac.add (SFrac.mul a b) (SFrac.mul b a)
  let d := SFrac.add (SFrac.mul a a) (SFrac.neg (SFrac.mul SFrac.five (SFrac.mul b b)))
  have e : SFrac.mul d d ≈q
      SFrac.add (SFrac.mul p p) (SFrac.neg (SFrac.mul SFrac.five (SFrac.mul s s))) :=
    Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [a, b, SFrac.five])
      ((Ring.v 0 * Ring.v 0 - Ring.v 2 * (Ring.v 1 * Ring.v 1)) *
        (Ring.v 0 * Ring.v 0 - Ring.v 2 * (Ring.v 1 * Ring.v 1)))
      ((Ring.v 0 * Ring.v 0 + Ring.v 2 * (Ring.v 1 * Ring.v 1)) *
          (Ring.v 0 * Ring.v 0 + Ring.v 2 * (Ring.v 1 * Ring.v 1)) -
        Ring.v 2 * ((Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0) *
          (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0))) rfl
  have hp : p ≈q SFrac.half := h.1
  have hs : s ≈q SFrac.half := h.2
  exact SFrac.no_sqrt_neg_one d (SFrac.eqv_trans e (SFrac.eqv_trans
    (SFrac.add_congr (SFrac.mul_congr hp hp)
      (SFrac.neg_congr (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.mul_congr hs hs))))
    (rfl : SFrac.add (SFrac.mul SFrac.half SFrac.half)
        (SFrac.neg (SFrac.mul SFrac.five (SFrac.mul SFrac.half SFrac.half))) ≈q
      SFrac.neg SFrac.one)))

/-- `1` and `φ` have no geometric mean in `ℚ(√5)`. -/
theorem no_mid_one_phi (m : Q5) : ¬ Mid Eqv mul one phi m := fun h =>
  no_sqrt_phi m (eqv_trans h ⟨rfl, rfl⟩)

/-- The isometric exchange `x ↦ 1 − x` (fixing `½`) swaps `φ` and `ψ`. -/
theorem one_sub_phi : Eqv (add one (neg phi)) psi := ⟨rfl, rfl⟩

theorem one_sub_psi : Eqv (add one (neg psi)) phi := ⟨rfl, rfl⟩

/-- The radial exchange `x ↦ −1/x` (fixing `±i`) swaps `φ` and `ψ`: `φ (1 − φ) = −1`. -/
theorem phi_mul_one_sub_phi : Eqv (mul phi (add one (neg phi))) (ofRat (SFrac.neg SFrac.one)) :=
  ⟨rfl, rfl⟩

end Q5

/-! ## Gaussian-rational facts -/

namespace SFrac

local infix:50 " ≈q " => Eqv

/-- Equality of rationals is decidable. -/
def decEqv (p q : SFrac) : Decidable (p ≈q q) := Nat.decEq _ _

theorem five_ne_zero : ¬ five ≈q zero := fun h => Nat.noConfusion h

end SFrac

namespace GQ

/-- Equality of Gaussian rationals is decidable. -/
def decEqv (z w : GQ) : Decidable (Eqv z w) :=
  match SFrac.decEqv z.re w.re, SFrac.decEqv z.im w.im with
  | isTrue h₁, isTrue h₂ => isTrue ⟨h₁, h₂⟩
  | isFalse h₁, _ => isFalse fun h => h₁ h.1
  | _, isFalse h₂ => isFalse fun h => h₂ h.2

theorem zero_mul (z : GQ) : Eqv (mul zero z) zero :=
  ⟨SFrac.eqv_trans (SFrac.add_congr (SFrac.zero_mul _)
      (SFrac.eqv_trans (SFrac.neg_congr (SFrac.zero_mul _)) SFrac.neg_zero)) (SFrac.add_zero _),
   SFrac.eqv_trans (SFrac.add_congr (SFrac.zero_mul _) (SFrac.zero_mul _)) (SFrac.add_zero _)⟩

theorem mul_zero (z : GQ) : Eqv (mul z zero) zero := eqv_trans (mul_comm _ _) (zero_mul _)

theorem zero_add (z : GQ) : Eqv (add zero z) z := eqv_trans (add_comm _ _) (add_zero _)

theorem neg_zero : Eqv (neg zero) zero := ⟨SFrac.neg_zero, SFrac.neg_zero⟩

/-- `x + x = 0` only for `x = 0`. -/
theorem add_self_eqv_zero {x : GQ} (h : Eqv (add x x) zero) : Eqv x zero :=
  ⟨SFrac.add_self_eqv_zero h.1, SFrac.add_self_eqv_zero h.2⟩

/-- A product of Gaussian rationals is zero only if a factor is. -/
theorem mul_eqv_zero {u v : GQ} (h : Eqv (mul u v) zero) : Eqv u zero ∨ Eqv v zero :=
  match decEqv u zero with
  | isTrue hu => Or.inl hu
  | isFalse hu =>
    let ⟨w, hw⟩ := exists_mul_inv u hu
    Or.inr
      (eqv_trans (eqv_symm (mul_one v))
        (eqv_trans (mul_congr (eqv_refl v) (eqv_symm hw))
          (eqv_trans (eqv_symm (mul_assoc v u w))
            (eqv_trans (mul_congr (mul_comm v u) (eqv_refl w))
              (eqv_trans (mul_congr h (eqv_refl w)) (zero_mul w))))))

/-- `5 v² = −1` has no Gaussian-rational solution. -/
theorem no_five_sq_eqv_neg_one (v : GQ) :
    ¬ Eqv (mul (ofRat SFrac.five) (mul v v)) (ofRat (SFrac.neg SFrac.one)) := fun h => by
  let c := v.re
  let d := v.im
  let wr := SFrac.add (SFrac.mul c c) (SFrac.neg (SFrac.mul d d))
  let wi := SFrac.add (SFrac.mul c d) (SFrac.mul d c)
  have h1 : SFrac.Eqv (SFrac.mul SFrac.five wr) (SFrac.neg SFrac.one) :=
    SFrac.eqv_trans (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (SFrac.neg_congr (SFrac.zero_mul _)) SFrac.neg_zero)) (SFrac.add_zero _)))
      h.1
  have h2 : SFrac.Eqv (SFrac.mul SFrac.five wi) SFrac.zero :=
    SFrac.eqv_trans (SFrac.eqv_symm (SFrac.eqv_trans
      (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.zero_mul _)) (SFrac.add_zero _))) h.2
  have hcd : SFrac.Eqv (SFrac.mul c d) SFrac.zero := by
    rcases SFrac.mul_eqv_zero h2 with h5 | hw
    · exact absurd h5 SFrac.five_ne_zero
    · exact SFrac.add_self_eqv_zero
        (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.mul_comm _ _)) hw)
  rcases SFrac.mul_eqv_zero hcd with hc | hd
  · -- `c = 0`: then `5 d² = 1`, so `(5d)² = 5`.
    have hwr : SFrac.Eqv wr (SFrac.neg (SFrac.mul d d)) :=
      SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_trans (SFrac.mul_congr hc hc)
        (SFrac.zero_mul _)) (SFrac.eqv_refl _)) (SFrac.zero_add _)
    have h5dd : SFrac.Eqv (SFrac.mul SFrac.five (SFrac.mul d d)) SFrac.one :=
      SFrac.eqv_trans (SFrac.eqv_symm (SFrac.neg_neg _))
        (SFrac.eqv_trans (SFrac.neg_congr (SFrac.eqv_trans (SFrac.eqv_symm
          (SFrac.neg_mul_right _ _)) (SFrac.eqv_trans
            (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.eqv_symm hwr)) h1)))
          (SFrac.neg_neg _))
    exact SFrac.no_sq_eqv_five (SFrac.mul SFrac.five d)
      (SFrac.eqv_trans (SFrac.mul_assoc _ _ _)
        (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.mul_left_comm _ _ _))
          (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _) h5dd) (SFrac.mul_one _))))
  · -- `d = 0`: then `5 c² = −1`, but `5 c² ≥ 0`.
    have hwr : SFrac.Eqv wr (SFrac.mul c c) :=
      SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.eqv_trans
        (SFrac.neg_congr (SFrac.eqv_trans (SFrac.mul_congr hd hd) (SFrac.zero_mul _)))
        SFrac.neg_zero)) (SFrac.add_zero _)
    exact SFrac.neg_one_not_nonneg (SFrac.le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.eqv_symm hwr)) h1)
      (SFrac.mul_nonneg SFrac.five_nonneg (SFrac.sq_nonneg c)))

end GQ

/-! ## A square root of negation that is not a multiplication -/

namespace GQ

local infix:50 " ≈q " => SFrac.Eqv

theorem two_mul_half (x : SFrac) : SFrac.mul SFrac.two (SFrac.mul SFrac.half x) ≈q x :=
  SFrac.eqv_trans (SFrac.eqv_symm (SFrac.mul_assoc _ _ _))
    (SFrac.eqv_trans (SFrac.mul_congr (rfl : SFrac.mul SFrac.two SFrac.half ≈q SFrac.one)
      (SFrac.eqv_refl x)) (SFrac.one_mul x))

theorem half_mul_two (x : SFrac) : SFrac.mul SFrac.half (SFrac.mul SFrac.two x) ≈q x :=
  SFrac.eqv_trans (SFrac.eqv_symm (SFrac.mul_assoc _ _ _))
    (SFrac.eqv_trans (SFrac.mul_congr (rfl : SFrac.mul SFrac.half SFrac.two ≈q SFrac.one)
      (SFrac.eqv_refl x)) (SFrac.one_mul x))

/-- A stretched quarter turn: `(a, b) ↦ (−2b, a/2)`. -/
def stretchRotate (z : GQ) : GQ := ⟨SFrac.neg (SFrac.mul SFrac.two z.im), SFrac.mul SFrac.half z.re⟩

/-- The stretched quarter turn is a square root of negation. -/
theorem opMediator_stretchRotate : OpMediator Eqv neg stretchRotate :=
  ⟨fun h => ⟨SFrac.neg_congr (SFrac.mul_congr (SFrac.eqv_refl _) h.2),
      SFrac.mul_congr (SFrac.eqv_refl _) h.1⟩,
   fun z => ⟨SFrac.neg_congr (two_mul_half z.re),
     SFrac.eqv_trans (SFrac.neg_mul_right _ _) (SFrac.neg_congr (half_mul_two z.im))⟩⟩

/-- The stretched quarter turn is not multiplication by any Gaussian rational: so the square
roots of negation are not only the two multiplications `±i` (`opMediator_mul_iff`). -/
theorem stretchRotate_not_mul (w : GQ) : ¬ ∀ z, Eqv (stretchRotate z) (mul w z) := fun hw =>
  have hop : OpMediator Eqv neg (mul w) :=
    ⟨fun h => mul_congr_right w h, fun z =>
      eqv_trans (eqv_symm (eqv_trans (hw (stretchRotate z)) (mul_congr_right w (hw z))))
        (opMediator_stretchRotate.2 z)⟩
  ((opMediator_mul_iff w).1 hop).elim
    (fun h => Bool.noConfusion ((toBool_of (SFrac.decEqv _ _)
      (eqv_trans (hw one) (mul_congr h (eqv_refl _))).2).symm.trans
      (rfl : toBool (SFrac.decEqv (stretchRotate one).im (mul i one).im) = false)))
    (fun h => Bool.noConfusion ((toBool_of (SFrac.decEqv _ _)
      (eqv_trans (hw one) (mul_congr h (eqv_refl _))).2).symm.trans
      (rfl : toBool (SFrac.decEqv (stretchRotate one).im (mul (neg i) one).im) = false)))

end GQ

/-! ## `ℚ(√5, i)`: the geometric means of `φ` and `ψ` are exactly `±i` -/

/-- `u + v√5` with `u, v` Gaussian rationals: `ℚ(√5, i)` as pairs. -/
structure Q5i where
  u : GQ
  v : GQ

namespace Q5i

/-- Componentwise equality. -/
def Eqv (z w : Q5i) : Prop := GQ.Eqv z.u w.u ∧ GQ.Eqv z.v w.v

theorem eqv_def (z w : Q5i) : Eqv z w = (GQ.Eqv z.u w.u ∧ GQ.Eqv z.v w.v) := rfl

theorem eqv_refl (z : Q5i) : Eqv z z := ⟨GQ.eqv_refl _, GQ.eqv_refl _⟩
theorem eqv_symm {z w : Q5i} (h : Eqv z w) : Eqv w z := ⟨GQ.eqv_symm h.1, GQ.eqv_symm h.2⟩
theorem eqv_trans {z w v : Q5i} (h₁ : Eqv z w) (h₂ : Eqv w v) : Eqv z v :=
  ⟨GQ.eqv_trans h₁.1 h₂.1, GQ.eqv_trans h₁.2 h₂.2⟩

/-- An element `a + b√5` of `ℚ(√5)`, on the line. -/
def ofQ5 (x : Q5) : Q5i := ⟨GQ.ofRat x.re, GQ.ofRat x.im⟩

/-- `ℚ(√5)` embeds faithfully. -/
theorem ofQ5_eqv_iff (x y : Q5) : Eqv (ofQ5 x) (ofQ5 y) ↔ Q5.Eqv x y :=
  ⟨fun h => ⟨(GQ.ofRat_eqv_iff _ _).1 h.1, (GQ.ofRat_eqv_iff _ _).1 h.2⟩,
   fun h => ⟨(GQ.ofRat_eqv_iff _ _).2 h.1, (GQ.ofRat_eqv_iff _ _).2 h.2⟩⟩

/-- Negation. -/
def neg (z : Q5i) : Q5i := ⟨GQ.neg z.u, GQ.neg z.v⟩

/-- Product: `(u + v√5)(u' + v'√5) = (uu' + 5vv') + (uv' + vu')√5`. -/
def mul (z w : Q5i) : Q5i :=
  ⟨GQ.add (GQ.mul z.u w.u) (GQ.mul (GQ.ofRat SFrac.five) (GQ.mul z.v w.v)),
   GQ.add (GQ.mul z.u w.v) (GQ.mul z.v w.u)⟩

theorem mul_congr {z z' w w' : Q5i} (hz : Eqv z z') (hw : Eqv w w') :
    Eqv (mul z w) (mul z' w') :=
  ⟨GQ.add_congr (GQ.mul_congr hz.1 hw.1)
      (GQ.mul_congr (GQ.eqv_refl _) (GQ.mul_congr hz.2 hw.2)),
   GQ.add_congr (GQ.mul_congr hz.1 hw.2) (GQ.mul_congr hz.2 hw.1)⟩

/-- The imaginary unit. -/
def i : Q5i := ⟨GQ.i, GQ.zero⟩

/-- `i · i = −1`. -/
theorem i_mul_i : Eqv (mul i i) (ofQ5 (Q5.ofRat (SFrac.neg SFrac.one))) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- `i` is off the line: it is not in `ℚ(√5)`. -/
theorem i_not_Q5 (x : Q5) : ¬ Eqv i (ofQ5 x) := fun h => GQ.i_not_rat x.re h.1

/-- `i` is a geometric mean of `φ` and `ψ`. -/
theorem mid_phi_psi_i : Mid Eqv mul (ofQ5 Q5.phi) (ofQ5 Q5.psi) i :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- So is `−i`. -/
theorem mid_phi_psi_neg_i : Mid Eqv mul (ofQ5 Q5.phi) (ofQ5 Q5.psi) (neg i) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The geometric means of `φ` and `ψ` in `ℚ(√5, i)` are exactly `i` and `−i`. -/
theorem mid_phi_psi_iff (z : Q5i) :
    Mid Eqv mul (ofQ5 Q5.phi) (ofQ5 Q5.psi) z ↔ Eqv z i ∨ Eqv z (neg i) := by
  constructor
  · intro h
    have ht : Eqv (mul (ofQ5 Q5.phi) (ofQ5 Q5.psi))
        ⟨GQ.ofRat (SFrac.neg SFrac.one), GQ.zero⟩ := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    have h' := eqv_trans h ht
    have hre : GQ.Eqv (GQ.add (GQ.mul z.u z.u) (GQ.mul (GQ.ofRat SFrac.five) (GQ.mul z.v z.v)))
        (GQ.ofRat (SFrac.neg SFrac.one)) := h'.1
    have him : GQ.Eqv (GQ.add (GQ.mul z.u z.v) (GQ.mul z.v z.u)) GQ.zero := h'.2
    have huv : GQ.Eqv (GQ.mul z.u z.v) GQ.zero :=
      GQ.add_self_eqv_zero (GQ.eqv_trans (GQ.add_congr (GQ.eqv_refl _) (GQ.mul_comm _ _)) him)
    rcases GQ.mul_eqv_zero huv with hu | hv
    · exfalso
      exact GQ.no_five_sq_eqv_neg_one z.v (GQ.eqv_trans (GQ.eqv_symm (GQ.eqv_trans
        (GQ.add_congr (GQ.eqv_trans (GQ.mul_congr hu hu) (GQ.zero_mul _)) (GQ.eqv_refl _))
        (GQ.zero_add _))) hre)
    · have huu : GQ.Eqv (GQ.mul z.u z.u) (GQ.ofRat (SFrac.neg SFrac.one)) :=
        GQ.eqv_trans (GQ.eqv_symm (GQ.eqv_trans (GQ.add_congr (GQ.eqv_refl _)
          (GQ.eqv_trans (GQ.mul_congr (GQ.eqv_refl _)
            (GQ.eqv_trans (GQ.mul_congr hv hv) (GQ.zero_mul _))) (GQ.mul_zero _)))
          (GQ.add_zero _))) hre
      rcases (GQ.sq_eqv_neg_one_iff z.u).1 huu with hi | hni
      · exact Or.inl ⟨hi, hv⟩
      · exact Or.inr ⟨hni, GQ.eqv_trans hv (GQ.eqv_symm GQ.neg_zero)⟩
  · rintro (h | h)
    · exact eqv_trans (mul_congr h h) mid_phi_psi_i
    · exact eqv_trans (mul_congr h h) mid_phi_psi_neg_i

end Q5i

end NumberTheory
