import NumberTheory.«20_TheDegreeSpectrumOfSelfRelationAreTheIntegers»

/-!
# 21 — The ratios of the covers of self-relation are the fractionals

* **Finite cancellation.** For covers, `A × Seg c ≅ B × Seg c` with `0 < c` gives `A ≅ B`
  (`cancel_cover`); `c = 0` must be excluded (`not_cancel_seg_zero`).
* **`Radial` is an equivalence on nonzero weights.** It is reflexive and symmetric on all weights
  (`radial_refl`, `radial_symm`) and transitive through any nonzero weight (`radial_trans`). It is
  not transitive through the zero weight (`not_radial_trans_zero`), which lies on every ray.
* **The fractionals.** `Frac` is a pair of naturals with positive denominator, and `Frac.Eqv` is
  `Radial` on the corresponding weights. It is an equivalence (`Frac.eqv_refl`, `Frac.eqv_symm`,
  `Frac.eqv_trans`). Addition and multiplication respect it (`Frac.add_congr`,
  `Frac.mul_congr`), the naturals embed faithfully and additively and multiplicatively
  (`Frac.ofNat_eqv_iff`, `Frac.ofNat_add`, `Frac.ofNat_mul`), and every nonzero fraction has an
  inverse (`Frac.mul_inv`). This is the setoid of nonnegative rationals.
* **The exchange is the reciprocal.** The inverse of a fraction is the exchange of its weight
  (`Frac.inv_toWeight`), and a fraction is fixed by it iff it is `1` (`Frac.eqv_inv_iff`).
* **Ratios of covers.** Two fractions are equal iff the cross-readings of their covers are
  isomorphic (`Frac.eqv_iff_iso_cross`).
* Nonzero weights with zero posterior form a single class (`radial_post_zero`), so nonzero
  weights up to `Radial` are the nonnegative fractionals together with one point at infinity.

**The full rationals** (`SFrac`): an integer numerator over a positive natural denominator,
equal when cross-multiplication gives equal integers. Up to this equality they satisfy every
axiom of an ordered field: the operations respect equality; `+` and `·` are associative and
commutative, `·` distributes over `+`, `0` and `1` are identities with `0 ≠ 1`, every element
has a negative and every nonzero element an inverse (`SFrac.add_assoc`, `SFrac.mul_assoc`,
`SFrac.mul_add`, `SFrac.add_zero`, `SFrac.mul_one`, `SFrac.zero_ne_one`, `SFrac.add_neg`,
`SFrac.exists_mul_inv`); `SFrac.le` is a total order respecting equality, compatible with
addition, with products of nonnegatives nonnegative (`SFrac.le_trans`, `SFrac.le_antisymm`,
`SFrac.le_total`, `SFrac.le_congr`, `SFrac.add_le_add_right`, `SFrac.mul_nonneg`). The exchange
acts as negation, fixing only `0`, and reverses the order (`SFrac.neg_fixed_iff`,
`SFrac.neg_le_neg`).

Quotients are not used: `Quot.sound` would be needed to prove equalities in them. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Finite cancellation -/

/-- Cancellation for segments. -/
theorem cancel_seg {a b c : Nat} (hc : 0 < c)
    (h : Nonempty (Iso (Seg a × Seg c) (Seg b × Seg c))) : Nonempty (Iso (Seg a) (Seg b)) :=
  (nonempty_iso_seg_iff a b).2
    (Nat.eq_of_mul_eq_mul_right hc ((nonempty_iso_prod_seg_iff a c b c).1 h))

/-- Finite cancellation: for covers, a nonzero common factor cancels. -/
theorem cancel_cover {A : Type u} {B : Type v} {c : Nat} (hA : IsCover A) (hB : IsCover B) (hc : 0 < c)
    (h : Nonempty (Iso (A × Seg c) (B × Seg c))) : Nonempty (Iso A B) :=
  let ⟨m, hm⟩ := hA
  let ⟨n, hn⟩ := hB
  hm.elim fun i => hn.elim fun j => h.elim fun k =>
    let iA : Iso A (Seg m) := i.trans (countIsoSeg m)
    let iB : Iso B (Seg n) := j.trans (countIsoSeg n)
    (cancel_seg hc ⟨((Iso.prodCongr iA (Iso.refl _)).symm.trans k).trans
        (Iso.prodCongr iB (Iso.refl _))⟩).elim
      fun l => ⟨(iA.trans l).trans iB.symm⟩

/-- A zero factor cannot be cancelled. -/
theorem not_cancel_seg_zero :
    Nonempty (Iso (Seg 1 × Seg 0) (Seg 2 × Seg 0)) ∧ ¬ Nonempty (Iso (Seg 1) (Seg 2)) :=
  ⟨⟨Iso.ofEmpty (fun p => seg_zero_imp_false p.2) (fun p => seg_zero_imp_false p.2)⟩,
   fun h => Nat.ne_of_lt (Nat.lt_succ_self 1) ((nonempty_iso_seg_iff 1 2).1 h)⟩

/-! ## `Radial` is an equivalence on nonzero weights -/

theorem radial_refl (w : Weight) : Radial w w := Nat.mul_comm _ _

theorem radial_symm {w v : Weight} (h : Radial w v) : Radial v w :=
  (Nat.mul_comm (v false) (w true)).trans (h.symm.trans (Nat.mul_comm (w false) (v true)))

/-- Transitivity through any nonzero weight. -/
theorem radial_trans {w v u : Weight} (h₁ : Radial w v) (h₂ : Radial v u)
    (hv : 0 < v false ∨ 0 < v true) : Radial w u := by
  have e₁ : w false * v true = w true * v false := h₁
  have e₂ : v false * u true = v true * u false := h₂
  show w false * u true = w true * u false
  cases Nat.eq_zero_or_pos (v true) with
  | inl h0 =>
    have hv0 : 0 < v false := hv.elim id fun h => absurd (h0 ▸ h) (Nat.lt_irrefl 0)
    have hb : w true = 0 := eq_zero_of_mul_eq_zero_right hv0
      (e₁.symm.trans ((congrArg (w false * ·) h0).trans (Nat.mul_zero _)))
    have hf : u true = 0 := eq_zero_of_mul_eq_zero_left hv0
      (e₂.trans ((congrArg (· * u false) h0).trans (Nat.zero_mul _)))
    exact (congrArg (w false * ·) hf).trans ((Nat.mul_zero _).trans
      ((Nat.zero_mul _).symm.trans (congrArg (· * u false) hb.symm)))
  | inr hd =>
    apply Nat.eq_of_mul_eq_mul_right hd
    calc w false * u true * v true
        = w false * (u true * v true) := mul_assoc' _ _ _
      _ = w false * (v true * u true) := congrArg (w false * ·) (Nat.mul_comm _ _)
      _ = w false * v true * u true := (mul_assoc' _ _ _).symm
      _ = w true * v false * u true := congrArg (· * u true) e₁
      _ = w true * (v false * u true) := mul_assoc' _ _ _
      _ = w true * (v true * u false) := congrArg (w true * ·) e₂
      _ = w true * (u false * v true) := congrArg (w true * ·) (Nat.mul_comm _ _)
      _ = w true * u false * v true := (mul_assoc' _ _ _).symm

/-- Weight `1` on the prior end only. -/
def wPrior : Weight
  | false => 1
  | true => 0

/-- Weight `1` on the posterior end only. -/
def wPost : Weight
  | false => 0
  | true => 1

/-- Transitivity fails through the zero weight. -/
theorem not_radial_trans_zero :
    Radial wPrior zeroW ∧ Radial zeroW wPost ∧ ¬ Radial wPrior wPost :=
  ⟨rfl, radial_zero wPost, fun h => Nat.noConfusion (h : 1 * 1 = 0 * 0)⟩

/-- Nonzero weights with zero posterior form a single class: the point at infinity. -/
theorem radial_post_zero {w v : Weight} (hw : w true = 0) (hv : v true = 0) : Radial w v :=
  show w false * v true = w true * v false from
    (congrArg (w false * ·) hv).trans ((Nat.mul_zero _).trans
      ((Nat.zero_mul _).symm.trans (congrArg (· * v false) hw.symm)))

/-- The radial view is invariant under scaling by a positive factor. -/
theorem radial_scale_iff {k : Nat} (hk : 0 < k) (w v : Weight) :
    Radial (fun b => k * w b) (fun b => k * v b) ↔ Radial w v := by
  show k * w false * (k * v true) = k * w true * (k * v false) ↔
    w false * v true = w true * v false
  rw [mul_mul_mul_comm' k (w false) k (v true), mul_mul_mul_comm' k (w true) k (v false)]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hk), fun h => congrArg (k * k * ·) h⟩

/-- Among weights with a positive prior, the fixed weights form a closed class: anything
radially related to a fixed one is fixed. -/
theorem radial_fixed_closed {w v : Weight} (hw : Radial w (xch w)) (hpos : 0 < w false)
    (h : Radial w v) : Radial v (xch v) := by
  have e := (radial_fixed_iff w).1 hw
  have h' : w false * v true = w true * v false := h
  rw [← e] at h'
  exact (radial_fixed_iff v).2 (Nat.eq_of_mul_eq_mul_left hpos h').symm

/-- The class at infinity is closed: a weight radially related to one with positive prior and
zero posterior also has zero posterior. -/
theorem radial_post_zero_closed {w v : Weight} (h : Radial w v) (hw : w true = 0)
    (hpos : 0 < w false) : v true = 0 := by
  have h' : w false * v true = w true * v false := h
  rw [hw, Nat.zero_mul] at h'
  exact eq_zero_of_mul_eq_zero_left hpos h'

/-! ## The fractionals -/

/-- A fraction: a pair of naturals with positive denominator. -/
structure Frac where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace Frac

/-- The weight of a fraction: numerator on the prior end, denominator on the posterior end. -/
def toWeight (p : Frac) : Weight
  | false => p.num
  | true => p.den

/-- Equality of fractions: `Radial` on their weights. -/
def Eqv (p q : Frac) : Prop := Radial p.toWeight q.toWeight

/-- `Eqv p q` is cross-multiplication. -/
theorem eqv_iff (p q : Frac) : Eqv p q ↔ p.num * q.den = p.den * q.num := Iff.rfl

theorem eqv_refl (p : Frac) : Eqv p p := radial_refl _

theorem eqv_symm {p q : Frac} (h : Eqv p q) : Eqv q p := radial_symm h

theorem eqv_trans {p q r : Frac} (h₁ : Eqv p q) (h₂ : Eqv q r) : Eqv p r :=
  radial_trans h₁ h₂ (Or.inr q.den_pos)

/-- The natural `n` as the fraction `n / 1`. -/
def ofNat (n : Nat) : Frac := ⟨n, 1, Nat.zero_lt_one⟩

/-- Sum of fractions. -/
def add (p q : Frac) : Frac :=
  ⟨p.num * q.den + p.den * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

/-- Product of fractions. -/
def mul (p q : Frac) : Frac :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

/-- The inverse of a fraction with positive numerator. -/
def inv (p : Frac) (h : 0 < p.num) : Frac := ⟨p.den, p.num, h⟩

/-- Multiplication respects equality of fractions. -/
theorem mul_congr {p p' q q' : Frac} (hp : Eqv p p') (hq : Eqv q q') :
    Eqv (mul p q) (mul p' q') := by
  have e₁ : p.num * p'.den = p.den * p'.num := hp
  have e₂ : q.num * q'.den = q.den * q'.num := hq
  show p.num * q.num * (p'.den * q'.den) = p.den * q.den * (p'.num * q'.num)
  calc p.num * q.num * (p'.den * q'.den)
      = p.num * p'.den * (q.num * q'.den) := mul_mul_mul_comm' _ _ _ _
    _ = p.den * p'.num * (q.den * q'.num) := by rw [e₁, e₂]
    _ = p.den * q.den * (p'.num * q'.num) := mul_mul_mul_comm' _ _ _ _

/-- Addition respects equality of fractions. -/
theorem add_congr {p p' q q' : Frac} (hp : Eqv p p') (hq : Eqv q q') :
    Eqv (add p q) (add p' q') := by
  have e₁ : p.num * p'.den = p.den * p'.num := hp
  have e₂ : q.num * q'.den = q.den * q'.num := hq
  show (p.num * q.den + p.den * q.num) * (p'.den * q'.den) =
    p.den * q.den * (p'.num * q'.den + p'.den * q'.num)
  have l : p.num * q.den * (p'.den * q'.den) = p.den * q.den * (p'.num * q'.den) :=
    calc p.num * q.den * (p'.den * q'.den)
        = p.num * p'.den * (q.den * q'.den) := mul_mul_mul_comm' _ _ _ _
      _ = p.den * p'.num * (q.den * q'.den) := by rw [e₁]
      _ = p.den * q.den * (p'.num * q'.den) := mul_mul_mul_comm' _ _ _ _
  have r : p.den * q.num * (p'.den * q'.den) = p.den * q.den * (p'.den * q'.num) :=
    calc p.den * q.num * (p'.den * q'.den)
        = p.den * p'.den * (q.num * q'.den) := mul_mul_mul_comm' _ _ _ _
      _ = p.den * p'.den * (q.den * q'.num) := by rw [e₂]
      _ = p.den * q.den * (p'.den * q'.num) := mul_mul_mul_comm' _ _ _ _
  rw [add_mul', l, r, ← Nat.mul_add]

/-- The naturals embed faithfully. -/
theorem ofNat_eqv_iff (m n : Nat) : Eqv (ofNat m) (ofNat n) ↔ m = n :=
  ⟨fun h => (Nat.mul_one m).symm.trans (h.trans (Nat.one_mul n)),
   fun e => (Nat.mul_one m).trans (e.trans (Nat.one_mul n).symm)⟩

/-- The embedding of the naturals respects addition. -/
theorem ofNat_add (m n : Nat) : Eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by
  show (m * 1 + 1 * n) * 1 = 1 * 1 * (m + n)
  rw [Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.mul_one, Nat.one_mul]

/-- The embedding of the naturals respects multiplication. -/
theorem ofNat_mul (m n : Nat) : Eqv (mul (ofNat m) (ofNat n)) (ofNat (m * n)) := by
  show m * n * 1 = 1 * 1 * (m * n)
  rw [Nat.mul_one, Nat.mul_one, Nat.one_mul]

/-- Every nonzero fraction has an inverse. -/
theorem mul_inv (p : Frac) (h : 0 < p.num) : Eqv (mul p (inv p h)) (ofNat 1) :=
  show p.num * p.den * 1 = p.den * p.num * 1 from congrArg (· * 1) (Nat.mul_comm _ _)

/-- The inverse is the exchange of the weight. -/
theorem inv_toWeight (p : Frac) (h : 0 < p.num) :
    ∀ b, (inv p h).toWeight b = xch p.toWeight b
  | false => rfl
  | true => rfl

/-- A fraction is fixed by the exchange (its inverse) iff it is `1`. -/
theorem eqv_inv_iff (p : Frac) (h : 0 < p.num) : Eqv p (inv p h) ↔ p.num = p.den :=
  ⟨mul_self_inj', fun e => congrArg (fun n => n * n) e⟩

/-- Two fractions are equal iff the cross-readings of their covers are isomorphic. -/
theorem eqv_iff_iso_cross (p q : Frac) :
    Eqv p q ↔ Nonempty (Iso (count p.num × count q.den) (count p.den × count q.num)) :=
  radial_iff_iso_cross_count p.toWeight q.toWeight

end Frac

/-! ## The full rationals: signed fractions -/

/-- `w` scaled by `k` on both ends. -/
def scale (w : Weight) (k : Nat) : Weight := mkW (w false * k) (w true * k)

/-- Scaling respects `Isometric`. -/
theorem isometric_scale {w v : Weight} (h : Isometric w v) (k : Nat) :
    Isometric (scale w k) (scale v k) :=
  show w false * k + v true * k = w true * k + v false * k from
    (add_mul' _ _ _).symm.trans ((congrArg (· * k) h).trans (add_mul' _ _ _))

/-- A positive scaling cancels inside `Isometric`. -/
theorem isometric_of_scale {w v : Weight} {k : Nat} (hk : 0 < k)
    (h : Isometric (scale w k) (scale v k)) : Isometric w v :=
  Nat.eq_of_mul_eq_mul_right hk ((add_mul' _ _ _).trans (h.trans (add_mul' _ _ _).symm))

theorem scale_one (w : Weight) : ∀ b, scale w 1 b = w b
  | false => Nat.mul_one _
  | true => Nat.mul_one _

theorem scale_scale_comm (w : Weight) (k m : Nat) : ∀ b, scale (scale w k) m b = scale (scale w m) k b
  | false => mul_right_comm' _ _ _
  | true => mul_right_comm' _ _ _

theorem scale_zneg (w : Weight) (k : Nat) : ∀ b, zneg (scale w k) b = scale (zneg w) k b
  | false => rfl
  | true => rfl

theorem scale_zmul (w v : Weight) (k m : Nat) :
    ∀ b, zmul (scale w k) (scale v m) b = scale (zmul w v) (k * m) b
  | false => by
    show w false * k * (v false * m) + w true * k * (v true * m) =
      (w false * v false + w true * v true) * (k * m)
    rw [add_mul', mul_mul_mul_comm' (w false), mul_mul_mul_comm' (w true)]
  | true => by
    show w false * k * (v true * m) + w true * k * (v false * m) =
      (w false * v true + w true * v false) * (k * m)
    rw [add_mul', mul_mul_mul_comm' (w false), mul_mul_mul_comm' (w true)]

theorem scale_zeroW (k : Nat) : ∀ b, scale zeroW k b = zeroW b
  | false => Nat.zero_mul k
  | true => Nat.zero_mul k

theorem scale_zofNat_zero (k : Nat) : ∀ b, scale (zofNat 0) k b = zeroW b
  | false => Nat.zero_mul k
  | true => Nat.zero_mul k

theorem add_comm_key (A B k m : Nat) : (A + B) * (k * m) = (B + A) * (m * k) :=
  (congrArg (· * (k * m)) (Nat.add_comm A B)).trans (congrArg ((B + A) * ·) (Nat.mul_comm k m))

theorem zmul_zneg_zneg (w v : Weight) : Isometric (zmul (zneg w) (zneg v)) (zmul w v) :=
  isometric_of_eq (Nat.add_comm _ _) (Nat.add_comm _ _)

theorem scale_congr_pt {w w' : Weight} (h : ∀ b, w b = w' b) (k : Nat) :
    ∀ b, scale w k b = scale w' k b
  | false => congrArg (· * k) (h false)
  | true => congrArg (· * k) (h true)

theorem rot3 (x a b c : Nat) : x * a * b * c = x * c * a * b :=
  (mul_right_comm' (x * a) b c).trans (congrArg (· * b) (mul_right_comm' x a c))

theorem scale_rot (w : Weight) (a b c : Nat) :
    ∀ t, scale (scale (scale w a) b) c t = scale (scale (scale w c) a) b t
  | false => rot3 _ _ _ _
  | true => rot3 _ _ _ _

/-- Scaling preserves the order. -/
theorem zle_scale {w v : Weight} (h : zle w v) (k : Nat) : zle (scale w k) (scale v k) := by
  show w false * k + v true * k ≤ v false * k + w true * k
  rw [← add_mul', ← add_mul']
  exact Nat.mul_le_mul_right k h

/-- A positive scaling cancels in the order. -/
theorem zle_of_scale {w v : Weight} {k : Nat} (hk : 0 < k) (h : zle (scale w k) (scale v k)) :
    zle w v := by
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [add_mul', add_mul']
  exact h

/-- A signed fraction: an integer numerator over a positive natural denominator. -/
structure SFrac where
  num : Weight
  den : Nat
  den_pos : 0 < den

namespace SFrac

/-- Equality of signed fractions: cross-multiplication, compared in the integers. -/
def Eqv (p q : SFrac) : Prop := Isometric (scale p.num q.den) (scale q.num p.den)

/-- `Eqv p q` unfolds to its defining statement. -/
theorem eqv_def (p q : SFrac) : Eqv p q = Isometric (scale p.num q.den) (scale q.num p.den) :=
  rfl

theorem eqv_refl (p : SFrac) : Eqv p p := isometric_refl _

theorem eqv_symm {p q : SFrac} (h : Eqv p q) : Eqv q p := isometric_symm h

theorem eqv_trans {p q r : SFrac} (h₁ : Eqv p q) (h₂ : Eqv q r) : Eqv p r := by
  have a := isometric_scale h₁ r.den
  have b := isometric_congr (scale_scale_comm q.num r.den p.den) (fun _ => rfl)
    (isometric_scale h₂ p.den)
  exact isometric_of_scale q.den_pos
    (isometric_congr (scale_scale_comm p.num q.den r.den) (scale_scale_comm r.num q.den p.den)
      (isometric_trans a b))

/-- Zero. -/
def zero : SFrac := ⟨zofNat 0, 1, Nat.zero_lt_one⟩

/-- One. -/
def one : SFrac := ⟨zofNat 1, 1, Nat.zero_lt_one⟩

/-- Negation: the exchange of the numerator. -/
def neg (p : SFrac) : SFrac := ⟨zneg p.num, p.den, p.den_pos⟩

/-- Sum. -/
def add (p q : SFrac) : SFrac :=
  ⟨zadd (scale p.num q.den) (scale q.num p.den), p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

/-- Product. -/
def mul (p q : SFrac) : SFrac :=
  ⟨zmul p.num q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

theorem neg_congr {p q : SFrac} (h : Eqv p q) : Eqv (neg p) (neg q) :=
  isometric_congr (scale_zneg p.num q.den) (scale_zneg q.num p.den) (isometric_xch h)

theorem addL (x y pd p'd qd : Nat) :
    (x * qd + y * pd) * (p'd * qd) = x * p'd * (qd * qd) + y * (pd * p'd * qd) := by
  rw [add_mul', mul_mul_mul_comm' x qd p'd qd, mul_assoc' y pd (p'd * qd), mul_assoc' pd p'd qd]

theorem addR (x' y pd p'd qd : Nat) :
    (x' * qd + y * p'd) * (pd * qd) = x' * pd * (qd * qd) + y * (pd * p'd * qd) := by
  rw [add_mul', mul_mul_mul_comm' x' qd pd qd, mul_assoc' y p'd (pd * qd),
    mul_left_comm' p'd pd qd, mul_assoc' pd p'd qd]

theorem add_congr_left {p p' : SFrac} (q : SFrac) (h : Eqv p p') :
    Eqv (add p q) (add p' q) :=
  isometric_congr
    (fun | false => (addL _ _ _ _ _).symm | true => (addL _ _ _ _ _).symm)
    (fun | false => (addR _ _ _ _ _).symm | true => (addR _ _ _ _ _).symm)
    (zadd_congr (isometric_scale h (q.den * q.den))
      (isometric_refl (scale q.num (p.den * p'.den * q.den))))

theorem add_comm (p q : SFrac) : Eqv (add p q) (add q p) :=
  isometric_congr (fun _ => rfl)
    (fun | false => add_comm_key _ _ _ _ | true => add_comm_key _ _ _ _)
    (isometric_refl _)

/-- Addition respects equality. -/
theorem add_congr {p p' q q' : SFrac} (hp : Eqv p p') (hq : Eqv q q') :
    Eqv (add p q) (add p' q') :=
  eqv_trans (add_congr_left q hp)
    (eqv_trans (add_comm p' q) (eqv_trans (add_congr_left p' hq) (add_comm q' p')))

theorem mul_congr_left {p p' : SFrac} (q : SFrac) (h : Eqv p p') :
    Eqv (mul p q) (mul p' q) :=
  isometric_congr (scale_zmul p.num q.num p'.den q.den) (scale_zmul p'.num q.num p.den q.den)
    (zmul_congr_left (scale q.num q.den) h)

theorem mul_comm (p q : SFrac) : Eqv (mul p q) (mul q p) :=
  isometric_congr (fun _ => rfl)
    (fun | false => congrArg (_ * ·) (Nat.mul_comm _ _)
         | true => congrArg (_ * ·) (Nat.mul_comm _ _))
    (isometric_scale (zmul_comm p.num q.num) (q.den * p.den))

/-- Multiplication respects equality. -/
theorem mul_congr {p p' q q' : SFrac} (hp : Eqv p p') (hq : Eqv q q') :
    Eqv (mul p q) (mul p' q') :=
  eqv_trans (mul_congr_left q hp)
    (eqv_trans (mul_comm p' q) (eqv_trans (mul_congr_left p' hq) (mul_comm q' p')))

/-- Every signed fraction has an additive inverse. -/
theorem add_neg (p : SFrac) : Eqv (add p (neg p)) zero :=
  show (p.num false * p.den + p.num true * p.den) * 1 + 0 * (p.den * p.den) =
    (p.num true * p.den + p.num false * p.den) * 1 + 0 * (p.den * p.den) from
  congrArg (fun t => t * 1 + 0 * (p.den * p.den)) (Nat.add_comm _ _)

theorem eqv_zero_iff (p : SFrac) : Eqv p zero ↔ Isometric p.num zeroW :=
  ⟨fun h => isometric_congr (scale_one p.num) (scale_zofNat_zero p.den) h,
   fun h => isometric_congr (fun b => (scale_one p.num b).symm)
      (fun b => (scale_zofNat_zero p.den b).symm) h⟩

/-- The exchange on signed fractions is negation, and its only fixed point is zero. -/
theorem neg_fixed_iff (p : SFrac) : Eqv p (neg p) ↔ Eqv p zero :=
  ⟨fun h => (eqv_zero_iff p).2 (isometric_of_scale p.den_pos
      (isometric_congr (fun _ => rfl) (fun b => (scale_zeroW p.den b).symm)
        ((zneg_fixed_iff_zero _).1 (isometric_congr (fun _ => rfl)
          (fun b => (scale_zneg p.num p.den b).symm) h)))),
   fun h => isometric_congr (fun _ => rfl) (scale_zneg p.num p.den)
      ((zneg_fixed_iff_zero _).2 (isometric_congr (fun _ => rfl) (scale_zeroW p.den)
        (isometric_scale ((eqv_zero_iff p).1 h) p.den)))⟩

theorem mkW_eq (w : Weight) : ∀ b, mkW (w false) (w true) b = w b
  | false => rfl
  | true => rfl

theorem inv_key (n d : Nat) :
    Isometric (scale (zofNat (n * d)) 1) (scale (zofNat 1) (d * n)) :=
  show n * d * 1 + 0 * (d * n) = 0 * 1 + 1 * (d * n) from
    (congrArg (n * d * 1 + ·) (Nat.zero_mul _)).trans ((Nat.mul_one _).trans
      ((Nat.mul_comm _ _).trans ((Nat.one_mul _).symm.trans (Nat.zero_add _).symm)))

/-- Every nonzero signed fraction has a multiplicative inverse. -/
theorem exists_mul_inv (p : SFrac) (hp : ¬ Eqv p zero) : ∃ q, Eqv (mul p q) one := by
  obtain ⟨n, hn⟩ := exists_zofNat_or_zneg (p.num false) (p.num true)
  have hzero : n = 0 → False := fun e => hp ((eqv_zero_iff p).2 (by
    subst e
    exact hn.elim
      (fun h => isometric_congr (mkW_eq _) (fun | false => rfl | true => rfl) h)
      (fun h => isometric_congr (mkW_eq _) (fun | false => rfl | true => rfl) h)))
  have npos : 0 < n := (Nat.eq_zero_or_pos n).resolve_left hzero
  cases hn with
  | inl h =>
    have h' : Isometric p.num (zofNat n) := isometric_congr (mkW_eq _) (fun _ => rfl) h
    refine ⟨⟨zofNat p.den, n, npos⟩, ?_⟩
    exact isometric_trans
      (isometric_scale (isometric_trans (zmul_congr_left _ h') (zofNat_mul n p.den)) 1)
      (inv_key n p.den)
  | inr h =>
    have h' : Isometric p.num (zneg (zofNat n)) := isometric_congr (mkW_eq _) (fun _ => rfl) h
    refine ⟨⟨zneg (zofNat p.den), n, npos⟩, ?_⟩
    exact isometric_trans
      (isometric_scale (isometric_trans (zmul_congr_left _ h')
        (isometric_trans (zmul_zneg_zneg _ _) (zofNat_mul n p.den))) 1)
      (inv_key n p.den)


/-! ## Field laws -/

/-- Pointwise-equal fractions are equal. -/
theorem eqv_of_eq {p q : SFrac} (hn : ∀ b, p.num b = q.num b) (hd : p.den = q.den) : Eqv p q :=
  isometric_congr (fun _ => rfl)
    (fun | false => by show p.num false * q.den = q.num false * p.den; rw [hn false, hd]
         | true => by show p.num true * q.den = q.num true * p.den; rw [hn true, hd])
    (isometric_refl (scale p.num q.den))

/-- Scaling numerator and denominator by the same factor gives an equal fraction. -/
theorem eqv_of_scaled {p q : SFrac} (k : Nat) (hn : ∀ b, q.num b = p.num b * k)
    (hd : q.den = p.den * k) : Eqv p q :=
  isometric_congr (fun _ => rfl)
    (fun | false => by
            show p.num false * q.den = q.num false * p.den
            rw [hd, hn false]
            exact (mul_assoc' _ _ _).symm.trans (mul_right_comm' _ _ _)
         | true => by
            show p.num true * q.den = q.num true * p.den
            rw [hd, hn true]
            exact (mul_assoc' _ _ _).symm.trans (mul_right_comm' _ _ _))
    (isometric_refl (scale p.num q.den))

theorem add_assoc_key (x y z p q r : Nat) :
    (x * q + y * p) * r + z * (p * q) = x * (q * r) + (y * r + z * q) * p := by
  rw [add_mul' (x * q), add_mul' (y * r), mul_assoc' x q r, mul_right_comm' y p r,
    Nat.mul_comm p q, ← mul_assoc' z q p, Nat.add_assoc]

/-- Addition is associative. -/
theorem add_assoc (p q r : SFrac) : Eqv (add (add p q) r) (add p (add q r)) :=
  eqv_of_eq (fun | false => add_assoc_key _ _ _ _ _ _ | true => add_assoc_key _ _ _ _ _ _)
    (mul_assoc' _ _ _)

/-- Multiplication is associative. -/
theorem mul_assoc (p q r : SFrac) : Eqv (mul (mul p q) r) (mul p (mul q r)) :=
  eqv_of_eq (zmul_assoc_pt p.num q.num r.num) (mul_assoc' _ _ _)

theorem t3 (a c x y : Nat) : a * c * (x * y) = a * (c * y) * x := by
  rw [mul_assoc' a c (x * y), Nat.mul_comm x y, ← mul_assoc' c y x, ← mul_assoc' a (c * y) x]

theorem distrib_key (a b c d e f pd qd rd : Nat) :
    (a * c + b * d) * (pd * rd) + (a * e + b * f) * (pd * qd) =
      (a * (c * rd + e * qd) + b * (d * rd + f * qd)) * pd := by
  have L : (a * c + b * d) * (pd * rd) + (a * e + b * f) * (pd * qd) =
      a * c * (pd * rd) + b * d * (pd * rd) + (a * e * (pd * qd) + b * f * (pd * qd)) := by
    rw [add_mul' (a * c), add_mul' (a * e)]
  have R : (a * (c * rd + e * qd) + b * (d * rd + f * qd)) * pd =
      a * (c * rd) * pd + a * (e * qd) * pd + (b * (d * rd) * pd + b * (f * qd) * pd) := by
    rw [Nat.mul_add a, Nat.mul_add b, add_mul' (a * (c * rd) + a * (e * qd)),
      add_mul' (a * (c * rd)), add_mul' (b * (d * rd))]
  rw [L, R, t3 a c pd rd, t3 b d pd rd, t3 a e pd qd, t3 b f pd qd, Nat.add_add_add_comm]

theorem distrib_den (pd qd rd : Nat) : pd * qd * (pd * rd) = pd * (qd * rd) * pd :=
  (mul_mul_mul_comm' pd qd pd rd).trans (mul_right_comm' pd pd (qd * rd))

/-- Multiplication distributes over addition. -/
theorem mul_add (p q r : SFrac) : Eqv (mul p (add q r)) (add (mul p q) (mul p r)) :=
  eqv_of_scaled p.den
    (fun | false => distrib_key _ _ _ _ _ _ _ _ _ | true => distrib_key _ _ _ _ _ _ _ _ _)
    (distrib_den _ _ _)

/-- Zero is an additive identity. -/
theorem add_zero (p : SFrac) : Eqv (add p zero) p :=
  eqv_of_eq
    (fun | false => (congrArg (· + 0 * p.den) (Nat.mul_one _)).trans
                      (congrArg (p.num false + ·) (Nat.zero_mul _))
         | true => (congrArg (· + 0 * p.den) (Nat.mul_one _)).trans
                      (congrArg (p.num true + ·) (Nat.zero_mul _)))
    (Nat.mul_one _)

/-- One is a multiplicative identity. -/
theorem mul_one (p : SFrac) : Eqv (mul p one) p :=
  eqv_of_eq (zmul_one_pt p.num) (Nat.mul_one _)

/-- Zero and one are different. -/
theorem zero_ne_one : ¬ Eqv zero one :=
  fun h => Nat.ne_of_lt Nat.zero_lt_one (show (0 : Nat) = 1 from h)

/-! ## Order -/

/-- `p ≤ q`: cross-multiplied numerators compared in the integers. -/
def le (p q : SFrac) : Prop := zle (scale p.num q.den) (scale q.num p.den)

/-- `le p q` unfolds to its defining statement. -/
theorem le_def (p q : SFrac) : le p q = zle (scale p.num q.den) (scale q.num p.den) := rfl

theorem le_refl (p : SFrac) : le p p := zle_refl _

theorem le_antisymm {p q : SFrac} (h₁ : le p q) (h₂ : le q p) : Eqv p q := zle_antisymm h₁ h₂

theorem le_total (p q : SFrac) : le p q ∨ le q p := zle_total _ _

theorem le_trans {p q r : SFrac} (h₁ : le p q) (h₂ : le q r) : le p r := by
  have a := zle_scale h₁ r.den
  have b := zle_congr_pt (scale_scale_comm q.num r.den p.den) (fun _ => rfl) (zle_scale h₂ p.den)
  exact zle_of_scale q.den_pos
    (zle_congr_pt (scale_scale_comm p.num q.den r.den) (scale_scale_comm r.num q.den p.den)
      (zle_trans a b))

/-- The order respects equality of fractions. -/
theorem le_congr {p p' q q' : SFrac} (hp : Eqv p p') (hq : Eqv q q') (h : le p q) :
    le p' q' := by
  have A := zle_scale (zle_scale h p'.den) q'.den
  have B := isometric_scale (isometric_scale hp q.den) q'.den
  have C := isometric_scale (isometric_scale hq p.den) p'.den
  have A' := zle_congr_pt (scale_congr_pt (scale_scale_comm p.num q.den p'.den) q'.den)
    (scale_rot q.num p.den p'.den q'.den) A
  have D := zle_congr B C A'
  apply zle_of_scale p.den_pos
  apply zle_of_scale q.den_pos
  exact zle_congr_pt (scale_rot p'.num p.den q.den q'.den)
    (fun t => (scale_rot q'.num q.den p.den p'.den t).trans
      (scale_scale_comm (scale q'.num p'.den) q.den p.den t))
    D

/-- Addition is compatible with the order. -/
theorem add_le_add_right {p q : SFrac} (r : SFrac) (h : le p q) : le (add p r) (add q r) :=
  zle_congr_pt
    (fun | false => (addL _ _ _ _ _).symm | true => (addL _ _ _ _ _).symm)
    (fun | false => (addR _ _ _ _ _).symm | true => (addR _ _ _ _ _).symm)
    (zle_zadd_right (scale r.num (p.den * q.den * r.den)) (zle_scale h (r.den * r.den)))

theorem le_zero_iff (p : SFrac) : le zero p ↔ zle zeroW p.num :=
  ⟨zle_congr_pt (scale_zofNat_zero p.den) (scale_one p.num),
   zle_congr_pt (fun b => (scale_zofNat_zero p.den b).symm) (fun b => (scale_one p.num b).symm)⟩

/-- The product of nonnegative fractions is nonnegative. -/
theorem mul_nonneg {p q : SFrac} (hp : le zero p) (hq : le zero q) : le zero (mul p q) :=
  (le_zero_iff (mul p q)).2 (zle_zero_zmul ((le_zero_iff p).1 hp) ((le_zero_iff q).1 hq))

theorem zero_le_one : le zero one := Nat.zero_le _

/-- Negation, the exchange, reverses the order. -/
theorem neg_le_neg {p q : SFrac} (h : le p q) : le (neg q) (neg p) :=
  zle_congr_pt (scale_zneg q.num p.den) (scale_zneg p.num q.den) (zle_zneg h)

/-! ## What the full rationals contain -/

/-- A nonnegative fraction as a signed fraction. -/
def ofFrac (p : Frac) : SFrac := ⟨zofNat p.num, p.den, p.den_pos⟩

/-- The nonnegative fractionals embed faithfully. -/
theorem ofFrac_eqv_iff (p q : Frac) : Eqv (ofFrac p) (ofFrac q) ↔ Frac.Eqv p q := by
  show p.num * q.den + 0 * p.den = 0 * q.den + q.num * p.den ↔ p.num * q.den = p.den * q.num
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm q.num p.den]

/-- An integer as a signed fraction. -/
def ofInt (w : Weight) : SFrac := ⟨w, 1, Nat.zero_lt_one⟩

/-- The integers embed faithfully. -/
theorem ofInt_eqv_iff (w v : Weight) : Eqv (ofInt w) (ofInt v) ↔ Isometric w v :=
  ⟨isometric_congr (scale_one w) (scale_one v),
   isometric_congr (fun b => (scale_one w b).symm) (fun b => (scale_one v b).symm)⟩

end SFrac

end NumberTheory
