import NumberTheory.«29_DecidingPotentialIsCountingIt»

/-!
# 30 — Each register hosts the other's mediator

Two presentations of a mediator, defined for any operation and any relation:

* **Point mediator** (`Mid eqv op a b m`): `op m m` is related to `op a b`. For `+` this is the
  arithmetic mean (`m + m = a + b`); for `·` the geometric mean (`m · m = a · b`). Each is the
  fixed-point equation of the exchange that swaps `a` and `b`: `x ↦ (a + b) − x`
  (`SFrac.isoSwap_fixed_iff`) and `x ↦ (a · b) / x` (`SFrac.radSwap_fixed_iff`).
* **Operation mediator** (`OpMediator eqv e m`): `m` respects `eqv` and applying it twice is `e`.

**Relating the presentations.** A map sending `op₁` to `op₂` carries point mediators for `op₁`
to point mediators for `op₂` (`mid_map`), and back again if it reflects the relation
(`mid_of_map`). In particular a map turning sums into products carries arithmetic means to
geometric means.

**In a linear order a point mediator is unique.** An order-reversing map has at most one fixed
point (`fixed_unique_of_antitone`); so arithmetic means of rationals are unique
(`SFrac.isoMid_unique`).

**No register hosts its own mediator**, in the sense named in each case (the class of maps matters: as a
bare map, negation of the integers does have a square root, `Geometry.Middle.bareRoot_mediates`, 67):
* *Refinement (`Prop`).* Negation has no fixed point (`not_iff_not_self`, 06) and no square root
  respecting `↔` (`no_opMediator_not`).
* *Isometric (integers).* No integer is the arithmetic mean of `0` and `1` (`no_int_mid_zero_one`);
  among the ratios, `½` is (`SFrac.mid_zero_one_half`).
* *Radial (rationals).* No rational is the geometric mean of `1` and `2` (`SFrac.no_mid_one_two`),
  since no rational squares to `2` (`SFrac.no_sq_eqv_two`; `no_sq_eq_two_sq` for naturals). No
  rational is the geometric mean of `1` and `−1` (`SFrac.no_mid_one_neg_one`); in the doubled
  register `i` is (`GQ.mid_one_neg_one_i`), and the quarter turn is a square root of negation
  (`GQ.opMediator_rotate`), which no rational scaling is (`SFrac.no_scalar_opMediator`).

**The two presentations are one.** For an associative operation with a unit, `m` is a point
mediator of `a` and `b` exactly when acting by `m` twice is acting by `op a b`
(`mid_iff_opMediator`): multiplying by a geometric mean twice is multiplying by `a · b`
(`SFrac.radMid_iff_opMediator`, `GQ.radMid_iff_opMediator`), and translating by an arithmetic
mean twice is translating by `a + b` (`SFrac.isoMid_iff_opMediator`,
`GQ.isoMid_iff_opMediator`).

**On `{1, −1}`, where multiplying by `a · b` is the exchange itself.** In the doubled register,
`m` is a point mediator of `1` and `−1` exactly when multiplying by `m` is an operation mediator
of negation (`GQ.mid_one_neg_one_iff_opMediator`); so the scalings that square to negation are
exactly `i` and `−i` (`GQ.opMediator_mul_iff`).

**The registers are not exchanged over the rationals.** No map from the rationals that turns sums
into products, respecting equality, reaches `2` (`SFrac.no_exp_reaches_two`): halves exist for
`+`, but `2` has no square root for `·`.

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v

/-! ## Two presentations of a mediator -/

/-- `m` is a point mediator of `a` and `b` for `op`: `op m m` is related to `op a b`. -/
def Mid {X : Sort u} (eqv : X → X → Prop) (op : X → X → X) (a b m : X) : Prop :=
  eqv (op m m) (op a b)

/-- `Mid eqv op a b m` unfolds to `eqv (op m m) (op a b)`. -/
theorem mid_def {X : Sort u} (eqv : X → X → Prop) (op : X → X → X) (a b m : X) :
    Mid eqv op a b m = eqv (op m m) (op a b) := rfl

/-- `m` is an operation mediator of `e`: it respects `eqv`, and applying it twice is `e`. -/
def OpMediator {X : Sort u} (eqv : X → X → Prop) (e m : X → X) : Prop :=
  (∀ {x y}, eqv x y → eqv (m x) (m y)) ∧ ∀ x, eqv (m (m x)) (e x)

/-- `OpMediator eqv e m` unfolds to its defining statement. -/
theorem opMediator_def {X : Sort u} (eqv : X → X → Prop) (e m : X → X) :
    OpMediator eqv e m = ((∀ {x y}, eqv x y → eqv (m x) (m y)) ∧ ∀ x, eqv (m (m x)) (e x)) :=
  rfl

/-- A map sending `opX` to `opY` and respecting the relation carries point mediators to point mediators. -/
theorem mid_map {X : Sort u} {Y : Sort v} {eX : X → X → Prop} {eY : Y → Y → Prop}
    {opX : X → X → X} {opY : Y → Y → Y}
    (sY : ∀ {x y}, eY x y → eY y x) (tY : ∀ {x y z}, eY x y → eY y z → eY x z)
    (f : X → Y) (resp : ∀ {x y}, eX x y → eY (f x) (f y))
    (hom : ∀ x y, eY (f (opX x y)) (opY (f x) (f y))) {a b m : X} (h : Mid eX opX a b m) :
    Mid eY opY (f a) (f b) (f m) :=
  tY (sY (hom m m)) (tY (resp h) (hom a b))

/-- A map sending `opX` to `opY` and reflecting the relation carries point mediators back. -/
theorem mid_of_map {X : Sort u} {Y : Sort v} {eX : X → X → Prop} {eY : Y → Y → Prop}
    {opX : X → X → X} {opY : Y → Y → Y}
    (sY : ∀ {x y}, eY x y → eY y x) (tY : ∀ {x y z}, eY x y → eY y z → eY x z)
    (f : X → Y) (refl : ∀ {x y}, eY (f x) (f y) → eX x y)
    (hom : ∀ x y, eY (f (opX x y)) (opY (f x) (f y))) {a b m : X}
    (h : Mid eY opY (f a) (f b) (f m)) : Mid eX opX a b m :=
  refl (tY (hom m m) (tY h (sY (hom a b))))

/-- In a linear order, an order-reversing map has at most one fixed point. -/
theorem fixed_unique_of_antitone {X : Sort u} {eqv le : X → X → Prop}
    (total : ∀ x y, le x y ∨ le y x) (antisymm : ∀ {x y}, le x y → le y x → eqv x y)
    (congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → le x y → le x' y')
    (e : X → X) (anti : ∀ {x y}, le x y → le (e y) (e x)) {x y : X}
    (hx : eqv (e x) x) (hy : eqv (e y) y) : eqv x y :=
  (total x y).elim (fun h => antisymm h (congr hy hx (anti h)))
    (fun h => antisymm (congr hx hy (anti h)) h)

/-- For an associative operation with a unit, `m` is a point mediator of `a` and `b` exactly
when acting by `m` is an operation mediator of acting by `op a b`: acting by `m` twice is acting
by `op a b`. -/
theorem mid_iff_opMediator {X : Sort u} {eqv : X → X → Prop} {op : X → X → X} {e : X}
    (refl : ∀ x, eqv x x) (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    (symm : ∀ {x y}, eqv x y → eqv y x)
    (congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → eqv (op x y) (op x' y'))
    (assoc : ∀ x y z, eqv (op (op x y) z) (op x (op y z))) (unit : ∀ x, eqv (op x e) x)
    (a b m : X) : Mid eqv op a b m ↔ OpMediator eqv (op (op a b)) (op m) :=
  ⟨fun h => ⟨fun hxy => congr (refl m) hxy,
     fun z => trans (symm (assoc m m z)) (congr h (refl z))⟩,
   fun h => trans (congr (refl m) (symm (unit m))) (trans (h.2 e) (unit _))⟩

/-- Operation mediators depend only on the exchange up to pointwise agreement. -/
theorem opMediator_congr {X : Sort u} {eqv : X → X → Prop}
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    {e e' m : X → X} (he : ∀ x, eqv (e x) (e' x)) (h : OpMediator eqv e m) :
    OpMediator eqv e' m :=
  ⟨h.1, fun x => trans (h.2 x) (he x)⟩

/-! ## The refinement register: negation has no square root -/

/-- No map `Prop → Prop` respecting `↔` is a square root of negation. -/
theorem no_opMediator_not (m : Prop → Prop) : ¬ OpMediator Iff Not m := fun h =>
  have k : m False ∨ ¬ m False → False := fun
    | Or.inl hq =>
      have hT : m True :=
        ((h.1 (⟨fun _ => trivial, fun _ => hq⟩ : m False ↔ True)).symm.trans (h.2 False)).2 id
      ((h.1 (⟨fun _ => trivial, fun _ => hT⟩ : m True ↔ True)).symm.trans (h.2 True)).1 hT
        trivial
    | Or.inr hnq =>
      hnq (((h.1 (⟨hnq, False.elim⟩ : m False ↔ False)).symm.trans (h.2 False)).2 id)
  k (Or.inr fun hq => k (Or.inl hq))

/-! ## The isometric register: the integers do not host `½` -/

/-- `a + a` is never `b + b + 1`. -/
theorem add_self_ne_add_self_succ : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => by
    have e : Nat.succ (a + a) = 0 := (Nat.succ_add a a).symm.trans (Nat.succ.inj h)
    exact Nat.noConfusion e
  | a + 1, b + 1, h => by
    have e : Nat.succ (a + a) = Nat.succ (Nat.succ (b + b)) :=
      (Nat.succ_add a a).symm.trans ((Nat.succ.inj h).trans (congrArg Nat.succ (Nat.succ_add b b)))
    exact add_self_ne_add_self_succ a b (Nat.succ.inj e)

/-- No integer is the arithmetic mean of `0` and `1`. -/
theorem no_int_mid_zero_one (w : Weight) : ¬ Mid Isometric zadd zeroW (zofNat 1) w := fun h =>
  add_self_ne_add_self_succ (w false) (w true) h

/-! ## Rational mediators -/

namespace SFrac

local infix:50 " ≈q " => Eqv

/-- One half. -/
def half : SFrac := ⟨zofNat 1, 2, Nat.zero_lt_succ 1⟩

/-- Two. -/
def two : SFrac := ⟨zofNat 2, 1, Nat.zero_lt_one⟩

theorem add_half_half : add half half ≈q one := rfl

/-- `½` is the arithmetic mean of `0` and `1`. -/
theorem mid_zero_one_half : Mid Eqv add zero one half := rfl

/-- The exchange swapping `a` and `b` in the isometric register: `x ↦ (a + b) − x`. -/
def isoSwap (a b x : SFrac) : SFrac := add (add a b) (neg x)

/-- The fixed points of the swap are the arithmetic means. -/
theorem isoSwap_fixed_iff (a b m : SFrac) : isoSwap a b m ≈q m ↔ Mid Eqv add a b m :=
  ⟨fun h =>
    eqv_trans (add_congr (eqv_symm h) (eqv_refl m))
      (eqv_trans (add_assoc _ _ _)
        (eqv_trans (add_congr (eqv_refl _) (add_comm _ _))
          (eqv_trans (add_congr (eqv_refl _) (add_neg m)) (add_zero _)))),
   fun h =>
    eqv_trans (add_congr (eqv_symm h) (eqv_refl _))
      (eqv_trans (add_assoc _ _ _)
        (eqv_trans (add_congr (eqv_refl _) (add_neg m)) (add_zero _)))⟩

/-- The swap reverses the order. -/
theorem isoSwap_antitone (a b : SFrac) {x y : SFrac} (h : le x y) :
    le (isoSwap a b y) (isoSwap a b x) :=
  le_congr (add_comm _ _) (add_comm _ _) (add_le_add_right (add a b) (neg_le_neg h))

/-- Arithmetic means of rationals are unique. -/
theorem isoMid_unique {a b m n : SFrac} (hm : Mid Eqv add a b m) (hn : Mid Eqv add a b n) :
    m ≈q n :=
  fixed_unique_of_antitone le_total le_antisymm le_congr (isoSwap a b) (isoSwap_antitone a b)
    ((isoSwap_fixed_iff a b m).2 hm) ((isoSwap_fixed_iff a b n).2 hn)

/-- Given an inverse `y` of `m`, `m` is fixed by the radial swap `x ↦ (a · b) / x` iff it is a
geometric mean of `a` and `b`. -/
theorem radSwap_fixed_iff {a b m y : SFrac} (hy : mul m y ≈q one) :
    mul (mul a b) y ≈q m ↔ Mid Eqv mul a b m :=
  ⟨fun h =>
    eqv_trans (mul_congr (eqv_symm h) (eqv_refl m))
      (eqv_trans (mul_assoc _ _ _)
        (eqv_trans (mul_congr (eqv_refl _) (eqv_trans (mul_comm _ _) hy)) (mul_one _))),
   fun h =>
    eqv_trans (mul_congr (eqv_symm h) (eqv_refl y))
      (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_congr (eqv_refl m) hy) (mul_one _)))⟩

/-- Isometrically: `m` is an arithmetic mean of `a` and `b` exactly when translating by `m`
twice is translating by `a + b`. -/
theorem isoMid_iff_opMediator (a b m : SFrac) :
    Mid Eqv add a b m ↔ OpMediator Eqv (add (add a b)) (add m) :=
  mid_iff_opMediator eqv_refl eqv_trans eqv_symm add_congr add_assoc add_zero a b m

/-- Radially: `m` is a geometric mean of `a` and `b` exactly when multiplying by `m` twice is
multiplying by `a · b`. -/
theorem radMid_iff_opMediator (a b m : SFrac) :
    Mid Eqv mul a b m ↔ OpMediator Eqv (mul (mul a b)) (mul m) :=
  mid_iff_opMediator eqv_refl eqv_trans eqv_symm mul_congr mul_assoc mul_one a b m

end SFrac

/-! ## The radial register: no rational square root of `2` -/

theorem two_mul_two_mul (k : Nat) : 2 * k * (2 * k) = 2 * (2 * (k * k)) :=
  (mul_assoc' 2 k (2 * k)).trans (congrArg (2 * ·) (mul_left_comm' k 2 k))

/-- If `n · n = 2 · d · d`, then `n = 2k` and `d · d = 2 · k · k`. -/
theorem half_sq_step {n d : Nat} (h : n * n = 2 * (d * d)) :
    ∃ k, n = 2 * k ∧ d * d = 2 * (k * k) := by
  obtain ⟨k, hk⟩ : Divides 2 n := (prime_dvd_mul prime_two ⟨d * d, h⟩).elim id id
  refine ⟨k, hk, ?_⟩
  have e : 2 * (2 * (k * k)) = 2 * (d * d) := by
    rw [← h, hk]; exact (two_mul_two_mul k).symm
  exact (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) e).symm

theorem no_sq_eq_two_sq_aux : ∀ (fuel n d : Nat), d ≤ fuel → 0 < d → n * n ≠ 2 * (d * d)
  | 0, _, _, hd, hpos, _ => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hpos hd)
  | fuel + 1, _, d, hd, hpos, h => by
    obtain ⟨k, _, hdk⟩ := half_sq_step h
    obtain ⟨j, hj, hkj⟩ := half_sq_step hdk
    cases j with
    | zero => rw [hj] at hpos; exact Nat.lt_irrefl 0 hpos
    | succ j =>
      have h2 : j + 1 + 1 ≤ (j + 1) + (j + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) (j + 1)
      have h3 : (j + 1) + (j + 1) = d := by rw [hj, Nat.two_mul]
      have hle : j + 1 + 1 ≤ fuel + 1 := Nat.le_trans (h3 ▸ h2) hd
      exact no_sq_eq_two_sq_aux fuel k (j + 1) (Nat.le_of_succ_le_succ hle)
        (Nat.zero_lt_succ j) hkj

/-- No positive `d` has `n · n = 2 · d · d`: `2` is not the square of a ratio of naturals. -/
theorem no_sq_eq_two_sq {n d : Nat} (hd : 0 < d) : n * n ≠ 2 * (d * d) :=
  no_sq_eq_two_sq_aux d n d (Nat.le_refl d) hd

namespace SFrac

local infix:50 " ≈q " => Eqv

/-- No rational squares to `2`. -/
theorem no_sq_eqv_two (x : SFrac) : ¬ mul x x ≈q two := fun h => by
  obtain ⟨m, hm⟩ := exists_signed x.num
  have hsq : Isometric (zmul x.num x.num) (zofNat (m * m)) :=
    (signed_mul hm hm).elim id (fun _ => by
      rcases hm with hm | hm
      · exact isometric_trans (zmul_congr hm hm) (zofNat_mul m m)
      · exact isometric_trans (zmul_congr hm hm)
          (isometric_trans (zmul_zneg_zneg _ _) (zofNat_mul m m)))
  have h1 : Isometric (scale (zmul x.num x.num) 1) (scale (zofNat 2) (x.den * x.den)) := h
  have h2 : Isometric (zofNat (m * m)) (scale (zofNat 2) (x.den * x.den)) :=
    isometric_trans (isometric_symm hsq) (isometric_congr (scale_one _) (fun _ => rfl) h1)
  have e : m * m + 0 * (x.den * x.den) = 0 + 2 * (x.den * x.den) := h2
  rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at e
  exact no_sq_eq_two_sq x.den_pos e

/-- No rational is the geometric mean of `1` and `2`. -/
theorem no_mid_one_two (m : SFrac) : ¬ Mid Eqv mul one two m := fun h =>
  no_sq_eqv_two m (eqv_trans h (one_mul two))

/-- No rational is the geometric mean of `1` and `−1`. -/
theorem no_mid_one_neg_one (m : SFrac) : ¬ Mid Eqv mul one (neg one) m := fun h =>
  no_sqrt_neg_one m (eqv_trans h (one_mul _))

/-- No rational scaling is a square root of negation. -/
theorem no_scalar_opMediator : ¬ ∃ r : SFrac, OpMediator Eqv neg (mul r) :=
  fun ⟨r, h⟩ => no_mediation ⟨r, h.2⟩

/-- `x · ½ + x · ½ = x`. -/
theorem add_mul_half (x : SFrac) : add (mul x half) (mul x half) ≈q x :=
  eqv_trans (eqv_symm (mul_add x half half))
    (eqv_trans (mul_congr (eqv_refl x) add_half_half) (mul_one x))

/-- No map from the rationals that turns sums into products and respects equality reaches `2`. -/
theorem no_exp_reaches_two (f : SFrac → SFrac) (resp : ∀ {x y}, x ≈q y → f x ≈q f y)
    (hom : ∀ x y, f (add x y) ≈q mul (f x) (f y)) (x : SFrac) : ¬ f x ≈q two := fun h =>
  no_sq_eqv_two (f (mul x half))
    (eqv_trans (eqv_symm (hom _ _)) (eqv_trans (resp (add_mul_half x)) h))

end SFrac

/-! ## The doubled register hosts the radial mediator -/

namespace GQ

/-- `i` is a geometric mean of `1` and `−1`. -/
theorem mid_one_neg_one_i : Mid Eqv mul one (ofRat (SFrac.neg SFrac.one)) i :=
  eqv_trans i_mul_i (eqv_symm (eqv_trans (mul_comm _ _) (mul_one _)))

/-- The quarter turn is a square root of negation. -/
theorem opMediator_rotate : OpMediator Eqv neg rotate :=
  ⟨rotate_congr, fun _ => eqv_refl _⟩

/-! ## The two presentations agree -/

/-- In the doubled register, `m` is a geometric mean of `a` and `b` exactly when multiplying by
`m` twice is multiplying by `a · b`. -/
theorem radMid_iff_opMediator (a b m : GQ) :
    Mid Eqv mul a b m ↔ OpMediator Eqv (mul (mul a b)) (mul m) :=
  mid_iff_opMediator eqv_refl eqv_trans eqv_symm mul_congr mul_assoc mul_one a b m

/-- In the doubled register, `m` is an arithmetic mean of `a` and `b` exactly when translating by
`m` twice is translating by `a + b`. -/
theorem isoMid_iff_opMediator (a b m : GQ) :
    Mid Eqv add a b m ↔ OpMediator Eqv (add (add a b)) (add m) :=
  mid_iff_opMediator eqv_refl eqv_trans eqv_symm add_congr add_assoc add_zero a b m


/-- Multiplying by `−1` is negation. -/
theorem mul_neg_one (z : GQ) : Eqv (mul (ofRat (SFrac.neg SFrac.one)) z) (neg z) :=
  eqv_trans (mul_congr (eqv_symm i_mul_i) (eqv_refl z))
    (eqv_trans (mul_assoc i i z) (mul_i_mul_i z))

/-- `−1`, as the negation of `1`, is the embedded rational `−1`. -/
theorem neg_one_eqv : Eqv (neg one) (ofRat (SFrac.neg SFrac.one)) :=
  ⟨SFrac.eqv_refl _, SFrac.neg_zero⟩

/-- `m` is a point mediator of `1` and `−1` (a geometric mean) exactly when multiplying by `m`
is an operation mediator of negation (a square root of the exchange). -/
theorem mid_one_neg_one_iff_opMediator (m : GQ) :
    Mid Eqv mul one (ofRat (SFrac.neg SFrac.one)) m ↔ OpMediator Eqv neg (mul m) :=
  ⟨fun h =>
    ⟨fun hxy => mul_congr_right m hxy, fun z =>
      eqv_trans (eqv_symm (mul_assoc m m z))
        (eqv_trans (mul_congr (eqv_trans h (eqv_trans (mul_comm _ _) (mul_one _)))
          (eqv_refl z)) (mul_neg_one z))⟩,
   fun h =>
    eqv_trans (mul_congr_right m (eqv_symm (mul_one m)))
      (eqv_trans (h.2 one)
        (eqv_trans neg_one_eqv (eqv_symm (eqv_trans (mul_comm _ _) (mul_one _)))))⟩

/-- The scalings that are operation mediators of negation are exactly `i` and `−i`. -/
theorem opMediator_mul_iff (m : GQ) :
    OpMediator Eqv neg (mul m) ↔ Eqv m i ∨ Eqv m (neg i) :=
  (mid_one_neg_one_iff_opMediator m).symm.trans
    ((show Mid Eqv mul one (ofRat (SFrac.neg SFrac.one)) m ↔
        Eqv (mul m m) (ofRat (SFrac.neg SFrac.one)) from
      ⟨fun h => eqv_trans h (eqv_trans (mul_comm _ _) (mul_one _)),
       fun h => eqv_trans h (eqv_symm (eqv_trans (mul_comm _ _) (mul_one _)))⟩).trans
      (sq_eqv_neg_one_iff m))

end GQ

end NumberTheory
