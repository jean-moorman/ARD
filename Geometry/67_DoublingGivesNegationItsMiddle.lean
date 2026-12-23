import Geometry.«66_PrimesThatWillNotSplitMustComeInPairs»

/-!
# 67 — Doubling gives negation its middle

(Title approved by the author 2026-12-23. The plan, and "the act and the point are two
presentations, treated as equals", decided by the author 2026-12-22.) No axioms.

An exchange `e` can have a middle in two ways, treated here as equals:
* **the act**: a map `m` with `m (m x) ≈ e x`, half of the exchange (`OpMediator`, module 30), always with
  the class of maps allowed (`ActIn`), since the class matters (`bareRoot_mediates` below);
* **the point**: an `x` with `e x ≈ x`, which the exchange leaves alone (`PointMediator`).

**1. Obstruction.** A map that preserves or reverses an order preserves it when applied twice. So a map that does not preserve
the order has no order-respecting act mediator (`no_order_act`); in particular an order-reversing
exchange that keeps two comparable points apart (`no_order_act_of_reverses`; the order is antisymmetric up to
the relation). Instances: `¬` on `Prop`, negation of
codes, `−1` on the integers and the reals, `θ ↦ 1 − θ`, and the polar exchange of module 59. Some of
these have point mediators (`½`, the tetrahedra) and some have none (`¬`).

**The class of maps matters.** As a bare map, negation of the integers *has* a square root
(`bareRoot_mediates`); it neither preserves nor reverses the usual order (`bareRoot_not_order`).

**2. Doubling.** On pairs, `quarter e (x, y) = (e y, x)` is an act mediator of `e` on both coordinates, for every
`e` that respects the relation (`quarter_mediates`). For `−1` it is multiplication by `i`
(`quarter_neg_eqv_mul_i`), and at every self-doubling (43) multiplication on the right by the new unit `ℓ`
(`quarter_neg_eqv_mul_ell`). When `e` does not preserve the order, the double's mediator leaves it: the
product order admits none (`no_order_act_double`).

**3. The point after doubling.** The crossed exchange `(x, y) ↦ (e y, e x)` fixes `(x, y)` iff `e` exchanges `x`
and `y` (`crossed_fixed_iff`); it fixes `(x, e x)` iff `e (e x) ≈ x` (`crossed_fixed_pair_iff`), so when `e` is an
involution, for every `x`. For `¬` that is exactly the `¬¬`-stable propositions (`crossed_not_iff`).

**The act and the point after doubling belong to two exchanges**: the act to `e` on both coordinates, the point
to the crossed exchange. For negation neither has both: `both ¬` has no point (`both_not_no_point`), and on
the two-valued binary the crossed exchange has no act by any map (`crossed_no_act`). For `−1` on the line one
exchange has both: the half turn of the plane fixes `0` and has the quarter turn (`halfTurn_both_middles`).

Together: `one_negation`.
-/

namespace Geometry

open NumberTheory Potentiality Distinction

universe u v

namespace Middle

/-! ## The two presentations of a middle -/

/-- `x` is a point mediator of `e`: `e` leaves it alone. -/
def PointMediator {X : Sort u} (eqv : X → X → Prop) (e : X → X) (x : X) : Prop := eqv (e x) x

theorem pointMediator_def {X : Sort u} (eqv : X → X → Prop) (e : X → X) (x : X) :
    PointMediator eqv e x = eqv (e x) x := rfl

/-- `m` is an act mediator of `e` in the class `C` of maps. -/
def ActIn {X : Sort u} (C : (X → X) → Prop) (eqv : X → X → Prop) (e m : X → X) : Prop :=
  C m ∧ OpMediator eqv e m

theorem actIn_def {X : Sort u} (C : (X → X) → Prop) (eqv : X → X → Prop) (e m : X → X) :
    ActIn C eqv e m = (C m ∧ OpMediator eqv e m) := rfl

/-- `m` preserves the order, or reverses it. -/
def OrderMap {X : Sort u} (le : X → X → Prop) (m : X → X) : Prop :=
  (∀ x y, le x y → le (m x) (m y)) ∨ (∀ x y, le x y → le (m y) (m x))

theorem orderMap_def {X : Sort u} (le : X → X → Prop) (m : X → X) :
    OrderMap le m = ((∀ x y, le x y → le (m x) (m y)) ∨ (∀ x y, le x y → le (m y) (m x))) := rfl

/-- An act mediator commutes with its exchange. -/
theorem act_comm {X : Sort u} {eqv : X → X → Prop} (symm : ∀ {x y}, eqv x y → eqv y x)
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z) {e m : X → X} (h : OpMediator eqv e m) (x : X) :
    eqv (m (e x)) (e (m x)) :=
  trans (h.1 (symm (h.2 x))) (h.2 (m x))

/-- Hence an act mediator carries point mediators to point mediators. -/
theorem act_point {X : Sort u} {eqv : X → X → Prop} (symm : ∀ {x y}, eqv x y → eqv y x)
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z) {e m : X → X} (h : OpMediator eqv e m) {x : X}
    (hx : PointMediator eqv e x) : PointMediator eqv e (m x) :=
  trans (symm (act_comm (eqv := eqv) (e := e) (m := m) symm trans h x)) (h.1 hx)

/-! ## 1. Obstruction -/

/-- Twice an order map preserves the order. -/
theorem orderMap_twice {X : Sort u} {le : X → X → Prop} {m : X → X} (hm : OrderMap le m) {x y : X}
    (h : le x y) : le (m (m x)) (m (m y)) :=
  hm.elim (fun c => c _ _ (c _ _ h)) (fun c => c _ _ (c _ _ h))

/-- **Obstruction**: a map that does not preserve the order has no act mediator among the maps that
preserve or reverse it. -/
theorem no_order_act {X : Sort u} {eqv le : X → X → Prop}
    (congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → le x y → le x' y') {e : X → X} {x y : X} (h : le x y)
    (hn : ¬ le (e x) (e y)) (m : X → X) : ¬ ActIn (OrderMap le) eqv e m :=
  fun ⟨hm, hr⟩ => hn (congr (hr.2 x) (hr.2 y) (orderMap_twice hm h))

/-- **Obstruction, for an exchange that reverses the order** and keeps two comparable points apart. -/
theorem no_order_act_of_reverses {X : Sort u} {eqv le : X → X → Prop}
    (congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → le x y → le x' y')
    (antisymm : ∀ {x y}, le x y → le y x → eqv x y) {e : X → X} (rev : ∀ {x y}, le x y → le (e y) (e x))
    {x y : X} (h : le x y) (hn : ¬ eqv (e x) (e y)) (m : X → X) : ¬ ActIn (OrderMap le) eqv e m :=
  no_order_act (eqv := eqv) (le := le) (e := e) (x := x) (y := y) congr h (fun h' => hn (antisymm h' (rev h))) m

/-! ### Instances -/

/-- `¬` on `Prop`, ordered by implication. (No map at all respecting `↔` is a root:
`no_opMediator_not`, 30.) -/
theorem no_order_act_not (m : Prop → Prop) : ¬ ActIn (OrderMap (fun p q => p → q)) Iff Not m :=
  no_order_act (eqv := Iff) (le := fun p q => p → q) (e := Not) (fun hx hy h a => hy.1 (h (hx.2 a)))
    (x := False) (y := True) (fun h => h.elim) (fun h => h id trivial) m

/-- Negation of codes, compared and ordered by their values. -/
theorem no_order_act_code (m : Code → Code) :
    ¬ ActIn (OrderMap (fun a b => a.value = true → b.value = true)) (fun a b => a.value = b.value) Code.neg m :=
  no_order_act (eqv := fun a b : Code => a.value = b.value) (le := fun a b : Code => a.value = true → b.value = true)
    (e := Code.neg) (fun hx hy h a => hy.symm.trans (h (hx.trans a)))
    (x := Code.empty) (y := Code.unitCode) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion (h rfl)) m

/-- `−1` on the integers (20). -/
theorem no_order_act_int (m : Weight → Weight) : ¬ ActIn (OrderMap zle) Isometric zneg m :=
  no_order_act (eqv := Isometric) (le := zle) (e := zneg) zle_congr (x := zofNat 0) (y := zofNat 1) (Nat.zero_le 1)
    (fun h => Nat.not_succ_le_zero 0 (show 0 + 1 ≤ 0 + 0 from h)) m

theorem real_not_one_le_zero : ¬ Real.Le Real.one Real.zero := fun h =>
  Real.zero_ne_one (Real.eqv_symm (Real.eqv_zero_of_nonNeg_of_nonNeg_neg Real.nonNeg_one
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 + -1) (-1) rfl) h)))

theorem real_zero_le_one : Real.Le Real.zero Real.one :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 1 (1 + -0) rfl) Real.nonNeg_one

theorem real_neg_reflects {x y : Real} (h : Real.Le (Real.neg x) (Real.neg y)) : Real.Le y x :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (-Ring.v 1 + -(-Ring.v 0))
    (Ring.v 0 + -Ring.v 1) rfl) h

/-- **`−1` on the real line.** -/
theorem no_order_act_real (m : Real → Real) : ¬ ActIn (OrderMap Real.Le) Real.Eqv Real.neg m :=
  no_order_act (eqv := Real.Eqv) (le := Real.Le) (e := Real.neg) (x := Real.zero) (y := Real.one) Real.le_congr'
    real_zero_le_one (fun h => real_not_one_le_zero (real_neg_reflects h)) m

/-- The exchange `θ ↦ 1 − θ` of the ends of a turn: no order-respecting act, one point, `½`. -/
theorem oneSub_middle : (∀ m, ¬ ActIn (OrderMap Real.Le) Real.Eqv Circle.oneSub m) ∧
    ∀ θ, PointMediator Real.Eqv Circle.oneSub θ ↔ Real.Eqv θ Circle.halfR :=
  ⟨no_order_act (eqv := Real.Eqv) (le := Real.Le) (e := Circle.oneSub) (x := Real.zero) (y := Real.one) Real.le_congr' real_zero_le_one (fun h => real_not_one_le_zero
      (Real.le_congr' Circle.oneSub_zero Circle.oneSub_one h)),
   Circle.oneSub_fixed_iff⟩

/-- The polar exchange of solids, ordered by inclusion: no order-respecting act; the tetrahedra `T`
and `−T` are points. -/
theorem polar_middle :
    (∀ m, ¬ ActIn (OrderMap (fun S T : Polar.V3 → Prop => ∀ x, S x → T x)) (fun S T => ∀ x, S x ↔ T x) Polar.Pol m) ∧
    PointMediator (fun S T : Polar.V3 → Prop => ∀ x, S x ↔ T x) Polar.Pol Polar.InTet ∧
    PointMediator (fun S T : Polar.V3 → Prop => ∀ x, S x ↔ T x) Polar.Pol Polar.InTetNeg :=
  ⟨no_order_act (eqv := fun S T : Polar.V3 → Prop => ∀ x, S x ↔ T x) (le := fun S T => ∀ x, S x → T x) (e := Polar.Pol)
      (fun hx hy h x a => (hy x).1 (h x ((hx x).2 a))) (x := Polar.InOct) (y := Polar.InCube)
      (fun x h => Polar.inTet_inCube ((Polar.inOct_iff x).1 h).1)
      (fun h => Polar.tet_not_sub.2 ((Polar.inOct_iff _).1 ((Polar.pol_cube _).1 (h _ ((Polar.pol_oct _).2
        (Polar.inTet_inCube Polar.tet_not_sub.1))))).2),
   Polar.pol_tet, Polar.pol_tetNeg⟩

/-- `¬` has neither middle: no point, and no act by any map respecting `↔`. -/
theorem not_has_no_middle : (∀ p, ¬ PointMediator Iff Not p) ∧ ∀ m, ¬ OpMediator Iff Not m :=
  ⟨fun p h => not_iff_not_self p h.symm, no_opMediator_not⟩

/-! ### Why the class of maps must be named: a bare square root of `−1` on the integers

Pair the magnitudes `1, 2`, `3, 4`, …: `1 ↦ 2 ↦ −1 ↦ −2 ↦ 1`, and so on. -/

/-- Even, as a computed Boolean. -/
def ev : Nat → Bool
  | 0 => true
  | n + 1 => !ev n

/-- The image of the positive integer `n`: `n + 1` if `n` is odd, `−(n − 1)` if `n` is even. -/
def up : Nat → Weight
  | 0 => zofNat 0
  | n + 1 => cond (ev n) (zofNat (n + 2)) (zneg (zofNat n))

/-- The bare square root of negation. -/
def bareRoot (w : Weight) : Weight :=
  cond (Nat.ble (w true) (w false)) (up (w false - w true)) (zneg (up (w true - w false)))

theorem bareRoot_pos {w : Weight} {n : Nat} (h : Isometric w (zofNat n)) : bareRoot w = up n := by
  have e : w false = w true + n := h
  have hb : Nat.ble (w true) (w true + n) = true := Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
  show cond (Nat.ble (w true) (w false)) (up (w false - w true)) _ = up n
  rw [e, hb, Squares.add_sub_left']; rfl

theorem bareRoot_neg {w : Weight} {n : Nat} (h : Isometric w (zneg (zofNat n))) :
    Isometric (bareRoot w) (zneg (up n)) := by
  cases n with
  | zero => rw [bareRoot_pos (n := 0) (isometric_trans h (isometric_of_eq rfl rfl))]; exact isometric_of_eq rfl rfl
  | succ k =>
    have e : w true = w false + (k + 1) := (show w false + (k + 1) = w true + 0 from h).symm
    have hb : Nat.ble (w false + (k + 1)) (w false) = false :=
      Squares.ble_false_of_lt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k))
    show Isometric (cond (Nat.ble (w true) (w false)) _ (zneg (up (w true - w false)))) _
    rw [e, hb, Squares.add_sub_left']; exact isometric_refl _

theorem bareRoot_congr {w v : Weight} (h : Isometric w v) : Isometric (bareRoot w) (bareRoot v) :=
  (Gauss.isPM_mag v).elim
    (fun hv => isometric_of_eq (congrArg (· false) ((bareRoot_pos (isometric_trans h hv)).trans (bareRoot_pos hv).symm))
      (congrArg (· true) ((bareRoot_pos (isometric_trans h hv)).trans (bareRoot_pos hv).symm)))
    (fun hv => isometric_trans (bareRoot_neg (isometric_trans h hv)) (isometric_symm (bareRoot_neg hv)))

theorem zneg_zneg_eqv (w : Weight) : Isometric (zneg (zneg w)) w := isometric_of_eq rfl rfl

theorem bareRoot_zneg (v : Weight) : Isometric (bareRoot (zneg v)) (zneg (bareRoot v)) :=
  (Gauss.isPM_mag v).elim
    (fun hv => by rw [bareRoot_pos hv]; exact bareRoot_neg (zneg_congr hv))
    (fun hv => by
      rw [bareRoot_pos (isometric_trans (zneg_congr hv) (zneg_zneg_eqv _))]
      exact isometric_symm (isometric_trans (zneg_congr (bareRoot_neg hv)) (zneg_zneg_eqv _)))

theorem bareRoot_up : ∀ n : Nat, Isometric (bareRoot (up n)) (zneg (zofNat n))
  | 0 => isometric_of_eq rfl rfl
  | n + 1 => by
    cases hn : ev n with
    | true =>
      have e : up (n + 1) = zofNat (n + 2) := by show cond (ev n) _ _ = _; rw [hn]; rfl
      have e' : up (n + 2) = zneg (zofNat (n + 1)) := by show cond (!ev n) _ _ = _; rw [hn]; rfl
      rw [e, bareRoot_pos (isometric_refl _), e']; exact isometric_refl _
    | false =>
      have e : up (n + 1) = zneg (zofNat n) := by show cond (ev n) _ _ = _; rw [hn]; rfl
      rw [e]
      refine isometric_trans (bareRoot_neg (isometric_refl _)) (zneg_congr ?_)
      cases n with
      | zero => exact Bool.noConfusion hn
      | succ k =>
        have hk : ev k = true := by
          have h' : (!ev k) = false := hn
          cases hk : ev k with
          | true => rfl
          | false => rw [hk] at h'; exact Bool.noConfusion h'
        have e' : up (k + 1) = zofNat (k + 2) := by show cond (ev k) _ _ = _; rw [hk]; rfl
        rw [e']; exact isometric_refl _

/-- **Negation of the integers has a square root as a bare map.** -/
theorem bareRoot_mediates : OpMediator Isometric zneg bareRoot :=
  ⟨bareRoot_congr, fun w => (Gauss.isPM_mag w).elim
    (fun h => isometric_trans (by rw [bareRoot_pos h]; exact bareRoot_up _) (isometric_symm (zneg_congr h)))
    (fun h => isometric_trans (bareRoot_congr (bareRoot_neg h)) (isometric_trans (bareRoot_zneg _)
      (isometric_trans (zneg_congr (bareRoot_up _)) (isometric_symm (zneg_congr h)))))⟩

/-- It neither preserves nor reverses the usual order. -/
theorem bareRoot_not_order : ¬ OrderMap zle bareRoot := fun h => no_order_act_int bareRoot ⟨h, bareRoot_mediates⟩

/-! ## 2. Doubling -/

/-- Pairs compared coordinate by coordinate. -/
def Dbl {X : Type u} (r : X → X → Prop) (a b : X × X) : Prop := r a.1 b.1 ∧ r a.2 b.2

theorem dbl_def {X : Type u} (r : X → X → Prop) (a b : X × X) : Dbl r a b = (r a.1 b.1 ∧ r a.2 b.2) := rfl

/-- `e` on both coordinates. -/
def both {X : Type u} (e : X → X) (p : X × X) : X × X := (e p.1, e p.2)

/-- The quarter turn of `e`: `(x, y) ↦ (e y, x)`. -/
def quarter {X : Type u} (e : X → X) (p : X × X) : X × X := (e p.2, p.1)

/-- The quarter turn the other way: `(x, y) ↦ (y, e x)`. -/
def quarter' {X : Type u} (e : X → X) (p : X × X) : X × X := (p.2, e p.1)

theorem both_def {X : Type u} (e : X → X) (x y : X) : both e (x, y) = (e x, e y) := rfl
theorem quarter_def {X : Type u} (e : X → X) (x y : X) : quarter e (x, y) = (e y, x) := rfl
theorem quarter'_def {X : Type u} (e : X → X) (x y : X) : quarter' e (x, y) = (y, e x) := rfl

/-- Twice the quarter turn is `e` on both coordinates, by definition. -/
theorem quarter_quarter {X : Type u} (e : X → X) (p : X × X) : quarter e (quarter e p) = both e p := rfl

/-- **Doubling**: the double hosts an act mediator of every `e` that respects the relation. -/
theorem quarter_mediates {X : Type u} {eqv : X → X → Prop} (refl : ∀ x, eqv x x) {e : X → X}
    (he : ∀ {x y}, eqv x y → eqv (e x) (e y)) : OpMediator (Dbl eqv) (both e) (quarter e) :=
  ⟨fun h => ⟨he h.2, h.1⟩, fun _ => ⟨refl _, refl _⟩⟩

theorem quarter'_mediates {X : Type u} {eqv : X → X → Prop} (refl : ∀ x, eqv x x) {e : X → X}
    (he : ∀ {x y}, eqv x y → eqv (e x) (e y)) : OpMediator (Dbl eqv) (both e) (quarter' e) :=
  ⟨fun h => ⟨h.2, he h.1⟩, fun _ => ⟨refl _, refl _⟩⟩

/-- When `e` is an involution, the two quarter turns undo each other. -/
theorem quarter_inverse {X : Type u} {eqv : X → X → Prop} (refl : ∀ x, eqv x x) {e : X → X}
    (inv : ∀ x, eqv (e (e x)) x) (p : X × X) :
    Dbl eqv (quarter e (quarter' e p)) p ∧ Dbl eqv (quarter' e (quarter e p)) p :=
  ⟨⟨inv _, refl _⟩, ⟨refl _, inv _⟩⟩

/-- **The double's mediator leaves the order**: if `e` does not preserve the order, no map preserving or
reversing the product order is an act mediator on the double. -/
theorem no_order_act_double {X : Type u} {eqv le : X → X → Prop}
    (congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → le x y → le x' y') {e : X → X} {x y : X} (h : le x y)
    (hn : ¬ le (e x) (e y)) (m : X × X → X × X) : ¬ ActIn (OrderMap (Dbl le)) (Dbl eqv) (both e) m :=
  no_order_act (eqv := Dbl eqv) (le := Dbl le) (e := both e) (fun ha hb h => ⟨congr ha.1 hb.1 h.1, congr ha.2 hb.2 h.2⟩)
    (x := (x, x)) (y := (y, y)) ⟨h, h⟩ (fun h' => hn h'.1) m

/-- The quarter turn of `−1` on the reals is multiplication by `i`. -/
theorem quarter_neg_eqv_mul_i (z : Cpx) :
    Cpx.Eqv (Cpx.mul Cpx.i z) ⟨(quarter Real.neg (z.re, z.im)).1, (quarter Real.neg (z.re, z.im)).2⟩ :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (0 * Ring.v 0 + -(1 * Ring.v 1)) (-Ring.v 1) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (0 * Ring.v 1 + 1 * Ring.v 0) (Ring.v 0) rfl⟩

/-- **At every self-doubling** (43) the quarter turn of `−1` is multiplication on the right by the new unit `ℓ`. -/
theorem quarter_neg_eqv_mul_ell {R : Type u} (K : StarRing R) (x : R × R) :
    K.double.eqv (K.double.mul x K.ell) (quarter K.neg x) :=
  ⟨K.trans (K.add_congr (K.mul_zero _) (K.neg_congr (K.trans (K.mul_congr K.conj_one (K.refl _)) (K.one_mul _))))
      (K.zero_add _),
   K.trans (K.add_congr (K.one_mul _) (K.trans (K.mul_congr (K.refl _) K.conj_zero) (K.mul_zero _))) (K.add_zero _)⟩

/-- Pairs of propositions host an act mediator of `¬`. -/
theorem quarter_not : OpMediator (Dbl Iff) (both Not) (quarter Not) :=
  quarter_mediates (fun _ => Iff.rfl) (fun h => ⟨mt h.2, mt h.1⟩)

/-! ## 3. The point after doubling -/

/-- The crossed exchange: `(x, y) ↦ (e y, e x)`. -/
def crossed {X : Type u} (e : X → X) (p : X × X) : X × X := (e p.2, e p.1)

theorem crossed_def {X : Type u} (e : X → X) (x y : X) : crossed e (x, y) = (e y, e x) := rfl

/-- The points of the crossed exchange are the pairs that `e` exchanges. -/
theorem crossed_fixed_iff {X : Type u} (eqv : X → X → Prop) (e : X → X) (x y : X) :
    PointMediator (Dbl eqv) (crossed e) (x, y) ↔ eqv (e y) x ∧ eqv (e x) y := Iff.rfl

/-- `(x, e x)` is one of them exactly when `e` undoes itself at `x`. -/
theorem crossed_fixed_pair_iff {X : Type u} {eqv : X → X → Prop} (refl : ∀ x, eqv x x) (e : X → X) (x : X) :
    PointMediator (Dbl eqv) (crossed e) (x, e x) ↔ eqv (e (e x)) x :=
  ⟨fun h => h.1, fun h => ⟨h, refl _⟩⟩

/-- For `¬`: exactly the `¬¬`-stable propositions. -/
theorem crossed_not_iff (p : Prop) : PointMediator (Dbl Iff) (crossed Not) (p, ¬ p) ↔ (¬¬ p ↔ p) :=
  crossed_fixed_pair_iff (fun _ => Iff.rfl) Not p

/-! ## One negation -/

/-- **One negation.** Let `e` respect the relation and reverse the order, keeping two comparable points
apart. Then no map preserving or reversing the order is an act mediator of `e`; the double hosts one of `e` taken on
both coordinates, which leaves the product order; and if `e` is an involution, every `(x, e x)` is a point mediator of the crossed exchange. -/
theorem one_negation {X : Type u} {eqv le : X → X → Prop} (refl : ∀ x, eqv x x)
    (congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → le x y → le x' y')
    (antisymm : ∀ {x y}, le x y → le y x → eqv x y) {e : X → X} (he : ∀ {x y}, eqv x y → eqv (e x) (e y))
    (rev : ∀ {x y}, le x y → le (e y) (e x)) {x y : X} (h : le x y) (hn : ¬ eqv (e x) (e y)) :
    (∀ m, ¬ ActIn (OrderMap le) eqv e m) ∧
    ActIn (fun m => ¬ OrderMap (Dbl le) m) (Dbl eqv) (both e) (quarter e) ∧
    ((∀ z, eqv (e (e z)) z) → ∀ z, PointMediator (Dbl eqv) (crossed e) (z, e z)) :=
  have hq := quarter_mediates (eqv := eqv) (e := e) refl he
  ⟨no_order_act_of_reverses (eqv := eqv) (le := le) (e := e) congr antisymm rev h hn,
   ⟨fun hm => no_order_act_double (eqv := eqv) (le := le) (e := e) congr h (fun h' => hn (antisymm h' (rev h))) (quarter e) ⟨hm, hq⟩, hq⟩,
   fun inv z => (crossed_fixed_pair_iff (eqv := eqv) refl e z).2 (inv z)⟩

/-- One negation, for `¬` on `Prop`. The points are the stable propositions (`crossed_not_iff`). -/
theorem one_negation_not :
    (∀ m, ¬ OpMediator Iff Not m) ∧ ActIn (fun m => ¬ OrderMap (Dbl (fun p q => p → q)) m) (Dbl Iff) (both Not) (quarter Not) ∧
    ∀ p : Prop, PointMediator (Dbl Iff) (crossed Not) (p, ¬ p) ↔ (¬¬ p ↔ p) :=
  ⟨no_opMediator_not,
   (one_negation (X := Prop) (eqv := Iff) (le := fun p q => p → q) (fun _ => Iff.rfl)
      (fun hx hy h a => hy.1 (h (hx.2 a))) (fun h h' => ⟨h, h'⟩) (e := Not) (fun h => ⟨mt h.2, mt h.1⟩) mt
      (x := False) (y := True) (fun h => h.elim) (fun h => h.1 id trivial)).2.1,
   crossed_not_iff⟩

theorem real_neg_reverses {x y : Real} (h : Real.Le x y) : Real.Le (Real.neg y) (Real.neg x) :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (Ring.v 1 + -Ring.v 0)
    (-Ring.v 0 + -(-Ring.v 1)) rfl) h

/-- One negation, for `−1` on the real line: its double's act mediator is multiplication by `i`
(`quarter_neg_eqv_mul_i`). -/
theorem one_negation_real :
    (∀ m, ¬ ActIn (OrderMap Real.Le) Real.Eqv Real.neg m) ∧
    ActIn (fun m => ¬ OrderMap (Dbl Real.Le) m) (Dbl Real.Eqv) (both Real.neg) (quarter Real.neg) ∧
    ∀ x, PointMediator (Dbl Real.Eqv) (crossed Real.neg) (x, Real.neg x) :=
  have hn : ¬ Real.Eqv (Real.neg Real.zero) (Real.neg Real.one) := fun h => Real.zero_ne_one
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 0 (-(-0)) rfl)
      (Real.eqv_trans (Real.neg_congr h) (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-(-1)) 1 rfl)))
  have ⟨a, b, c⟩ := one_negation (eqv := Real.Eqv) (le := Real.Le) Real.eqv_refl Real.le_congr' Real.le_antisymm' (e := Real.neg) Real.neg_congr
    real_neg_reverses real_zero_le_one hn
  ⟨a, b, c fun z => Ring.eqv_of_check Real.cring (Ring.env Real.cring [z]) (-(-Ring.v 0)) (Ring.v 0) rfl⟩

/-! ## The two middles of the double, compared -/

/-- `¬` on both coordinates has no point. -/
theorem both_not_no_point (p : Prop × Prop) : ¬ PointMediator (Dbl Iff) (both Not) p :=
  fun h => not_iff_not_self p.1 h.1.symm

theorem pair_eq : ∀ {p q : Bool × Bool}, Dbl (fun a b : Bool => a = b) p q → p = q
  | (_, _), (_, _), ⟨h₁, h₂⟩ => by cases h₁; cases h₂; rfl

/-- On pairs of Booleans the crossed exchange of `!` has points but no act, by any map at all: it swaps one
pair, `(false, false)` and `(true, true)`, and fixes the other two. -/
theorem crossed_no_act (m : Bool × Bool → Bool × Bool) :
    ¬ OpMediator (Dbl (fun a b : Bool => a = b)) (crossed not) m := fun h =>
  have k : ∀ p, m (m p) = crossed not p := fun p => pair_eq (h.2 p)
  have a : m (m (false, false)) = (true, true) := k (false, false)
  have b : m (m (true, true)) = (false, false) := k (true, true)
  match hw : m (false, false) with
  | (false, false) => by
    rw [hw, hw] at a; exact Bool.noConfusion (congrArg Prod.fst a)
  | (true, true) => by
    rw [hw] at a; rw [a, a] at b; exact Bool.noConfusion (congrArg Prod.fst b)
  | (false, true) => by
    rw [hw] at a
    have c : m (m (false, true)) = (false, true) := k (false, true)
    rw [a] at c; rw [c, a] at b; exact Bool.noConfusion (congrArg Prod.fst b)
  | (true, false) => by
    rw [hw] at a
    have c : m (m (true, false)) = (true, false) := k (true, false)
    rw [a] at c; rw [c, a] at b; exact Bool.noConfusion (congrArg Prod.fst b)

/-- **For `−1` on the line, one exchange of the double has both middles**: the half turn of the plane fixes
`0` and has the quarter turn, multiplication by `i`, as an act. -/
theorem halfTurn_both_middles :
    PointMediator (Dbl Real.Eqv) (both Real.neg) (Real.zero, Real.zero) ∧
    OpMediator (Dbl Real.Eqv) (both Real.neg) (quarter Real.neg) :=
  ⟨⟨Ring.CRing.neg_zero Real.cring, Ring.CRing.neg_zero Real.cring⟩, quarter_mediates Real.eqv_refl Real.neg_congr⟩

/-- **One negation, for the half turn of the plane**, which reverses the product order. -/
theorem one_negation_halfTurn :
    (∀ m, ¬ ActIn (OrderMap (Dbl Real.Le)) (Dbl Real.Eqv) (both Real.neg) m) ∧
    ActIn (fun m => ¬ OrderMap (Dbl (Dbl Real.Le)) m) (Dbl (Dbl Real.Eqv)) (both (both Real.neg)) (quarter (both Real.neg)) ∧
    ∀ z, PointMediator (Dbl (Dbl Real.Eqv)) (crossed (both Real.neg)) (z, both Real.neg z) :=
  have hn : ¬ Real.Eqv (Real.neg Real.zero) (Real.neg Real.one) := fun h =>
    real_not_one_le_zero (real_neg_reflects (Real.le_of_eqv h))
  have ⟨a, b, c⟩ := one_negation (X := Real × Real) (eqv := Dbl Real.Eqv) (le := Dbl Real.Le) (e := both Real.neg)
    (fun _ => ⟨Real.eqv_refl _, Real.eqv_refl _⟩)
    (fun hx hy h => ⟨Real.le_congr' hx.1 hy.1 h.1, Real.le_congr' hx.2 hy.2 h.2⟩)
    (fun h h' => ⟨Real.le_antisymm' h.1 h'.1, Real.le_antisymm' h.2 h'.2⟩)
    (fun h => ⟨Real.neg_congr h.1, Real.neg_congr h.2⟩) (fun h => ⟨real_neg_reverses h.1, real_neg_reverses h.2⟩)
    (x := (Real.zero, Real.zero)) (y := (Real.one, Real.one)) ⟨real_zero_le_one, real_zero_le_one⟩ (fun h => hn h.1)
  have nn : ∀ x : Real, Real.Eqv (Real.neg (Real.neg x)) x := fun x =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (-(-Ring.v 0)) (Ring.v 0) rfl
  ⟨a, b, c fun z => ⟨nn z.1, nn z.2⟩⟩

/-- Conjugation of the plane, `(x, y) ↦ (x, −y)`, does not preserve the product order either, so it has no
order-respecting act; it does not reverse that order, so `one_negation` does not apply. -/
theorem no_order_act_conj (m : Real × Real → Real × Real) :
    ¬ ActIn (OrderMap (Dbl Real.Le)) (Dbl Real.Eqv) (fun z => (z.1, Real.neg z.2)) m :=
  no_order_act (eqv := Dbl Real.Eqv) (le := Dbl Real.Le) (e := fun z => (z.1, Real.neg z.2))
    (fun hx hy h => ⟨Real.le_congr' hx.1 hy.1 h.1, Real.le_congr' hx.2 hy.2 h.2⟩)
    (x := (Real.zero, Real.zero)) (y := (Real.zero, Real.one)) ⟨Real.le_refl' _, real_zero_le_one⟩
    (fun h => real_not_one_le_zero (real_neg_reflects h.2)) m

end Middle

end Geometry
