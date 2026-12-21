import NumberTheory.«39_TheComplexRegisterIsTheInitialHostOfTheRadialMediator»

/-!
# The order of the reals

Infrastructure for scale addressing on all reals (Paper IV). No axioms.

* **Nonnegativity is not being negative.** `x ≥ 0` (`Real.NonNeg`, module 36) holds exactly when
  `−x` is not positive (`Real.nonNeg_iff_not_pos_neg`); the converse direction decides, at each
  index, a comparison of rationals. Hence nonnegativity respects equality
  (`Real.nonNeg_congr`), positive reals are nonnegative (`Real.nonNeg_of_pos`), and nonnegative
  reals are closed under sums (`Real.nonNeg_add`) and products (`Real.nonNeg_mul`, through square
  roots: `x y = (√x √y)²`).
* **The order** `x ≤ y` (`Real.Le`) is `y − x ≥ 0`, equivalently `¬ y < x`
  (`Real.le_iff_not_lt`). It is reflexive, transitive (by approximate splitting) and
  antisymmetric up to equality (by tightness of apartness); it respects equality, addition and
  multiplication by nonnegative reals, and mixes with `<` as expected.
* **Square roots** are monotone (`Real.sqrt_le_sqrt`) and multiplicative
  (`Real.sqrt_mul`), squaring is strictly monotone on nonnegative reals
  (`Real.mul_self_lt_mul_self`), and `1 ≤ x` gives `1 ≤ √x` (`Real.one_le_sqrt`).
* **Rationals.** The order of the reals extends the order of the rationals
  (`Real.le_ofRat_iff`, `Real.lt_ofRat_iff`).
-/

namespace NumberTheory

open Potentiality Distinction

namespace Real

open SFrac

/-! ## Nonnegativity -/

/-- `x ≥ 0` exactly when `−x` is not positive. The converse direction decides, at each index,
whether `−1/2ⁿ ≤ xₙ`. -/
theorem nonNeg_iff_not_pos_neg (x : Real) : NonNeg x ↔ ¬ Pos (neg x) :=
  ⟨fun h ⟨n, hn⟩ => hn (le_congr (SFrac.eqv_refl _) (SFrac.neg_neg _) (neg_le_neg (h n))),
   fun h n =>
    match decLe (SFrac.neg (dyadic n)) (x.seq n) with
    | isTrue h' => h'
    | isFalse h' =>
      (h ⟨n, fun hle => h' (le_congr (SFrac.eqv_refl _) (SFrac.neg_neg _) (neg_le_neg hle))⟩).elim⟩

/-- Nonnegativity respects equality. -/
theorem nonNeg_congr {x y : Real} (h : Eqv x y) (hx : NonNeg x) : NonNeg y :=
  (nonNeg_iff_not_pos_neg y).2 fun hp =>
    (nonNeg_iff_not_pos_neg x).1 hx (pos_congr (neg_congr (eqv_symm h)) hp)

/-- `0 ≥ 0`. -/
theorem nonNeg_zero : NonNeg zero := nonNeg_ofRat (SFrac.le_refl _)

/-- `1 ≥ 0`. -/
theorem nonNeg_one : NonNeg one := nonNeg_ofRat SFrac.zero_le_one

/-- Positive reals are nonnegative. -/
theorem nonNeg_of_pos {x : Real} (hx : Pos x) : NonNeg x :=
  (nonNeg_iff_not_pos_neg x).2 fun hn => not_pos_zero (pos_congr (add_neg x) (pos_add hx hn))

/-- Nonnegative reals are closed under sums. -/
theorem nonNeg_add {x y : Real} (hx : NonNeg x) (hy : NonNeg y) : NonNeg (add x y) :=
  (nonNeg_iff_not_pos_neg _).2 fun hp =>
    -- −(x + y) > 0 and y ≥ 0 give −x > 0
    (nonNeg_iff_not_pos_neg x).1 hx
      (pos_congr (Ring.eqv_of_check cring (Ring.env cring [x, y])
          (-(Ring.v 0 + Ring.v 1) + Ring.v 1) (-Ring.v 0) rfl)
        (pos_add_nonneg hp hy))

/-- Nonnegative reals are closed under products: `x y = (√x √y)²`. -/
theorem nonNeg_mul {x y : Real} (hx : NonNeg x) (hy : NonNeg y) : NonNeg (mul x y) :=
  let a := sqrt x
  let b := sqrt y
  nonNeg_congr
    (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [a, b])
        ((Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1))
        ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1)) rfl)
      (mul_congr (sqrt_mul_self hx) (sqrt_mul_self hy)))
    (nonNeg_mul_self (mul a b))

/-- A nonnegative real whose negative is nonnegative is `0`. -/
theorem eqv_zero_of_nonNeg_of_nonNeg_neg {x : Real} (h₁ : NonNeg x) (h₂ : NonNeg (neg x)) :
    Eqv x zero :=
  eqv_of_not_apart fun ha => ha.elim
    (fun hlt => (nonNeg_iff_not_pos_neg x).1 h₁
      (pos_congr (Ring.CRing.zero_add cring (neg x)) hlt))
    (fun hgt => (nonNeg_iff_not_pos_neg (neg x)).1 h₂
      (pos_congr (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [x]) (Ring.v 0 - 0)
        (Ring.v 0) rfl) (eqv_symm (Ring.CRing.neg_neg cring x))) hgt))

/-! ## The order -/

/-- `x ≤ y`: `y − x` is nonnegative. -/
def Le (x y : Real) : Prop := NonNeg (add y (neg x))

/-- `Le x y` unfolds to `NonNeg (y − x)`. -/
theorem le_def (x y : Real) : Le x y = NonNeg (add y (neg x)) := rfl

/-- `x ≤ y` exactly when not `y < x`. -/
theorem le_iff_not_lt (x y : Real) : Le x y ↔ ¬ Lt y x :=
  have e : Eqv (neg (add y (neg x))) (add x (neg y)) :=
    Ring.eqv_of_check cring (Ring.env cring [x, y]) (-(Ring.v 1 - Ring.v 0)) (Ring.v 0 - Ring.v 1) rfl
  (nonNeg_iff_not_pos_neg _).trans
    ⟨fun h hp => h (pos_congr (eqv_symm e) hp), fun h hp => h (pos_congr e hp)⟩

theorem not_lt_of_le {x y : Real} (h : Le x y) : ¬ Lt y x := (le_iff_not_lt x y).1 h

theorem le_of_not_lt {x y : Real} (h : ¬ Lt y x) : Le x y := (le_iff_not_lt x y).2 h

/-- `≤` respects equality. -/
theorem le_congr' {x x' y y' : Real} (hx : Eqv x x') (hy : Eqv y y') (h : Le x y) : Le x' y' :=
  le_of_not_lt fun hlt => not_lt_of_le h (lt_congr' (eqv_symm hy) (eqv_symm hx) hlt)

theorem le_refl' (x : Real) : Le x x :=
  le_of_not_lt (lt_irrefl' x)

theorem le_of_eqv {x y : Real} (h : Eqv x y) : Le x y := le_congr' (eqv_refl x) h (le_refl' x)

/-- `≤` is transitive, by approximate splitting. -/
theorem le_trans' {x y z : Real} (h₁ : Le x y) (h₂ : Le y z) : Le x z :=
  le_of_not_lt fun hzx => (lt_or_lt_of_lt hzx y).elim (not_lt_of_le h₂) (not_lt_of_le h₁)

/-- `≤` is antisymmetric up to equality, by tightness. -/
theorem le_antisymm' {x y : Real} (h₁ : Le x y) (h₂ : Le y x) : Eqv x y :=
  eqv_of_not_apart fun ha => ha.elim (not_lt_of_le h₂) (not_lt_of_le h₁)

theorem le_of_lt' {x y : Real} (h : Lt x y) : Le x y :=
  le_of_not_lt fun hyx => lt_irrefl' x (lt_trans' h hyx)

theorem lt_of_lt_of_le' {x y z : Real} (h₁ : Lt x y) (h₂ : Le y z) : Lt x z :=
  (lt_or_lt_of_lt h₁ z).elim id fun hzy => (not_lt_of_le h₂ hzy).elim

theorem lt_of_le_of_lt' {x y z : Real} (h₁ : Le x y) (h₂ : Lt y z) : Lt x z :=
  (lt_or_lt_of_lt h₂ x).elim (fun hyx => (not_lt_of_le h₁ hyx).elim) id

/-- `0 ≤ x` is `x ≥ 0`. -/
theorem le_zero_iff_nonNeg (x : Real) : Le zero x ↔ NonNeg x :=
  have e : Eqv (add x (neg zero)) x :=
    Ring.eqv_of_check cring (Ring.env cring [x]) (Ring.v 0 - 0) (Ring.v 0) rfl
  ⟨nonNeg_congr e, nonNeg_congr (eqv_symm e)⟩

/-- Adding a real preserves `≤`. -/
theorem add_le_add_right' {x y : Real} (z : Real) (h : Le x y) : Le (add x z) (add y z) :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [x, y, z])
    (Ring.v 1 - Ring.v 0) ((Ring.v 1 + Ring.v 2) - (Ring.v 0 + Ring.v 2)) rfl) h

theorem add_le_add' {x y u v : Real} (h₁ : Le x y) (h₂ : Le u v) : Le (add x u) (add y v) :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [x, y, u, v])
    ((Ring.v 1 - Ring.v 0) + (Ring.v 3 - Ring.v 2)) ((Ring.v 1 + Ring.v 3) - (Ring.v 0 + Ring.v 2))
    rfl) (nonNeg_add h₁ h₂)

/-- Multiplying by a nonnegative real preserves `≤`. -/
theorem mul_le_mul_of_nonNeg_left {x y c : Real} (h : Le x y) (hc : NonNeg c) :
    Le (mul c x) (mul c y) :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [x, y, c])
    (Ring.v 2 * (Ring.v 1 - Ring.v 0)) (Ring.v 2 * Ring.v 1 - Ring.v 2 * Ring.v 0) rfl)
    (nonNeg_mul hc h)

/-- Products of reals between `0` and bounds are bounded by the product of the bounds. -/
theorem mul_le_mul' {x y u v : Real} (h₁ : Le x y) (h₂ : Le u v) (hx : NonNeg x) (hv : NonNeg v) :
    Le (mul x u) (mul y v) :=
  -- x u ≤ x v ≤ y v
  le_trans' (mul_le_mul_of_nonNeg_left h₂ hx)
    (le_congr' (Ring.CRing.mul_comm cring v x) (Ring.CRing.mul_comm cring v y)
      (mul_le_mul_of_nonNeg_left h₁ hv))

/-- A real above a nonnegative real is nonnegative. -/
theorem nonNeg_of_le {x y : Real} (hx : NonNeg x) (h : Le x y) : NonNeg y :=
  (le_zero_iff_nonNeg y).1 (le_trans' ((le_zero_iff_nonNeg x).2 hx) h)

/-- A real above a positive real is positive. -/
theorem pos_of_pos_of_le {x y : Real} (hx : Pos x) (h : Le x y) : Pos y :=
  (pos_iff_lt y).2 (lt_of_lt_of_le' ((pos_iff_lt x).1 hx) h)

/-! ## Rationals -/

/-- On rationals, `≤` is the order of the rationals. -/
theorem le_ofRat_iff (p q : SFrac) : Le (ofRat p) (ofRat q) ↔ le p q :=
  ⟨fun h => match decLe p q with
    | isTrue h' => h'
    | isFalse h' =>
      -- q < p: a constant gap, so ofRat q < ofRat p
      (not_lt_of_le h (pos_of_eventually (j := (SFrac.add p (SFrac.neg q)).den) (N := 0)
        fun _ _ => le_congr (SFrac.eqv_refl _)
          (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [p, q]) (Ring.v 0 - Ring.v 1)
            (Ring.v 0 + -Ring.v 1) rfl)
          (dyadic_le (sub_pos_of_lt h')))).elim,
   fun h n => le_trans (SFrac.neg_nonpos (dyadic_nonneg n)) (sub_nonneg_of_le h)⟩

/-- On rationals, `<` is the order of the rationals. -/
theorem lt_ofRat_iff (p q : SFrac) : Lt (ofRat p) (ofRat q) ↔ lt p q :=
  ⟨fun h hle => not_lt_of_le ((le_ofRat_iff q p).2 hle) h,
   fun h => pos_of_eventually (j := (SFrac.add q (SFrac.neg p)).den) (N := 0)
     fun _ _ => le_congr (SFrac.eqv_refl _)
       (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [p, q]) (Ring.v 1 - Ring.v 0)
         (Ring.v 1 + -Ring.v 0) rfl)
       (dyadic_le (sub_pos_of_lt h))⟩

/-! ## Squares and square roots -/

/-- Squaring is strictly monotone on nonnegative reals. -/
theorem mul_self_lt_mul_self {s t : Real} (hs : NonNeg s) (h : Lt s t) :
    Lt (mul s s) (mul t t) :=
  -- t² − s² = (t − s)(t + s), with t − s > 0 and t + s = (t − s) + 2s > 0
  have hpos : Pos (add t s) :=
    pos_congr (Ring.eqv_of_check cring (Ring.env cring [s, t])
      ((Ring.v 1 - Ring.v 0) + (Ring.v 0 + Ring.v 0)) (Ring.v 1 + Ring.v 0) rfl)
      (pos_add_nonneg h (nonNeg_add hs hs))
  pos_congr (Ring.eqv_of_check cring (Ring.env cring [s, t])
    ((Ring.v 1 - Ring.v 0) * (Ring.v 1 + Ring.v 0)) (Ring.v 1 * Ring.v 1 - Ring.v 0 * Ring.v 0) rfl)
    (pos_mul h hpos)

/-- Squaring is monotone on nonnegative reals. -/
theorem mul_self_le_mul_self {s t : Real} (hs : NonNeg s) (h : Le s t) :
    Le (mul s s) (mul t t) :=
  mul_le_mul' h h hs (nonNeg_of_le hs h)

/-- Square roots are monotone. -/
theorem sqrt_le_sqrt {x y : Real} (hx : NonNeg x) (h : Le x y) : Le (sqrt x) (sqrt y) :=
  le_of_not_lt fun hlt =>
    not_lt_of_le h (lt_congr' (sqrt_mul_self (nonNeg_of_le hx h)) (sqrt_mul_self hx)
      (mul_self_lt_mul_self (sqrt_nonneg y) hlt))

/-- Square roots are multiplicative on nonnegative reals. -/
theorem sqrt_mul {x y : Real} (hx : NonNeg x) (hy : NonNeg y) :
    Eqv (sqrt (mul x y)) (mul (sqrt x) (sqrt y)) :=
  let a := sqrt x
  let b := sqrt y
  eqv_of_mul_self_eqv (sqrt_nonneg _) (nonNeg_mul (sqrt_nonneg x) (sqrt_nonneg y))
    (eqv_trans (sqrt_mul_self (nonNeg_mul hx hy))
      (eqv_trans (mul_congr (eqv_symm (sqrt_mul_self hx)) (eqv_symm (sqrt_mul_self hy)))
        (Ring.eqv_of_check cring (Ring.env cring [a, b])
          ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1))
          ((Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1)) rfl)))

/-- `1 ≤ x` gives `1 ≤ √x`. -/
theorem one_le_sqrt {x : Real} (h : Le one x) : Le one (sqrt x) :=
  le_of_not_lt fun hlt =>
    not_lt_of_le h (lt_congr' (sqrt_mul_self (nonNeg_of_le nonNeg_one h)) (mul_one one)
      (mul_self_lt_mul_self (sqrt_nonneg x) hlt))

/-- `√1 = 1`. -/
theorem sqrt_one : Eqv (sqrt one) one :=
  eqv_trans (sqrt_congr (eqv_symm (mul_one one))) (sqrt_mul_self_eqv nonNeg_one)

end Real

end NumberTheory
