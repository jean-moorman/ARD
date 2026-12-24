import Geometry.«53_ASelfRelatingLineIsThePhaseCircle»
import Geometry.«59_TheTetrahedronIsTheFixedPointOfTheExchangeBetweenTheCubeAndTheOctahedron»

/-!
# 75 — Enclosing a center takes corners at both ends of every direction

(Title approved by the author 2026-12-23. Wording for space approved by the author 2026-12-23: "Four is the least number of corners that can hold the
centre inside, and the tetrahedron does it with four." The reading of inside and outside, with the surface counted as outside, approved the same day.)
No axioms.

**Why one more corner than directions.** Take any `d` corners, in `d + 1` directions: it is refuted that no direction runs across every one of them
(`leave`). A direction has two ends, and a centre inside has a corner at each (`both_ends`); those two corners lie at opposite ends, and neither is among
the `d` that lie across. So any `d` corners need two more (`last_direction`), `d + 2` in all; this is how the count is proved (`corners_of_inside`).

Corners are a finite list of points of the space with `d` coordinates (`Vec`, the first `d` coordinates read).

* **Inside** (`Inside`): a whole box around the centre, `|xᵢ| ≤ e` with `e > 0`, consists of convex combinations of the corners.
  This says what the corners reach.
* **Outside** (`Outside`): some direction apart from zero has every corner on the plane across it or behind it. This says what
  bounds the corners. A centre on the surface counts as outside.

**The two readings are the two ends of one alternative.** They exclude each other (`not_both`) and, with at least one direction, are never both
refuted (`not_neither`), so each refuted is the other doubly refuted (`not_outside_iff`, `not_inside_iff`): the pattern of the truth values
in 03 and 06, except that there refuting `True` already gives `False`, and here the double refutation stays (`not_inside_outright`). One of them can always be asserted iff the sign of every real can be decided (`inside_or_outside_iff`), as every
proposition is one of the two ends iff excluded middle holds (`Potentiality.prop_iso_empty_or_unit_iff_em`, 06). Read positively, a centre inside
has, in every direction apart from zero, a corner strictly ahead (`exists_ahead`).

**The least number of corners** is one more than the number of directions (`fewest`; `fewest_all` includes no directions at all). Repeating a corner does not help
(`distinct`). As many corners as directions, or fewer, are never refuted to leave the centre outside (`outside_of_few`). So two on a line, three in a plane, four
in space (`line_plane_space`).

* **The line**: two corners hold the centre iff they lie strictly on opposite sides of it (`line_iff`).
* **Space**: module 59's tetrahedron holds the centre with four (`tet_inside`). The least number is forced and the regular shape is not:
  another four, with two squared edges 2 and 6, does it too (`lopsided`, `edges`); and more corners do no harm (`cons_inside`).

**Doubly refuted** existence is as much as can be had here without deciding something about every real: asserted outright, `leave`, `outside_of_few`,
`reached_or_cut` and the two equivalences would each do so (`leave_outright`, `few_outright`, `farkas_outright`, `not_inside_outright`, `not_outside_outright`).
-/

namespace Geometry

open NumberTheory

namespace Corners

universe u

local infix:50 " ≈ᵣ " => Real.Eqv
local notation "x0" => Ring.v 0
local notation "x1" => Ring.v 1
local notation "x2" => Ring.v 2
local notation "x3" => Ring.v 3
local notation "x4" => Ring.v 4
local notation "x5" => Ring.v 5
local notation "x6" => Ring.v 6

/-- An identity of real polynomials, checked by the normalizer. -/
theorem chk (xs : List Real) (a b : Ring.Expr) (h : Ring.check a b = true) :
    Ring.eval Real.cring (Ring.env Real.cring xs) a ≈ᵣ Ring.eval Real.cring (Ring.env Real.cring xs) b :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring xs) a b h

/-! ## Signs of reals -/

theorem nonNeg_neg_of_le {a : Real} (h : Real.Le a Real.zero) : Real.NonNeg (Real.neg a) :=
  Real.nonNeg_congr (chk [a] (0 + -x0) (-x0) rfl) h

theorem le_of_nonNeg_neg {a : Real} (h : Real.NonNeg (Real.neg a)) : Real.Le a Real.zero :=
  Real.nonNeg_congr (chk [a] (-x0) (0 + -x0) rfl) h

theorem eq_zero {a : Real} (h : Real.NonNeg a) (h' : Real.Le a Real.zero) : a ≈ᵣ Real.zero :=
  Real.eqv_zero_of_nonNeg_of_nonNeg_neg h (nonNeg_neg_of_le h')

theorem not_pos_of_le {a : Real} (h : Real.Le a Real.zero) (p : Real.Pos a) : False :=
  Real.not_lt_of_le h ((Real.pos_iff_lt a).1 p)

theorem le_of_not_pos {a : Real} (h : ¬ Real.Pos a) : Real.Le a Real.zero :=
  Real.le_of_not_lt fun l => h ((Real.pos_iff_lt a).2 l)

theorem le_zero_congr {a b : Real} (e : a ≈ᵣ b) (h : Real.Le a Real.zero) : Real.Le b Real.zero :=
  Real.le_congr' e (Real.eqv_refl _) h

theorem le_zero_of_eqv {a : Real} (e : a ≈ᵣ Real.zero) : Real.Le a Real.zero := Real.le_of_eqv e

theorem add_le_zero {a b : Real} (ha : Real.Le a Real.zero) (hb : Real.Le b Real.zero) : Real.Le (Real.add a b) Real.zero :=
  le_of_nonNeg_neg (Real.nonNeg_congr (chk [a, b] (-x0 + -x1) (-(x0 + x1)) rfl)
    (Real.nonNeg_add (nonNeg_neg_of_le ha) (nonNeg_neg_of_le hb)))

theorem mul_le_zero {k a : Real} (hk : Real.NonNeg k) (ha : Real.Le a Real.zero) : Real.Le (Real.mul k a) Real.zero :=
  le_of_nonNeg_neg (Real.nonNeg_congr (chk [k, a] (x0 * -x1) (-(x0 * x1)) rfl) (Real.nonNeg_mul hk (nonNeg_neg_of_le ha)))

theorem le_zero_of_add {a b : Real} (hb : Real.NonNeg b) (h : Real.Le (Real.add a b) Real.zero) : Real.Le a Real.zero :=
  le_of_nonNeg_neg (Real.nonNeg_congr (chk [a, b] (-(x0 + x1) + x1) (-x0) rfl) (Real.nonNeg_add (nonNeg_neg_of_le h) hb))

theorem one_ne_zero : ¬ Real.one ≈ᵣ Real.zero := fun e =>
  Real.not_apart_of_eqv e (Or.inr ((Real.pos_iff_lt Real.one).1 Real.pos_one))

theorem pos_of_apart {a : Real} (h : Real.NonNeg a) (ha : Real.Apart a Real.zero) : Real.Pos a :=
  ha.elim (fun l => (Real.not_lt_of_le ((Real.le_zero_iff_nonNeg a).2 h) l).elim) (fun l => (Real.pos_iff_lt a).2 l)

theorem pos_neg_of_lt {a : Real} (h : Real.Lt a Real.zero) : Real.Pos (Real.neg a) :=
  Real.pos_congr (chk [a] (0 + -x0) (-x0) rfl) h

theorem apart_of_pos {a : Real} (h : Real.Pos a) : Real.Apart a Real.zero := Or.inr ((Real.pos_iff_lt a).1 h)

theorem apart_of_pos_neg {a : Real} (h : Real.Pos (Real.neg a)) : Real.Apart a Real.zero :=
  Or.inl (Real.pos_congr (chk [a] (-x0) (0 + -x0) rfl) h)

/-- A positive real has a positive inverse. -/
theorem inv_pos {a : Real} (h : Real.Pos a) : ∃ y, Real.Pos y ∧ Real.mul a y ≈ᵣ Real.one :=
  let ⟨y, hy⟩ := Real.exists_inv_of_apart_zero (apart_of_pos h)
  have e : Real.mul (Real.mul a (Real.mul y y)) a ≈ᵣ Real.one :=
    Real.eqv_trans (chk [a, y] (x0 * (x1 * x1) * x0) ((x0 * x1) * (x0 * x1)) rfl)
      (Real.eqv_trans (Real.mul_congr hy hy) (chk [] (1 * 1) 1 rfl))
  ⟨Real.mul a (Real.mul y y),
    pos_of_apart (Real.nonNeg_mul (Real.nonNeg_of_pos h) (Real.nonNeg_mul_self y)) (Real.apart_zero_of_mul_eqv_one e),
    Real.eqv_trans (Real.mul_comm _ _) e⟩

theorem pos_split {a b : Real} (h : Real.Pos (Real.add a b)) : Real.Pos a ∨ Real.Pos b :=
  (Real.lt_or_lt_of_lt ((Real.pos_iff_lt _).1 h) a).elim (fun l => Or.inl ((Real.pos_iff_lt a).2 l))
    (fun l => Or.inr (Real.pos_congr (chk [a, b] (x0 + x1 + -x0) x1 rfl) l))

/-- A nonnegative multiple is positive only if the thing multiplied is. -/
theorem pos_of_mul {k a : Real} (hk : Real.NonNeg k) (h : Real.Pos (Real.mul k a)) : Real.Pos a :=
  let ⟨y, _, hy⟩ := inv_pos h
  have e : Real.mul k (Real.mul a y) ≈ᵣ Real.one := Real.eqv_trans (chk [k, a, y] (x0 * (x1 * x2)) (x0 * x1 * x2) rfl) hy
  let ⟨z, pz, hz⟩ := inv_pos (pos_of_apart hk (Real.apart_zero_of_mul_eqv_one e))
  Real.pos_congr (Real.eqv_trans (chk [k, a, z] (x0 * x1 * x2) (x0 * x2 * x1) rfl)
    (Real.eqv_trans (Real.mul_congr hz (Real.eqv_refl a)) (chk [a] (1 * x0) x0 rfl))) (Real.pos_mul h pz)

/-! ## Vectors with `d` coordinates -/

/-- A vector: its coordinates. Only the first `d` are read in `d` dimensions. -/
abbrev Vec : Type := Nat → Real

/-- The scalar product of the first `d` coordinates. -/
def dot : Nat → Vec → Vec → Real
  | 0, _, _ => Real.zero
  | d + 1, a, b => Real.add (dot d a b) (Real.mul (a d) (b d))

/-- `a + k v`. -/
def ax (a : Vec) (k : Real) (v : Vec) : Vec := fun i => Real.add (a i) (Real.mul k (v i))

/-- `k v`. -/
def sm (k : Real) (v : Vec) : Vec := fun i => Real.mul k (v i)

/-- The vector `v`, with the coordinate `D` replaced by `k`. -/
def ext (v : Vec) (D : Nat) (k : Real) : Vec := fun i => match Nat.decEq i D with
  | isTrue _ => k
  | isFalse _ => v i

/-- The `D`-th axis. -/
def unit (D : Nat) : Vec := ext (fun _ => Real.zero) D Real.one

/-- Its opposite. -/
def back (D : Nat) : Vec := fun i => Real.neg (unit D i)

theorem dot_zero (a b : Vec) : dot 0 a b = Real.zero := rfl
theorem dot_succ (d : Nat) (a b : Vec) : dot (d + 1) a b = Real.add (dot d a b) (Real.mul (a d) (b d)) := rfl

theorem ext_self (v : Vec) (D : Nat) (k : Real) : ext v D k D = k := by
  unfold ext; cases Nat.decEq D D with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim

theorem ext_ne (v : Vec) {i D : Nat} (k : Real) (h : i ≠ D) : ext v D k i = v i := by
  unfold ext; cases Nat.decEq i D with
  | isTrue e => exact (h e).elim
  | isFalse _ => rfl

theorem dot_congr : ∀ (d : Nat) {a a' b b' : Vec}, (∀ i, i < d → a i ≈ᵣ a' i) → (∀ i, i < d → b i ≈ᵣ b' i) →
    dot d a b ≈ᵣ dot d a' b'
  | 0, _, _, _, _, _, _ => Real.eqv_refl _
  | d + 1, _, _, _, _, ha, hb => Real.add_congr
      (dot_congr d (fun i h => ha i (Nat.lt_succ_of_lt h)) (fun i h => hb i (Nat.lt_succ_of_lt h)))
      (Real.mul_congr (ha d (Nat.lt_succ_self d)) (hb d (Nat.lt_succ_self d)))

theorem dot_ax_left : ∀ (d : Nat) (a : Vec) (k : Real) (v b : Vec),
    dot d (ax a k v) b ≈ᵣ Real.add (dot d a b) (Real.mul k (dot d v b))
  | 0, _, k, _, _ => chk [k] 0 (0 + x0 * 0) rfl
  | d + 1, a, k, v, b => Real.eqv_trans (Real.add_congr (dot_ax_left d a k v b) (Real.eqv_refl _))
      (chk [dot d a b, k, dot d v b, a d, v d, b d] (x0 + x1 * x2 + (x3 + x1 * x4) * x5) (x0 + x3 * x5 + x1 * (x2 + x4 * x5)) rfl)

theorem dot_ax_right : ∀ (d : Nat) (a : Vec) (k : Real) (v b : Vec),
    dot d b (ax a k v) ≈ᵣ Real.add (dot d b a) (Real.mul k (dot d b v))
  | 0, _, k, _, _ => chk [k] 0 (0 + x0 * 0) rfl
  | d + 1, a, k, v, b => Real.eqv_trans (Real.add_congr (dot_ax_right d a k v b) (Real.eqv_refl _))
      (chk [dot d b a, k, dot d b v, a d, v d, b d] (x0 + x1 * x2 + x5 * (x3 + x1 * x4)) (x0 + x5 * x3 + x1 * (x2 + x5 * x4)) rfl)

theorem dot_sm_left : ∀ (d : Nat) (k : Real) (v b : Vec), dot d (sm k v) b ≈ᵣ Real.mul k (dot d v b)
  | 0, k, _, _ => chk [k] 0 (x0 * 0) rfl
  | d + 1, k, v, b => Real.eqv_trans (Real.add_congr (dot_sm_left d k v b) (Real.eqv_refl _))
      (chk [k, dot d v b, v d, b d] (x0 * x1 + x0 * x2 * x3) (x0 * (x1 + x2 * x3)) rfl)

theorem dot_sm_right : ∀ (d : Nat) (k : Real) (v b : Vec), dot d b (sm k v) ≈ᵣ Real.mul k (dot d b v)
  | 0, k, _, _ => chk [k] 0 (x0 * 0) rfl
  | d + 1, k, v, b => Real.eqv_trans (Real.add_congr (dot_sm_right d k v b) (Real.eqv_refl _))
      (chk [k, dot d b v, v d, b d] (x0 * x1 + x3 * (x0 * x2)) (x0 * (x1 + x3 * x2)) rfl)

theorem dot_vanish : ∀ (d : Nat) (a : Vec) {b : Vec}, (∀ i, i < d → b i ≈ᵣ Real.zero) → dot d a b ≈ᵣ Real.zero
  | 0, _, _, _ => Real.eqv_refl _
  | d + 1, a, _, h => Real.eqv_trans (Real.add_congr (dot_vanish d a fun i hi => h i (Nat.lt_succ_of_lt hi))
      (Real.mul_congr (Real.eqv_refl _) (h d (Nat.lt_succ_self d)))) (chk [a d] (0 + x0 * 0) 0 rfl)

/-- The scalar product with an axis is that coordinate. -/
theorem dot_unit : ∀ (d : Nat) (a : Vec) {D : Nat}, D < d → dot d a (unit D) ≈ᵣ a D
  | 0, _, D, h => (Nat.not_lt_zero D h).elim
  | d + 1, a, D, h => by
    cases Nat.decEq D d with
    | isTrue e =>
      subst e
      have z : ∀ i, i < D → unit D i ≈ᵣ Real.zero := fun i hi => by
        rw [show unit D i = Real.zero from ext_ne _ _ (Nat.ne_of_lt hi)]; exact Real.eqv_refl _
      have s : unit D D ≈ᵣ Real.one := by rw [show unit D D = Real.one from ext_self _ _ _]; exact Real.eqv_refl _
      exact Real.eqv_trans (Real.add_congr (dot_vanish D a z) (Real.mul_congr (Real.eqv_refl _) s)) (chk [a D] (0 + x0 * 1) x0 rfl)
    | isFalse n =>
      have z : unit D d ≈ᵣ Real.zero := by
        rw [show unit D d = Real.zero from ext_ne _ _ (fun e => n e.symm)]; exact Real.eqv_refl _
      exact Real.eqv_trans (Real.add_congr (dot_unit d a (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) n))
        (Real.mul_congr (Real.eqv_refl _) z)) (chk [a D, a d] (x0 + x1 * 0) x0 rfl)

theorem dot_back (d : Nat) (a : Vec) {D : Nat} (h : D < d) : dot d a (back D) ≈ᵣ Real.neg (a D) :=
  Real.eqv_trans (dot_congr d (fun _ _ => Real.eqv_refl _) fun i _ => chk [unit D i] (-x0) (-1 * x0) rfl)
    (Real.eqv_trans (dot_sm_right d (Real.neg Real.one) (unit D) a)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (dot_unit d a h)) (chk [a D] (-1 * x0) (-x0) rfl)))

theorem dot_self_nonNeg : ∀ (d : Nat) (a : Vec), Real.NonNeg (dot d a a)
  | 0, _ => Real.nonNeg_zero
  | d + 1, a => Real.nonNeg_add (dot_self_nonNeg d a) (Real.nonNeg_mul_self (a d))

/-- A vector of length zero is zero. -/
theorem dot_self_zero : ∀ (d : Nat) {a : Vec}, Real.Le (dot d a a) Real.zero → ∀ i, i < d → a i ≈ᵣ Real.zero
  | 0, _, _, i, hi => (Nat.not_lt_zero i hi).elim
  | d + 1, a, h, i, hi => by
    cases Nat.decEq i d with
    | isTrue e =>
      subst e
      exact Quat.eqv_zero_of_mul_self (eq_zero (Real.nonNeg_mul_self (a i))
        (le_zero_of_add (dot_self_nonNeg i a) (le_zero_congr (Real.add_comm _ _) h)))
    | isFalse n =>
      exact dot_self_zero d (le_zero_of_add (Real.nonNeg_mul_self (a d)) h) i
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) n)

theorem unit_cases (D i : Nat) : unit D i = Real.one ∨ unit D i = Real.zero := by
  cases Nat.decEq i D with
  | isTrue e => subst e; exact Or.inl (ext_self _ _ _)
  | isFalse n => exact Or.inr (ext_ne _ _ n)

/-! ## What the corners reach -/

section Cone

variable {I : Type u}

/-- `x` is a sum of nonnegative multiples of the corners `V c`, `c ∈ l`, whose multipliers add up to `s`. For `s = 1` it is a convex
combination of the corners. -/
def Cone (d : Nat) (V : I → Vec) : List I → Real → Vec → Prop
  | [], s, x => s ≈ᵣ Real.zero ∧ ∀ i, i < d → x i ≈ᵣ Real.zero
  | c :: l, s, x => ∃ k t y, Real.NonNeg k ∧ Cone d V l t y ∧ s ≈ᵣ Real.add k t ∧
      ∀ i, i < d → x i ≈ᵣ Real.add (Real.mul k (V c i)) (y i)

theorem cone_nil (d : Nat) (V : I → Vec) (s : Real) (x : Vec) :
    Cone d V [] s x = (s ≈ᵣ Real.zero ∧ ∀ i, i < d → x i ≈ᵣ Real.zero) := rfl
theorem cone_cons (d : Nat) (V : I → Vec) (c : I) (l : List I) (s : Real) (x : Vec) : Cone d V (c :: l) s x =
    ∃ k t y, Real.NonNeg k ∧ Cone d V l t y ∧ s ≈ᵣ Real.add k t ∧
      ∀ i, i < d → x i ≈ᵣ Real.add (Real.mul k (V c i)) (y i) := rfl

variable {d : Nat} {V : I → Vec}

theorem cone_congr : ∀ {l : List I} {s s' : Real} {x x' : Vec}, s ≈ᵣ s' → (∀ i, i < d → x i ≈ᵣ x' i) →
    Cone d V l s x → Cone d V l s' x'
  | [], _, _, _, _, hs, hx, h => ⟨Real.eqv_trans (Real.eqv_symm hs) h.1, fun i hi => Real.eqv_trans (Real.eqv_symm (hx i hi)) (h.2 i hi)⟩
  | _ :: _, _, _, _, _, hs, hx, ⟨k, t, y, hk, hy, e, f⟩ =>
    ⟨k, t, y, hk, hy, Real.eqv_trans (Real.eqv_symm hs) e, fun i hi => Real.eqv_trans (Real.eqv_symm (hx i hi)) (f i hi)⟩

theorem cone_zero : ∀ l : List I, Cone d V l Real.zero (fun _ => Real.zero)
  | [] => ⟨Real.eqv_refl _, fun _ _ => Real.eqv_refl _⟩
  | c :: l => ⟨Real.zero, Real.zero, fun _ => Real.zero, Real.nonNeg_zero, cone_zero l, chk [] 0 (0 + 0) rfl,
      fun i _ => chk [V c i] 0 (0 * x0 + 0) rfl⟩

theorem cone_ax {k : Real} (hk : Real.NonNeg k) : ∀ {l : List I} {s t : Real} {x y : Vec}, Cone d V l s x → Cone d V l t y →
    Cone d V l (Real.add s (Real.mul k t)) (ax x k y)
  | [], _, _, _, _, h, h' => ⟨Real.eqv_trans (Real.add_congr h.1 (Real.mul_congr (Real.eqv_refl k) h'.1)) (chk [k] (0 + x0 * 0) 0 rfl),
      fun i hi => Real.eqv_trans (Real.add_congr (h.2 i hi) (Real.mul_congr (Real.eqv_refl k) (h'.2 i hi))) (chk [k] (0 + x0 * 0) 0 rfl)⟩
  | c :: _, _, _, _, _, ⟨a, s, x, ha, hx, e, f⟩, ⟨b, t, y, hb, hy, e', f'⟩ =>
    ⟨Real.add a (Real.mul k b), Real.add s (Real.mul k t), ax x k y, Real.nonNeg_add ha (Real.nonNeg_mul hk hb), cone_ax hk hx hy,
      Real.eqv_trans (Real.add_congr e (Real.mul_congr (Real.eqv_refl k) e'))
        (chk [a, s, k, b, t] (x0 + x1 + x2 * (x3 + x4)) (x0 + x2 * x3 + (x1 + x2 * x4)) rfl),
      fun i hi => Real.eqv_trans (Real.add_congr (f i hi) (Real.mul_congr (Real.eqv_refl k) (f' i hi)))
        (chk [a, V c i, x i, k, b, y i] (x0 * x1 + x2 + x3 * (x4 * x1 + x5)) ((x0 + x3 * x4) * x1 + (x2 + x3 * x5)) rfl)⟩

theorem cone_sm {k : Real} (hk : Real.NonNeg k) {l : List I} {s : Real} {x : Vec} (h : Cone d V l s x) :
    Cone d V l (Real.mul k s) (sm k x) :=
  cone_congr (chk [k, s] (0 + x0 * x1) (x0 * x1) rfl) (fun i _ => chk [k, x i] (0 + x0 * x1) (x0 * x1) rfl)
    (cone_ax hk (cone_zero l) h)

/-- Each corner is reached. -/
theorem cone_corner {c : I} : ∀ {l : List I}, c ∈ l → Cone d V l Real.one (V c)
  | b :: l, h => by
    cases h with
    | head => exact ⟨Real.one, Real.zero, fun _ => Real.zero, Real.nonNeg_one, cone_zero l, chk [] 1 (1 + 0) rfl,
        fun i _ => chk [V c i] x0 (1 * x0 + 0) rfl⟩
    | tail _ h => exact ⟨Real.zero, Real.one, V c, Real.nonNeg_zero, cone_corner h, chk [] 1 (0 + 1) rfl,
        fun i _ => chk [V b i, V c i] x1 (0 * x0 + x1) rfl⟩

theorem cone_nonNeg : ∀ {l : List I} {s : Real} {x : Vec}, Cone d V l s x → Real.NonNeg s
  | [], _, _, h => Real.nonNeg_congr (Real.eqv_symm h.1) Real.nonNeg_zero
  | _ :: _, _, _, ⟨_, _, _, hk, hy, e, _⟩ => Real.nonNeg_congr (Real.eqv_symm e) (Real.nonNeg_add hk (cone_nonNeg hy))

/-- Multipliers adding up to nothing reach nothing but the centre. -/
theorem cone_vanish : ∀ {l : List I} {s : Real} {x : Vec}, Cone d V l s x → Real.Le s Real.zero → ∀ i, i < d → x i ≈ᵣ Real.zero
  | [], _, _, h, _, i, hi => h.2 i hi
  | c :: _, _, _, ⟨_, _, _, hk, hy, e, f⟩, hs, i, hi =>
    have hs' := le_zero_congr e hs
    have k0 := eq_zero hk (le_zero_of_add (cone_nonNeg hy) hs')
    have y0 := cone_vanish hy (le_zero_of_add hk (le_zero_congr (Real.add_comm _ _) hs')) i hi
    Real.eqv_trans (f i hi) (Real.eqv_trans (Real.add_congr (Real.mul_congr k0 (Real.eqv_refl _)) y0) (chk [V c i] (0 * x0 + 0) 0 rfl))

theorem dot_step (n : Vec) {x y v : Vec} {k : Real} (f : ∀ i, i < d → x i ≈ᵣ Real.add (Real.mul k (v i)) (y i)) :
    dot d n x ≈ᵣ Real.add (Real.mul k (dot d n v)) (dot d n y) :=
  Real.eqv_trans (dot_congr d (fun _ _ => Real.eqv_refl _) fun i hi => Real.eqv_trans (f i hi) (Real.add_comm _ _))
    (Real.eqv_trans (dot_ax_right d y k v n) (Real.add_comm _ _))

theorem cone_behind (n : Vec) : ∀ {l : List I} {s : Real} {x : Vec}, (∀ c, c ∈ l → Real.Le (dot d n (V c)) Real.zero) →
    Cone d V l s x → Real.Le (dot d n x) Real.zero
  | [], _, _, _, h => le_zero_of_eqv (dot_vanish d n h.2)
  | _ :: _, _, _, hn, ⟨_, _, _, hk, hy, _, f⟩ => le_zero_congr (Real.eqv_symm (dot_step n f))
      (add_le_zero (mul_le_zero hk (hn _ (List.Mem.head _))) (cone_behind n (fun c hc => hn c (List.Mem.tail _ hc)) hy))

theorem cone_ahead (n : Vec) : ∀ {l : List I} {s : Real} {x : Vec}, Cone d V l s x → Real.Pos (dot d n x) →
    ∃ c, c ∈ l ∧ Real.Pos (dot d n (V c))
  | [], _, _, h, hp => (not_pos_of_le (le_zero_of_eqv (dot_vanish d n h.2)) hp).elim
  | c :: _, _, _, ⟨_, _, _, hk, hy, _, f⟩, hp => (pos_split (Real.pos_congr (dot_step n f) hp)).elim
      (fun h => ⟨c, List.Mem.head _, pos_of_mul hk h⟩)
      (fun h => let ⟨c', hc, p⟩ := cone_ahead n hy h; ⟨c', List.Mem.tail _ hc, p⟩)

/-! ## The alternative

`R` is what is being proved, and `Decides R` lets signs of reals be decided on the way to it. For `R = False` this is a theorem
(`decides_false`), so the alternative holds doubly refuted; if signs can always be decided it holds outright. -/

/-- On the way to `R`, the sign of any real may be decided. -/
def Decides (R : Prop) : Prop := ∀ a : Real, ((Real.Le a Real.zero ∨ Real.Pos a) → R) → R

theorem decides_def (R : Prop) : Decides R = ∀ a : Real, ((Real.Le a Real.zero ∨ Real.Pos a) → R) → R := rfl

theorem decides_false : Decides False := fun _ h => h (Or.inl (le_of_not_pos fun p => h (Or.inr p)))

/-- Sliding the corners along `v` until they lie across `n`, and sliding back. -/
theorem cone_slide (n v : Vec) : ∀ {l : List I} {s : Real} {x : Vec}, (∀ c, c ∈ l → Real.Le (dot d n (V c)) Real.zero) →
    Cone d (fun c => ax (V c) (Real.neg (dot d n (V c))) v) l s x → ∃ k, Real.NonNeg k ∧ Cone d V l s (ax x (Real.neg k) v)
  | [], _, _, _, h => ⟨Real.zero, Real.nonNeg_zero, h.1, fun i hi =>
      Real.eqv_trans (Real.add_congr (h.2 i hi) (Real.eqv_refl _)) (chk [v i] (0 + -0 * x0) 0 rfl)⟩
  | c :: _, _, _, hn, ⟨a, t, y, ha, hy, e, f⟩ =>
    let ⟨k, hk, h⟩ := cone_slide n v (fun c hc => hn c (List.Mem.tail _ hc)) hy
    ⟨Real.add k (Real.mul a (Real.neg (dot d n (V c)))),
      Real.nonNeg_add hk (Real.nonNeg_mul ha (nonNeg_neg_of_le (hn c (List.Mem.head _)))), a, t, _, ha, h, e, fun i hi =>
        Real.eqv_trans (Real.add_congr (f i hi) (Real.eqv_refl _))
          (chk [a, V c i, dot d n (V c), v i, y i, k] (x0 * (x1 + -x2 * x3) + x4 + -(x5 + x0 * -x2) * x3) (x0 * x1 + (x4 + -x5 * x3)) rfl)⟩

/-- Turning `m` instead of sliding `a`. -/
theorem dot_slide (m n v a : Vec) :
    dot d (ax m (Real.neg (dot d m v)) n) a ≈ᵣ dot d m (ax a (Real.neg (dot d n a)) v) :=
  Real.eqv_trans (dot_ax_left d m _ n a) (Real.eqv_trans
    (chk [dot d m a, dot d m v, dot d n a] (x0 + -x1 * x2) (x0 + -x2 * x1) rfl) (Real.eqv_symm (dot_ax_right d a _ v m)))

/-- A direction with `v` strictly ahead can be scaled to meet it at one. -/
theorem meet_at_one {l : List I} {n₀ v b : Vec} (hn₀ : ∀ c, c ∈ l → Real.Le (dot d n₀ (V c)) Real.zero) (hb : Real.Pos (dot d n₀ b))
    (hv : Real.Pos (dot d n₀ v)) : ∃ n : Vec, (∀ c, c ∈ l → Real.Le (dot d n (V c)) Real.zero) ∧ Real.Pos (dot d n b) ∧
      dot d n v ≈ᵣ Real.one :=
  let ⟨y, py, hy⟩ := inv_pos hv
  ⟨sm y n₀, fun c hc => le_zero_congr (Real.eqv_symm (dot_sm_left d y n₀ (V c))) (mul_le_zero (Real.nonNeg_of_pos py) (hn₀ c hc)),
    Real.pos_congr (Real.eqv_symm (dot_sm_left d y n₀ b)) (Real.pos_mul py hb),
    Real.eqv_trans (dot_sm_left d y n₀ v) (Real.eqv_trans (Real.mul_comm _ _) hy)⟩

/-- **Reached or cut off** (Farkas' lemma, on the way to anything on the way to which signs of reals may be decided): a point is a sum of nonnegative multiples of the corners, or some direction has it strictly
ahead and every corner on the plane or behind. By induction on the corners. -/
theorem reached_or_cut {R : Prop} (D : Decides R) : ∀ (l : List I) (V : I → Vec) (b : Vec),
    (((∃ s, Cone d V l s b) ∨ ∃ n, (∀ c, c ∈ l → Real.Le (dot d n (V c)) Real.zero) ∧ Real.Pos (dot d n b)) → R) → R
  | [], _, b, k => D (dot d b b) fun h => h.elim
      (fun h => k (Or.inl ⟨Real.zero, Real.eqv_refl _, dot_self_zero d h⟩))
      (fun h => k (Or.inr ⟨b, fun _ hc => (nomatch hc), h⟩))
  | c :: l, V, b, k => reached_or_cut D l V b fun h => h.elim
      (fun ⟨s, h⟩ => k (Or.inl ⟨s, Real.zero, s, b, Real.nonNeg_zero, h, chk [s] x0 (0 + x0) rfl,
        fun i _ => chk [V c i, b i] x1 (0 * x0 + x1) rfl⟩))
      (fun ⟨n₀, hn₀, hb₀⟩ => D (dot d n₀ (V c)) fun h => h.elim
        (fun h => k (Or.inr ⟨n₀, fun _ hc => by
          cases hc with
          | head => exact h
          | tail _ hc => exact hn₀ _ hc, hb₀⟩))
        (fun hv => by
          obtain ⟨n, hn, hb, h1⟩ := meet_at_one hn₀ hb₀ hv
          refine reached_or_cut D l (fun a => ax (V a) (Real.neg (dot d n (V a))) (V c)) (ax b (Real.neg (dot d n b)) (V c)) fun h => ?_
          cases h with
          | inl h =>
            obtain ⟨s, h⟩ := h
            obtain ⟨a, ha, h⟩ := cone_slide n (V c) hn h
            exact k (Or.inl ⟨_, Real.add a (dot d n b), s, _, Real.nonNeg_add ha (Real.nonNeg_of_pos hb), h, Real.eqv_refl _,
              fun i _ => chk [a, dot d n b, V c i, b i] x3 ((x0 + x1) * x2 + (x3 + -x1 * x2 + -x0 * x2)) rfl⟩)
          | inr h =>
            obtain ⟨m, hm, pm⟩ := h
            refine k (Or.inr ⟨ax m (Real.neg (dot d m (V c))) n, fun a ha => ?_, Real.pos_congr (Real.eqv_symm (dot_slide m n (V c) b)) pm⟩)
            cases ha with
            | head => exact le_zero_of_eqv (Real.eqv_trans (dot_ax_left d m _ n (V c)) (Real.eqv_trans
                (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl _) h1)) (chk [dot d m (V c)] (x0 + -x0 * 1) 0 rfl)))
            | tail _ ha => exact le_zero_congr (Real.eqv_symm (dot_slide m n (V c) (V a))) (hm a ha)))

/-! ## Inside and outside -/

/-- Every coordinate of `x` lies between `−e` and `e`. -/
def Box (d : Nat) (e : Real) (x : Vec) : Prop := ∀ i, i < d → Real.Le (Real.neg e) (x i) ∧ Real.Le (x i) e

/-- **The centre is inside**: a box around it consists of convex combinations of the corners. -/
def Inside (d : Nat) (l : List I) (V : I → Vec) : Prop := ∃ e, Real.Pos e ∧ ∀ x, Box d e x → Cone d V l Real.one x

/-- **The centre is outside**, or on the surface: some direction apart from zero has every corner on the plane across it or behind. -/
def Outside (d : Nat) (l : List I) (V : I → Vec) : Prop :=
  ∃ n : Vec, (∀ c, c ∈ l → Real.Le (dot d n (V c)) Real.zero) ∧ ∃ i, i < d ∧ Real.Apart (n i) Real.zero

theorem box_def (d : Nat) (e : Real) (x : Vec) :
    Box d e x = ∀ i, i < d → Real.Le (Real.neg e) (x i) ∧ Real.Le (x i) e := rfl
theorem inside_def (d : Nat) (l : List I) (V : I → Vec) :
    Inside d l V = ∃ e, Real.Pos e ∧ ∀ x, Box d e x → Cone d V l Real.one x := rfl
theorem outside_def (d : Nat) (l : List I) (V : I → Vec) : Outside d l V =
    ∃ n : Vec, (∀ c, c ∈ l → Real.Le (dot d n (V c)) Real.zero) ∧ ∃ i, i < d ∧ Real.Apart (n i) Real.zero := rfl

theorem le_of_sub {a b c : Real} (h : Real.NonNeg c) (e : c ≈ᵣ Real.add b (Real.neg a)) : Real.Le a b := Real.nonNeg_congr e h

theorem within_one {e u : Real} (he : Real.NonNeg e) (h : u = Real.one ∨ u = Real.zero) :
    Real.Le (Real.neg e) (Real.mul e u) ∧ Real.Le (Real.mul e u) e := by
  cases h with
  | inl h => rw [h]; exact ⟨le_of_sub (Real.nonNeg_add he he) (chk [e] (x0 + x0) (x0 * 1 + -(-x0)) rfl),
      le_of_sub Real.nonNeg_zero (chk [e] 0 (x0 + -(x0 * 1)) rfl)⟩
  | inr h => rw [h]; exact ⟨le_of_sub he (chk [e] x0 (x0 * 0 + -(-x0)) rfl), le_of_sub he (chk [e] x0 (x0 + -(x0 * 0)) rfl)⟩

theorem within_neg {e u : Real} (h : Real.Le (Real.neg e) (Real.mul e u) ∧ Real.Le (Real.mul e u) e) :
    Real.Le (Real.neg e) (Real.mul e (Real.neg u)) ∧ Real.Le (Real.mul e (Real.neg u)) e :=
  ⟨Real.nonNeg_congr (chk [e, u] (x0 + -(x0 * x1)) (x0 * -x1 + -(-x0)) rfl) h.2,
    Real.nonNeg_congr (chk [e, u] (x0 * x1 + -(-x0)) (x0 + -(x0 * -x1)) rfl) h.1⟩

theorem box_axis {e : Real} (he : Real.NonNeg e) (D : Nat) : Box d e (sm e (unit D)) ∧ Box d e (sm e (back D)) :=
  ⟨fun i _ => within_one he (unit_cases D i), fun i _ => within_neg (within_one he (unit_cases D i))⟩

/-- **Inside, seen from every direction**: in each direction apart from zero some corner is strictly ahead. -/
theorem exists_ahead {l : List I} (h : Inside d l V) (n : Vec) {D : Nat} (hD : D < d) (ha : Real.Apart (n D) Real.zero) :
    ∃ c, c ∈ l ∧ Real.Pos (dot d n (V c)) := by
  obtain ⟨e, he, H⟩ := h
  have b := box_axis (d := d) (Real.nonNeg_of_pos he) D
  cases ha with
  | inr hp => exact cone_ahead n (H _ b.1) (Real.pos_congr (Real.eqv_symm (Real.eqv_trans (dot_sm_right d e (unit D) n)
      (Real.mul_congr (Real.eqv_refl e) (dot_unit d n hD)))) (Real.pos_mul he ((Real.pos_iff_lt _).2 hp)))
  | inl hm => exact cone_ahead n (H _ b.2) (Real.pos_congr (Real.eqv_symm (Real.eqv_trans (dot_sm_right d e (back D) n)
      (Real.mul_congr (Real.eqv_refl e) (dot_back d n hD)))) (Real.pos_mul he (pos_neg_of_lt hm)))

/-- **A corner at both ends of every direction**: one strictly ahead and one strictly behind. -/
theorem both_ends {l : List I} (h : Inside d l V) (n : Vec) {D : Nat} (hD : D < d) (ha : Real.Apart (n D) Real.zero) :
    (∃ c, c ∈ l ∧ Real.Pos (dot d n (V c))) ∧ ∃ c, c ∈ l ∧ Real.Pos (Real.neg (dot d n (V c))) :=
  have e : ∀ a : Real, Real.mul (Real.neg Real.one) a ≈ᵣ Real.neg a := fun a => chk [a] (-1 * x0) (-x0) rfl
  have ha' : Real.Apart (sm (Real.neg Real.one) n D) Real.zero := ha.elim
    (fun l => apart_of_pos (Real.pos_congr (Real.eqv_symm (e (n D))) (pos_neg_of_lt l)))
    (fun l => apart_of_pos_neg (Real.pos_congr (chk [n D] x0 (-(-1 * x0)) rfl) ((Real.pos_iff_lt (n D)).2 l)))
  ⟨exists_ahead h n hD ha, let ⟨c, hc, p⟩ := exists_ahead h (sm (Real.neg Real.one) n) hD ha'
    ⟨c, hc, Real.pos_congr (Real.eqv_trans (dot_sm_left d (Real.neg Real.one) n (V c)) (e (dot d n (V c)))) p⟩⟩

/-- **Never both.** -/
theorem not_both {l : List I} : ¬ (Inside d l V ∧ Outside d l V) := fun ⟨hi, ⟨n, hn, _, hD, ha⟩⟩ =>
  let ⟨c, hc, hp⟩ := exists_ahead hi n hD ha; not_pos_of_le (hn c hc) hp

theorem half_split (h x a : Real) (hh : Real.add h h ≈ᵣ Real.one) :
    Real.mul (Real.mul (Real.add Real.one (Real.neg x)) h) a ≈ᵣ Real.add a (Real.neg (Real.mul (Real.mul (Real.add Real.one x) h) a)) ∧
    Real.mul (Real.mul (Real.add Real.one x) h) a ≈ᵣ Real.add a (Real.neg (Real.mul (Real.mul (Real.add Real.one (Real.neg x)) h) a)) := by
  have e : a ≈ᵣ Real.mul (Real.add h h) a :=
    Real.eqv_symm (Real.eqv_trans (Real.mul_congr hh (Real.eqv_refl a)) (chk [a] (1 * x0) x0 rfl))
  exact ⟨Real.eqv_symm (Real.eqv_trans (Real.add_congr e (Real.eqv_refl _))
      (chk [h, x, a] ((x0 + x0) * x2 + -((1 + x1) * x0 * x2)) ((1 + -x1) * x0 * x2) rfl)),
    Real.eqv_symm (Real.eqv_trans (Real.add_congr e (Real.eqv_refl _))
      (chk [h, x, a] ((x0 + x0) * x2 + -((1 + -x1) * x0 * x2)) ((1 + x1) * x0 * x2) rfl))⟩

/-- The arithmetic of one more axis: `(1 + x)/2` of the axis and `(1 − x)/2` of its opposite make `x`. -/
theorem axis_mix (h x : Real) (hh : Real.add h h ≈ᵣ Real.one) :
    Real.add (Real.add Real.zero (Real.mul (Real.mul (Real.add Real.one x) h) Real.one))
      (Real.mul (Real.mul (Real.add Real.one (Real.neg x)) h) (Real.neg Real.one)) ≈ᵣ x :=
  Real.eqv_trans (chk [h, x] (0 + (1 + x1) * x0 * 1 + (1 + -x1) * x0 * -1) ((x0 + x0) * x1) rfl)
    (Real.eqv_trans (Real.mul_congr hh (Real.eqv_refl x)) (chk [x] (1 * x0) x0 rfl))

/-- If the axes and their opposites are reached, so is the unit box, with bounded multipliers. -/
theorem cone_box {l : List I} (H : ∀ j, j < d → (∃ a, Cone d V l a (unit j)) ∧ ∃ b, Cone d V l b (back j)) : ∀ k, k ≤ d →
    ∃ A, Real.NonNeg A ∧ ∀ x, Box d Real.one x → ∃ t y, Cone d V l t y ∧ Real.Le t A ∧ (∀ i, i < k → y i ≈ᵣ x i) ∧
      ∀ i, k ≤ i → y i ≈ᵣ Real.zero
  | 0, _ => ⟨Real.zero, Real.nonNeg_zero, fun _ _ => ⟨Real.zero, fun _ => Real.zero, cone_zero l, Real.le_refl' _,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => Real.eqv_refl _⟩⟩
  | k + 1, hk => by
    obtain ⟨A, hA, F⟩ := cone_box H k (Nat.le_of_succ_le hk)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := H k hk
    refine ⟨Real.add (Real.add A a) b, Real.nonNeg_add (Real.nonNeg_add hA (cone_nonNeg ha)) (cone_nonNeg hb), fun x hx => ?_⟩
    obtain ⟨t, y, hy, ht, h1, h2⟩ := F x hx
    obtain ⟨h, hh, nh⟩ : ∃ h, Real.add h h ≈ᵣ Real.one ∧ Real.NonNeg h := ⟨Circle.halfR, Circle.halfR_add_halfR, Circle.nonNeg_halfR⟩
    have hp : Real.NonNeg (Real.mul (Real.add Real.one (x k)) h) := Real.nonNeg_mul
      (Real.nonNeg_congr (chk [x k] (x0 + -(-1)) (1 + x0) rfl) (hx k hk).1) nh
    have hq : Real.NonNeg (Real.mul (Real.add Real.one (Real.neg (x k))) h) := Real.nonNeg_mul (hx k hk).2 nh
    refine ⟨_, _, cone_ax hq (cone_ax hp hy ha) hb,
      Real.add_le_add' (Real.add_le_add' ht (le_of_sub (Real.nonNeg_mul hq (cone_nonNeg ha)) (half_split h (x k) a hh).1))
        (le_of_sub (Real.nonNeg_mul hp (cone_nonNeg hb)) (half_split h (x k) b hh).2), fun i hi => ?_, fun i hi => ?_⟩
    · cases Nat.decEq i k with
      | isTrue e =>
        subst e
        have u1 : unit i i = Real.one := ext_self _ _ _
        show Real.add (Real.add (y i) (Real.mul _ (unit i i))) (Real.mul _ (Real.neg (unit i i))) ≈ᵣ x i
        rw [u1]
        exact Real.eqv_trans (Real.add_congr (Real.add_congr (h2 i (Nat.le_refl i)) (Real.eqv_refl _)) (Real.eqv_refl _)) (axis_mix h (x i) hh)
      | isFalse n =>
        have u0 : unit k i = Real.zero := ext_ne _ _ n
        show Real.add (Real.add (y i) (Real.mul _ (unit k i))) (Real.mul _ (Real.neg (unit k i))) ≈ᵣ x i
        rw [u0]
        exact Real.eqv_trans (chk [y i, Real.mul (Real.add Real.one (x k)) h, Real.mul (Real.add Real.one (Real.neg (x k))) h]
          (x0 + x1 * 0 + x2 * -0) x0 rfl) (h1 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) n))
    · have u0 : unit k i = Real.zero := ext_ne _ _ (fun e => Nat.not_succ_le_self k (e ▸ hi))
      show Real.add (Real.add (y i) (Real.mul _ (unit k i))) (Real.mul _ (Real.neg (unit k i))) ≈ᵣ Real.zero
      rw [u0]
      exact Real.eqv_trans (chk [y i, Real.mul (Real.add Real.one (x k)) h, Real.mul (Real.add Real.one (Real.neg (x k))) h]
        (x0 + x1 * 0 + x2 * -0) x0 rfl) (h2 i (Nat.le_of_succ_le hi))

/-- If the centre is reached with something to spare, and so are the axes and their opposites, the centre is inside. -/
theorem inside_of_axes {l : List I} (Z : ∃ S, Real.Pos S ∧ Cone d V l S (fun _ => Real.zero))
    (H : ∀ j, j < d → (∃ a, Cone d V l a (unit j)) ∧ ∃ b, Cone d V l b (back j)) : Inside d l V := by
  obtain ⟨S, pS, hS⟩ := Z
  obtain ⟨A, hA, F⟩ := cone_box H d (Nat.le_refl d)
  obtain ⟨σ, pσ, hσ⟩ := inv_pos pS
  obtain ⟨B, hB⟩ : ∃ B, B ≈ᵣ Real.add A Real.one := ⟨_, Real.eqv_refl _⟩
  have pB : Real.Pos B := Real.pos_congr (Real.eqv_symm hB)
    (Real.pos_of_pos_of_le Real.pos_one (le_of_sub hA (chk [A] x0 (x0 + 1 + -1) rfl)))
  obtain ⟨g, pg, hg⟩ := inv_pos pB
  have nB := Real.nonNeg_of_pos pB
  refine ⟨g, pg, fun x hx => ?_⟩
  have bx : Box d Real.one (sm B x) := fun i hi =>
    ⟨Real.le_congr' (Real.eqv_trans (chk [B, g] (x0 * -x1) (-(x0 * x1)) rfl) (Real.neg_congr hg)) (Real.eqv_refl _)
        (Real.mul_le_mul_of_nonNeg_left (hx i hi).1 nB),
      Real.le_congr' (Real.eqv_refl _) hg (Real.mul_le_mul_of_nonNeg_left (hx i hi).2 nB)⟩
  obtain ⟨t, y, hy, ht, h1, _⟩ := F _ bx
  have spare : Real.NonNeg (Real.mul (Real.add B (Real.neg t)) σ) := Real.nonNeg_mul
    (Real.nonNeg_congr (Real.eqv_trans (chk [A, t] (x0 + -x1 + 1) (x0 + 1 + -x1) rfl) (Real.add_congr (Real.eqv_symm hB) (Real.eqv_refl _))) (Real.nonNeg_add ht Real.nonNeg_one)) (Real.nonNeg_of_pos pσ)
  refine cone_congr ?_ (fun i hi => ?_) (cone_sm (Real.nonNeg_of_pos pg) (cone_ax spare hy hS))
  · exact Real.eqv_trans (chk [g, t, B, σ, S] (x0 * (x1 + (x2 + -x1) * x3 * x4)) (x0 * (x1 + (x2 + -x1) * (x4 * x3))) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl g) (Real.add_congr (Real.eqv_refl t) (Real.mul_congr (Real.eqv_refl _) hσ)))
        (Real.eqv_trans (chk [g, t, B] (x0 * (x1 + (x2 + -x1) * 1)) (x2 * x0) rfl) hg))
  · exact Real.eqv_trans (Real.mul_congr (Real.eqv_refl g) (Real.add_congr (h1 i hi) (Real.eqv_refl _)))
      (Real.eqv_trans (chk [g, B, x i, Real.mul (Real.add B (Real.neg t)) σ] (x0 * (x1 * x2 + x3 * 0)) (x1 * x0 * x2) rfl)
        (Real.eqv_trans (Real.mul_congr hg (Real.eqv_refl _)) (chk [x i] (1 * x0) x0 rfl)))

theorem forall_or {R : Prop} {P : Nat → Prop} {Q : Prop} : ∀ k : Nat, (∀ i, i < k → ((P i ∨ Q) → R) → R) →
    (((∀ i, i < k → P i) ∨ Q) → R) → R
  | 0, _, f => f (Or.inl fun i hi => (Nat.not_lt_zero i hi).elim)
  | k + 1, h, f => forall_or k (fun i hi => h i (Nat.lt_succ_of_lt hi)) fun a => a.elim
      (fun a => h k (Nat.lt_succ_self k) fun b => b.elim
        (fun b => f (Or.inl fun i hi => match Nat.decEq i k with
          | isTrue e => e ▸ b
          | isFalse n => a i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) n)))
        (fun q => f (Or.inr q)))
      (fun q => f (Or.inr q))

/-- **Inside or outside**, on the way to anything on the way to which signs of reals may be decided. At least one direction. -/
theorem inside_or_outside {R : Prop} (D : Decides R) (d : Nat) (l : List I) (V : I → Vec)
    (f : (Inside (d + 1) l V ∨ Outside (d + 1) l V) → R) : R := by
  refine forall_or (P := fun j => (∃ a, Cone (d + 1) V l a (unit j)) ∧ ∃ b, Cone (d + 1) V l b (back j))
    (Q := Outside (d + 1) l V) (d + 1) (fun j hj g => ?_) fun h => ?_
  · refine reached_or_cut D l V (unit j) fun h => h.elim (fun ha => ?_) fun ⟨n, hn, hp⟩ => g (Or.inr ⟨n, hn, j, hj,
      apart_of_pos (Real.pos_congr (dot_unit (d + 1) n hj) hp)⟩)
    exact reached_or_cut D l V (back j) fun h => h.elim (fun hb => g (Or.inl ⟨ha, hb⟩)) fun ⟨n, hn, hp⟩ => g (Or.inr ⟨n, hn, j, hj,
      apart_of_pos_neg (Real.pos_congr (dot_back (d + 1) n hj) hp)⟩)
  · cases h with
    | inr h => exact f (Or.inr h)
    | inl H =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := H 0 (Nat.zero_lt_succ d)
      refine D a fun h => h.elim (fun h => ?_) fun pa => f (Or.inl (inside_of_axes ⟨_, ?_, cone_congr (Real.eqv_refl _)
        (fun i _ => chk [unit 0 i] (x0 + 1 * -x0) 0 rfl) (cone_ax Real.nonNeg_one ha hb)⟩ H))
      · have z := cone_vanish ha h 0 (Nat.zero_lt_succ d)
        rw [show unit 0 0 = Real.one from ext_self _ _ _] at z
        exact (one_ne_zero z).elim
      · exact Real.pos_of_pos_of_le pa (le_of_sub (cone_nonNeg hb) (chk [a, b] x1 (x0 + 1 * x1 + -x0) rfl))

/-- **Never neither.** -/
theorem not_neither (d : Nat) (l : List I) (V : I → Vec) : ¬ (¬ Inside (d + 1) l V ∧ ¬ Outside (d + 1) l V) := fun ⟨a, b⟩ =>
  inside_or_outside decides_false d l V fun h => h.elim a b

/-- **Not outside is inside, doubly refuted.** -/
theorem not_outside_iff (d : Nat) (l : List I) (V : I → Vec) : ¬ Outside (d + 1) l V ↔ ¬¬ Inside (d + 1) l V :=
  ⟨fun h h' => not_neither d l V ⟨h', h⟩, fun h o => h fun i => not_both ⟨i, o⟩⟩

/-- **Not inside is outside, doubly refuted.** -/
theorem not_inside_iff (d : Nat) (l : List I) (V : I → Vec) : ¬ Inside (d + 1) l V ↔ ¬¬ Outside (d + 1) l V :=
  ⟨fun h h' => not_neither d l V ⟨h, h'⟩, fun h i => h fun o => not_both ⟨i, o⟩⟩

end Cone

/-- The two corners `p` and `q` of the line. -/
def ends (p q : Real) : Bool → Vec
  | false => fun _ => p
  | true => fun _ => q

theorem dot_line (n v : Vec) : dot 1 n v ≈ᵣ Real.mul (n 0) (v 0) := chk [n 0, v 0] (0 + x0 * x1) (x0 * x1) rfl

theorem one_mul (a : Real) : Real.mul Real.one a ≈ᵣ a := chk [a] (1 * x0) x0 rfl
theorem neg_one_mul (a : Real) : Real.mul (Real.neg Real.one) a ≈ᵣ Real.neg a := chk [a] (-1 * x0) (-x0) rfl
theorem mul_one (a : Real) : Real.mul a Real.one ≈ᵣ a := chk [a] (x0 * 1) x0 rfl
theorem neg_neg (a : Real) : Real.neg (Real.neg a) ≈ᵣ a := chk [a] (-(-x0)) x0 rfl

/-- On the line, a centre inside has a corner strictly on each side. -/
theorem line_sides {I : Type u} {l : List I} {V : I → Vec} (h : Inside 1 l V) :
    (∃ c, c ∈ l ∧ Real.Pos (V c 0)) ∧ ∃ c, c ∈ l ∧ Real.Pos (Real.neg (V c 0)) :=
  have a := exists_ahead h (fun _ => Real.one) (Nat.zero_lt_succ 0) (apart_of_pos Real.pos_one)
  have b := exists_ahead h (fun _ => Real.neg Real.one) (Nat.zero_lt_succ 0)
    (apart_of_pos_neg (Real.pos_congr (Real.eqv_symm (neg_neg Real.one)) Real.pos_one))
  ⟨let ⟨c, hc, p⟩ := a; ⟨c, hc, Real.pos_congr (Real.eqv_trans (dot_line (fun _ => Real.one) (V c)) (one_mul (V c 0))) p⟩,
    let ⟨c, hc, p⟩ := b; ⟨c, hc, Real.pos_congr (Real.eqv_trans (dot_line (fun _ => Real.neg Real.one) (V c)) (neg_one_mul (V c 0))) p⟩⟩

theorem not_pos_both {a : Real} (h : Real.Pos a) (h' : Real.Pos (Real.neg a)) : False :=
  not_pos_of_le (le_of_nonNeg_neg (Real.nonNeg_of_pos h')) h

theorem not_pos_neg_one (h : Real.Pos (Real.neg Real.one)) : False := not_pos_both Real.pos_one h

/-- On the line, with the corners `1` and `−a`: outside gives `a ≤ 0`. -/
theorem outside_line {a : Real} (h : Outside 1 [false, true] (ends Real.one (Real.neg a))) : Real.Le a Real.zero := by
  obtain ⟨n, hn, i, hi, ha⟩ := h
  have i0 : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
  subst i0
  have h1 : Real.Le (Real.mul (n 0) Real.one) Real.zero :=
    le_zero_congr (dot_line n (ends Real.one (Real.neg a) false)) (hn false (List.Mem.head _))
  have h2 : Real.Le (Real.mul (n 0) (Real.neg a)) Real.zero :=
    le_zero_congr (dot_line n (ends Real.one (Real.neg a) true)) (hn true (List.Mem.tail _ (List.Mem.head _)))
  refine le_of_not_pos fun pa => ha.elim (fun l => ?_) fun l => ?_
  · exact not_pos_of_le h2 (Real.pos_congr (chk [n 0, a] (-x0 * x1) (x0 * -x1) rfl) (Real.pos_mul (pos_neg_of_lt l) pa))
  · exact not_pos_of_le (le_zero_congr (mul_one (n 0)) h1) ((Real.pos_iff_lt _).2 l)

/-- **One of the two can always be asserted iff the sign of every real can be decided.** -/
theorem inside_or_outside_iff :
    (∀ (I : Type) (d : Nat) (l : List I) (V : I → Vec), Inside (d + 1) l V ∨ Outside (d + 1) l V) ↔
      ∀ a : Real, Real.Le a Real.zero ∨ Real.Pos a :=
  ⟨fun h a => (h Bool 0 [false, true] (ends Real.one (Real.neg a))).elim
    (fun h => let ⟨c, _, p⟩ := (line_sides h).2
      match c, p with
      | true, p => Or.inr (Real.pos_congr (neg_neg a) p)
      | false, p => (not_pos_neg_one p).elim)
    (fun h => Or.inl (outside_line h)),
   fun h _ d l V => inside_or_outside (fun a f => f (h a)) d l V id⟩

/-! ## Few corners leave the centre outside -/

section Few

variable {I : Type u}

theorem zero_or_apart (a : Real) (f : ¬ (a ≈ᵣ Real.zero ∨ Real.Apart a Real.zero)) : False :=
  f (Or.inl (Real.eqv_of_not_apart fun h => f (Or.inr h)))

/-- Doubly refuted: either every corner has `D`-th coordinate `0`, or one that has not can be taken out of the list. -/
theorem take_out (V : I → Vec) (D : Nat) : ∀ l : List I, ¬¬ ((∀ c, c ∈ l → V c D ≈ᵣ Real.zero) ∨
    ∃ (p : I) (l' : List I), l.length = l'.length + 1 ∧ Real.Apart (V p D) Real.zero ∧ ∀ c, c ∈ l → c = p ∨ c ∈ l')
  | [], f => f (Or.inl fun _ hc => nomatch hc)
  | c :: l, f => zero_or_apart (V c D) fun h => h.elim
      (fun h => take_out V D l fun t => t.elim
        (fun t => f (Or.inl fun a ha => by
          cases ha with
          | head => exact h
          | tail _ ha => exact t a ha))
        (fun ⟨p, l', e, hp, hl⟩ => f (Or.inr ⟨p, c :: l', congrArg (· + 1) e, hp, fun a ha => by
          cases ha with
          | head => exact Or.inr (List.Mem.head _)
          | tail _ ha => exact (hl a ha).elim Or.inl fun h => Or.inr (List.Mem.tail _ h)⟩)))
      (fun h => f (Or.inr ⟨c, l, rfl, h, fun a ha => by
        cases ha with
        | head => exact Or.inl rfl
        | tail _ ha => exact Or.inr ha⟩))

theorem dot_ext (v b : Vec) (D : Nat) (k : Real) : dot (D + 1) (ext v D k) b ≈ᵣ Real.add (dot D v b) (Real.mul k (b D)) :=
  Real.add_congr (dot_congr D (fun i hi => by rw [ext_ne v k (Nat.ne_of_lt hi)]; exact Real.eqv_refl _) fun _ _ => Real.eqv_refl _)
    (by rw [ext_self]; exact Real.eqv_refl _)

/-- **Fewer vectors than directions leave a direction across all of them**, doubly refuted (elimination, one coordinate at a time). -/
theorem leave : ∀ (d : Nat) (l : List I) (V : I → Vec), l.length ≤ d →
    ¬¬ ∃ n : Vec, (∀ c, c ∈ l → dot (d + 1) n (V c) ≈ᵣ Real.zero) ∧ ∃ i, i < d + 1 ∧ Real.Apart (n i) Real.zero
  | _, [], _, _, f => f ⟨fun _ => Real.one, fun _ hc => (nomatch hc), 0, Nat.zero_lt_succ _, apart_of_pos Real.pos_one⟩
  | 0, _ :: l, _, h, _ => Nat.not_succ_le_zero l.length h
  | d + 1, c :: l, V, h, f => take_out V (d + 1) (c :: l) fun t => t.elim
      (fun t => f ⟨ext (fun _ => Real.zero) (d + 1) Real.one, fun a ha =>
          Real.eqv_trans (dot_ext _ (V a) (d + 1) Real.one) (Real.eqv_trans (Real.add_congr
            (Real.eqv_trans (dot_congr (d + 1) (a' := sm Real.zero (V a)) (b' := V a) (fun i _ => chk [V a i] 0 (0 * x0) rfl)
              (fun _ _ => Real.eqv_refl _)) (dot_sm_left (d + 1) Real.zero (V a) (V a)))
            (Real.mul_congr (Real.eqv_refl _) (t a ha))) (chk [dot (d + 1) (V a) (V a)] (0 * x0 + 1 * 0) 0 rfl)),
        d + 1, Nat.lt_succ_self _, by rw [ext_self]; exact apart_of_pos Real.pos_one⟩)
      (fun ⟨p, l', e, hp, hl⟩ => by
        obtain ⟨y, hy⟩ := Real.exists_inv_of_apart_zero hp
        refine leave d l' (fun a => ax (V a) (Real.neg (Real.mul (V a (d + 1)) y)) (V p))
          (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq e.symm) h)) fun ⟨n, hn, i, hi, ha⟩ => ?_
        let k := Real.neg (Real.mul (dot (d + 1) n (V p)) y)
        refine f ⟨ext n (d + 1) k, fun a ha => ?_, i, Nat.lt_succ_of_lt hi, by rw [ext_ne n k (Nat.ne_of_lt hi)]; exact ha⟩
        refine Real.eqv_trans (dot_ext n (V a) (d + 1) k) ?_
        cases hl a ha with
        | inl e =>
          rw [e]
          exact Real.eqv_trans (chk [dot (d + 1) n (V p), y, V p (d + 1)] (x0 + -(x0 * x1) * x2) (x0 + -(x0 * (x2 * x1))) rfl)
            (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) hy)))
              (chk [dot (d + 1) n (V p)] (x0 + -(x0 * 1)) 0 rfl))
        | inr ha =>
          exact Real.eqv_trans (chk [dot (d + 1) n (V a), dot (d + 1) n (V p), y, V a (d + 1)] (x0 + -(x1 * x2) * x3) (x0 + -(x3 * x2) * x1) rfl)
            (Real.eqv_trans (Real.eqv_symm (dot_ax_right (d + 1) (V a) _ (V p) n)) (hn a ha)))

/-- **The last direction needs a corner at both ends**: when the centre is inside, in `d + 1` directions, any `d` corners `p` leave,
doubly refuted, a direction across all of them with a corner strictly ahead and one strictly behind. -/
theorem last_direction {d : Nat} {l : List I} {V : I → Vec} (h : Inside (d + 1) l V) (p : List I) (hp : p.length ≤ d) :
    ¬¬ ∃ n : Vec, (∀ c, c ∈ p → dot (d + 1) n (V c) ≈ᵣ Real.zero) ∧ (∃ c, c ∈ l ∧ Real.Pos (dot (d + 1) n (V c))) ∧
      ∃ c, c ∈ l ∧ Real.Pos (Real.neg (dot (d + 1) n (V c))) := fun f =>
  leave d p V hp fun ⟨n, hn, _, hi, ha⟩ => f ⟨n, hn, both_ends h n hi ha⟩

/-- **As many corners as directions, or fewer, never fail to leave the centre outside.** -/
theorem outside_of_few (d : Nat) : ∀ (l : List I) (V : I → Vec), l.length ≤ d + 1 → ¬¬ Outside (d + 1) l V
  | [], _, _, f => f ⟨fun _ => Real.one, fun _ hc => (nomatch hc), 0, Nat.zero_lt_succ _, apart_of_pos Real.pos_one⟩
  | c :: l, V, h, f => leave d l V (Nat.le_of_succ_le_succ h) fun ⟨n, hn, i, hi, ha⟩ =>
      decides_false (dot (d + 1) n (V c)) fun s => s.elim
        (fun s => f ⟨n, fun a h => by
          cases h with
          | head => exact s
          | tail _ h => exact le_zero_of_eqv (hn a h), i, hi, ha⟩)
        (fun s => f ⟨sm (Real.neg Real.one) n, fun a h => by
          refine le_zero_congr (Real.eqv_symm (dot_sm_left (d + 1) _ n (V a))) ?_
          cases h with
          | head => exact le_of_nonNeg_neg (Real.nonNeg_congr (chk [dot (d + 1) n (V c)] x0 (-(-1 * x0)) rfl) (Real.nonNeg_of_pos s))
          | tail _ h => exact le_zero_of_eqv (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (hn a h)) (chk [] (-1 * 0) 0 rfl)),
          i, hi, ha.elim
            (fun l => apart_of_pos (Real.pos_congr (chk [n i] (-x0) (-1 * x0) rfl) (pos_neg_of_lt l)))
            (fun l => apart_of_pos_neg (Real.pos_congr (chk [n i] x0 (-(-1 * x0)) rfl) ((Real.pos_iff_lt _).2 l)))⟩)

/-- **A centre inside needs more corners than there are directions**; it is enough that it is not outside. -/
theorem corners_of_not_outside {d : Nat} {l : List I} {V : I → Vec} (h : ¬ Outside (d + 1) l V) : d + 2 ≤ l.length :=
  (Nat.lt_or_ge l.length (d + 2)).elim (fun k => (outside_of_few d l V (Nat.le_of_lt_succ k) h).elim) id

/-- The same for a centre inside, by the last direction: all corners but one would leave a direction, and that one corner cannot be at both its ends. -/
theorem corners_of_inside {d : Nat} {l : List I} {V : I → Vec} (h : Inside (d + 1) l V) : d + 2 ≤ l.length := by
  refine (Nat.lt_or_ge l.length (d + 2)).elim (fun k => ?_) id
  cases l with
  | nil => exact (last_direction h [] (Nat.zero_le d) fun ⟨_, _, ⟨_, hc, _⟩, _⟩ => nomatch hc).elim
  | cons a p =>
    refine (last_direction h p (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ k)) fun ⟨n, hn, ⟨c, hc, pc⟩, b, hb, pb⟩ => ?_).elim
    have ca : Real.Pos (dot (d + 1) n (V a)) := by
      cases hc with
      | head => exact pc
      | tail _ hc => exact (not_pos_of_le (le_zero_of_eqv (hn c hc)) pc).elim
    cases hb with
    | head => exact not_pos_both ca pb
    | tail _ hb => exact not_pos_of_le (le_zero_of_eqv (Real.eqv_trans (Real.neg_congr (hn b hb)) (chk [] (-0) 0 rfl))) pb

/-- **Repeating a corner does not help**: any list with the same points among its corners has at least as many entries as the bound. -/
theorem distinct {J : Type u} {d : Nat} {l : List I} {V : I → Vec} {l' : List J} {W : J → Vec} (h : Inside (d + 1) l V)
    (m : ∀ c, c ∈ l → ∃ c', c' ∈ l' ∧ ∀ i, i < d + 1 → W c' i ≈ᵣ V c i) : d + 2 ≤ l'.length :=
  corners_of_not_outside (V := W) fun ⟨n, hn, i, hi, ha⟩ => not_both ⟨h, n, fun c hc =>
    let ⟨c', hc', e⟩ := m c hc
    le_zero_congr (dot_congr (d + 1) (fun _ _ => Real.eqv_refl _) e) (hn c' hc'), i, hi, ha⟩

/-- One more corner keeps the centre inside. -/
theorem cons_inside {d : Nat} {l : List I} {V : I → Vec} (c : I) (h : Inside d l V) : Inside d (c :: l) V :=
  let ⟨e, pe, H⟩ := h
  ⟨e, pe, fun x hx => ⟨Real.zero, Real.one, x, Real.nonNeg_zero, H x hx, chk [] 1 (0 + 1) rfl,
    fun i _ => chk [V c i, x i] x1 (0 * x0 + x1) rfl⟩⟩

end Few

/-! ## One more corner than directions is enough -/

/-- `k − 1, …, 1, 0`. -/
def upto : Nat → List Nat
  | 0 => []
  | k + 1 => k :: upto k

theorem upto_length : ∀ k, (upto k).length = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (upto_length k)

/-- The corners `e₀, …, e_{d−1}` and `−(e₀ + … + e_{d−1})`. -/
def corner (d : Nat) (j : Nat) : Vec := match Nat.decEq j d with
  | isTrue _ => fun _ => Real.neg Real.one
  | isFalse _ => unit j

theorem corner_last (d : Nat) : corner d d = fun _ => Real.neg Real.one := by
  unfold corner; cases Nat.decEq d d with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim

theorem corner_ne {d j : Nat} (h : j ≠ d) : corner d j = unit j := by
  unfold corner; cases Nat.decEq j d with
  | isTrue e => exact (h e).elim
  | isFalse _ => rfl

theorem cone_upto {d : Nat} (f : Vec) (hf : ∀ i, Real.NonNeg (f i)) : ∀ k, k ≤ d →
    ∃ t y, Cone d (corner d) (upto k) t y ∧ (∀ i, i < k → y i ≈ᵣ f i) ∧ ∀ i, k ≤ i → y i ≈ᵣ Real.zero
  | 0, _ => ⟨Real.zero, fun _ => Real.zero, cone_zero _, fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => Real.eqv_refl _⟩
  | k + 1, hk => by
    obtain ⟨t, y, hy, h1, h2⟩ := cone_upto f hf k (Nat.le_of_succ_le hk)
    refine ⟨_, fun i => Real.add (Real.mul (f k) (corner d k i)) (y i), ⟨f k, t, y, hf k, hy, Real.eqv_refl _, fun _ _ => Real.eqv_refl _⟩,
      fun i hi => ?_, fun i hi => ?_⟩ <;> rw [corner_ne (Nat.ne_of_lt hk)]
    · show Real.add (Real.mul (f k) (unit k i)) (y i) ≈ᵣ f i
      cases Nat.decEq i k with
      | isTrue e =>
        subst e
        rw [show unit i i = Real.one from ext_self _ _ _]
        exact Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (h2 i (Nat.le_refl i))) (chk [f i] (x0 * 1 + 0) x0 rfl)
      | isFalse n =>
        rw [show unit k i = Real.zero from ext_ne _ _ n]
        exact Real.eqv_trans (chk [f k, y i] (x0 * 0 + x1) x1 rfl) (h1 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) n))
    · show Real.add (Real.mul (f k) (unit k i)) (y i) ≈ᵣ Real.zero
      rw [show unit k i = Real.zero from ext_ne _ _ (fun e => Nat.not_succ_le_self k (e ▸ hi))]
      exact Real.eqv_trans (chk [f k, y i] (x0 * 0 + x1) x1 rfl) (h2 i (Nat.le_of_succ_le hi))

/-- The corners `e₀, …, e_{d−1}, −(e₀ + … + e_{d−1})` reach whatever is `f − a` with `a` and `f` nonnegative. -/
theorem cone_simplex {d : Nat} (a : Real) (ha : Real.NonNeg a) (f : Vec) (hf : ∀ i, Real.NonNeg (f i)) :
    ∃ t, Real.NonNeg t ∧ Cone d (corner d) (upto (d + 1)) (Real.add a t) (fun i => Real.add (Real.neg a) (f i)) :=
  let ⟨t, y, hy, h1, _⟩ := cone_upto f hf d (Nat.le_refl d)
  ⟨t, cone_nonNeg hy, a, t, y, ha, hy, Real.eqv_refl _, fun i hi => by
    rw [corner_last]
    exact Real.add_congr (chk [a] (-x0) (x0 * -1) rfl) (Real.eqv_symm (h1 i hi))⟩

theorem unit_nonNeg (D i : Nat) : Real.NonNeg (unit D i) ∧ Real.NonNeg (Real.add Real.one (Real.neg (unit D i))) := by
  cases unit_cases D i with
  | inl h => rw [h]; exact ⟨Real.nonNeg_one, Real.nonNeg_congr (chk [] 0 (1 + -1) rfl) Real.nonNeg_zero⟩
  | inr h => rw [h]; exact ⟨Real.nonNeg_zero, Real.nonNeg_congr (chk [] 1 (1 + -0) rfl) Real.nonNeg_one⟩

theorem simplex_inside (d : Nat) : Inside d (upto (d + 1)) (corner d) := by
  refine inside_of_axes ?_ fun j _ => ⟨?_, ?_⟩
  · obtain ⟨t, ht, h⟩ := cone_simplex (d := d) Real.one Real.nonNeg_one (fun _ => Real.one) fun _ => Real.nonNeg_one
    exact ⟨_, Real.pos_of_pos_of_le Real.pos_one (le_of_sub ht (chk [t] x0 (1 + x0 + -1) rfl)),
      cone_congr (Real.eqv_refl _) (fun _ _ => chk [] (-1 + 1) 0 rfl) h⟩
  · obtain ⟨t, _, h⟩ := cone_simplex (d := d) Real.zero Real.nonNeg_zero (unit j) fun i => (unit_nonNeg j i).1
    exact ⟨_, cone_congr (Real.eqv_refl _) (fun i _ => chk [unit j i] (-0 + x0) x0 rfl) h⟩
  · obtain ⟨t, _, h⟩ := cone_simplex (d := d) Real.one Real.nonNeg_one (fun i => Real.add Real.one (Real.neg (unit j i)))
      fun i => (unit_nonNeg j i).2
    exact ⟨_, cone_congr (Real.eqv_refl _) (fun i _ => chk [unit j i] (-1 + (1 + -x0)) (-x0) rfl) h⟩

/-- **The least number of corners that hold the centre inside is one more than the number of directions**: none fewer do, and
some that many do. -/
theorem fewest (d : Nat) : (∀ (I : Type u) (l : List I) (V : I → Vec), Inside (d + 1) l V → d + 2 ≤ l.length) ∧
    ∃ (l : List Nat) (V : Nat → Vec), l.length = d + 2 ∧ Inside (d + 1) l V :=
  ⟨fun _ _ _ => corners_of_inside, upto (d + 2), corner (d + 1), upto_length _, simplex_inside (d + 1)⟩

/-- With no directions one corner is still needed, for there to be a convex combination at all. -/
theorem zero_needs {I : Type u} {l : List I} {V : I → Vec} (h : Inside 0 l V) : 1 ≤ l.length := by
  cases l with
  | nil => exact (let ⟨_, _, h⟩ := h; one_ne_zero (h (fun _ => Real.zero) (fun i hi => (Nat.not_lt_zero i hi).elim)).1).elim
  | cons a l => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Repeating a corner does not help, for every number of directions, none included. -/
theorem distinct_all {I J : Type u} : ∀ {d : Nat} {l : List I} {V : I → Vec} {l' : List J} {W : J → Vec}, Inside d l V →
    (∀ c, c ∈ l → ∃ c', c' ∈ l' ∧ ∀ i, i < d → Real.Eqv (W c' i) (V c i)) → d + 1 ≤ l'.length
  | 0, [], _, _, _, h, _ => absurd (zero_needs h) (Nat.not_succ_le_zero 0)
  | 0, a :: _, _, [], _, _, m => let ⟨_, h, _⟩ := m a (List.Mem.head _); nomatch h
  | 0, _ :: _, _, _ :: _, _, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ + 1, _, _, _, _, h, m => distinct h m

/-- The least number is one more than the number of directions, for every number of directions, none included. -/
theorem fewest_all : ∀ d : Nat, (∀ (I : Type u) (l : List I) (V : I → Vec), Inside d l V → d + 1 ≤ l.length) ∧
    ∃ (l : List Nat) (V : Nat → Vec), l.length = d + 1 ∧ Inside d l V
  | 0 => ⟨fun _ _ _ => zero_needs, upto 1, corner 0, rfl, simplex_inside 0⟩
  | d + 1 => fewest d

/-! ## The line -/

theorem inside_line {I : Type u} {l : List I} {V : I → Vec} {a b : I} (ha : a ∈ l) (hb : b ∈ l) (pa : Real.Pos (V a 0))
    (pb : Real.Pos (Real.neg (V b 0))) : Inside 1 l V := by
  obtain ⟨y, py, hy⟩ := inv_pos pa
  obtain ⟨z, pz, hz⟩ := inv_pos pb
  have zero_of : ∀ {i : Nat}, i < 1 → i = 0 := fun hi => Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le _)
  have A : Cone 1 V l (Real.mul y Real.one) (unit 0) := cone_congr (Real.eqv_refl _) (fun i hi => by
    have := zero_of hi; subst this
    exact Real.eqv_trans (Real.mul_comm _ _) hy) (cone_sm (Real.nonNeg_of_pos py) (cone_corner ha))
  have B : Cone 1 V l (Real.mul z Real.one) (back 0) := cone_congr (Real.eqv_refl _) (fun i hi => by
    have := zero_of hi; subst this
    exact Real.eqv_trans (chk [z, V b 0] (x0 * x1) (-(-x1 * x0)) rfl) (Real.neg_congr hz)) (cone_sm (Real.nonNeg_of_pos pz) (cone_corner hb))
  refine inside_of_axes ⟨_, ?_, cone_congr (Real.eqv_refl _) (fun i _ => chk [unit 0 i] (x0 + 1 * -x0) 0 rfl) (cone_ax Real.nonNeg_one A B)⟩
    fun j hj => by have := zero_of hj; subst this; exact ⟨⟨_, A⟩, _, B⟩
  exact Real.pos_congr (chk [y, z] (x0 + x1) (x0 * 1 + 1 * (x1 * 1)) rfl) (Real.pos_add py pz)

/-- **On the line, corners hold the centre iff some corner lies strictly on each side of it.** -/
theorem line_sides_iff {I : Type u} (l : List I) (V : I → Vec) : Inside 1 l V ↔
    (∃ c, c ∈ l ∧ Real.Pos (V c 0)) ∧ ∃ c, c ∈ l ∧ Real.Pos (Real.neg (V c 0)) :=
  ⟨line_sides, fun ⟨⟨_, ha, pa⟩, _, hb, pb⟩ => inside_line ha hb pa pb⟩

/-- **On the line, two corners hold the centre iff they lie strictly on opposite sides of it.** -/
theorem line_iff (p q : Real) : Inside 1 [false, true] (ends p q) ↔
    (Real.Pos p ∧ Real.Pos (Real.neg q)) ∨ (Real.Pos q ∧ Real.Pos (Real.neg p)) := by
  constructor
  · intro h
    obtain ⟨⟨a, _, ha⟩, b, _, hb⟩ := line_sides h
    cases a <;> cases b
    · exact (not_pos_both ha hb).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact (not_pos_both ha hb).elim
  · intro h
    exact h.elim (fun h => inside_line (a := false) (b := true) (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) h.1 h.2)
      (fun h => inside_line (a := true) (b := false) (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) h.1 h.2)

/-! ## Space: the tetrahedron, and a lopsided four -/

/-- A point of module 59, as a vector. -/
def ofV3 (p : Polar.V3) : Vec
  | 0 => p.1
  | 1 => p.2.1
  | _ + 2 => p.2.2

/-- Module 59's sums over a list of corners are among the ones used here. -/
theorem cone_of_hull {I : Type} (V : I → Polar.V3) (w : I → Real) : ∀ l : List I, (∀ i, i ∈ l → Real.NonNeg (w i)) →
    Cone 3 (fun i => ofV3 (V i)) l (Polar.wsum w l) (ofV3 (Polar.vsum w V l))
  | [], _ => ⟨Real.eqv_refl _, fun i _ => match i with
      | 0 => Real.eqv_refl _
      | 1 => Real.eqv_refl _
      | _ + 2 => Real.eqv_refl _⟩
  | c :: l, h => ⟨w c, _, _, h c (List.Mem.head _), cone_of_hull V w l fun i hi => h i (List.Mem.tail _ hi), Real.eqv_refl _,
      fun i _ => match i with
      | 0 => Real.eqv_refl _
      | 1 => Real.eqv_refl _
      | _ + 2 => Real.eqv_refl _⟩

theorem ofV3_congr {x y : Polar.V3} (h : Polar.VEqv x y) : ∀ i, ofV3 x i ≈ᵣ ofV3 y i
  | 0 => h.1
  | 1 => h.2.1
  | _ + 2 => h.2.2

theorem cone_of_hull' {I : Type} {V : I → Polar.V3} {l : List I} {x : Polar.V3} (h : Polar.Hull l V x) :
    Cone 3 (fun i => ofV3 (V i)) l Real.one (ofV3 x) := by
  obtain ⟨w, hw, hs, hx⟩ := h
  have e : ∀ i, i < 3 → ofV3 (Polar.vsum w V l) i ≈ᵣ ofV3 x i := fun i _ => Real.eqv_symm (ofV3_congr hx i)
  exact cone_congr hs e (cone_of_hull V w l hw)

theorem tet_reaches (c : Jitter.Axis) (t : Bool) :
    Cone 3 (fun i => ofV3 (Polar.vert i)) Polar.tIdx Real.one (ofV3 (Polar.ax c t)) :=
  cone_of_hull' ((Polar.inTet_iff_hull (Polar.ax c t)).1 fun s _ => Polar.vert_ax_le s c t)

/-- **The tetrahedron of module 59 holds the centre inside, with four corners.** -/
theorem tet_inside : Inside 3 Polar.tIdx (fun i => ofV3 (Polar.vert i)) := by
  have r := Real.eqv_refl
  have nz : Real.zero ≈ᵣ Real.neg Real.zero := chk [] 0 (-0) rfl
  have F : ∀ (j : Nat) (c : Jitter.Axis), (∀ i, i < 3 → ofV3 (Polar.ax c true) i ≈ᵣ unit j i) →
      (∀ i, i < 3 → ofV3 (Polar.ax c false) i ≈ᵣ back j i) →
      (∃ a, Cone 3 (fun i => ofV3 (Polar.vert i)) Polar.tIdx a (unit j)) ∧ ∃ b, Cone 3 (fun i => ofV3 (Polar.vert i)) Polar.tIdx b (back j) :=
    fun _ c h h' => ⟨⟨_, cone_congr (r _) h (tet_reaches c true)⟩, _, cone_congr (r _) h' (tet_reaches c false)⟩
  have big : ∀ {i : Nat} {P : Prop}, i + 3 < 3 → P := fun h =>
    (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))).elim
  refine inside_of_axes ⟨_, ?_, cone_congr (r _) (fun i _ => ?_) (cone_ax Real.nonNeg_one (tet_reaches .x true) (tet_reaches .x false))⟩ fun j hj => ?_
  · exact Real.pos_congr (chk [] (1 + 1) (1 + 1 * 1) rfl) (Real.pos_add Real.pos_one Real.pos_one)
  · exact match i with
    | 0 => chk [] (1 + 1 * -1) 0 rfl
    | 1 => chk [] (0 + 1 * 0) 0 rfl
    | _ + 2 => chk [] (0 + 1 * 0) 0 rfl
  · exact match j, hj with
    | 0, _ => F 0 .x (fun i hi => match i, hi with | 0, _ => r _ | 1, _ => r _ | 2, _ => r _ | _ + 3, h => big h)
        (fun i hi => match i, hi with | 0, _ => r _ | 1, _ => nz | 2, _ => nz | _ + 3, h => big h)
    | 1, _ => F 1 .y (fun i hi => match i, hi with | 0, _ => r _ | 1, _ => r _ | 2, _ => r _ | _ + 3, h => big h)
        (fun i hi => match i, hi with | 0, _ => nz | 1, _ => r _ | 2, _ => nz | _ + 3, h => big h)
    | 2, _ => F 2 .z (fun i hi => match i, hi with | 0, _ => r _ | 1, _ => r _ | 2, _ => r _ | _ + 3, h => big h)
        (fun i hi => match i, hi with | 0, _ => nz | 1, _ => nz | 2, _ => r _ | _ + 3, h => big h)
    | _ + 3, h => big h

/-- The squared distance of two points of space. -/
def side2 (a b : Vec) : Real := dot 3 (ax a (Real.neg Real.one) b) (ax a (Real.neg Real.one) b)

/-- Two edges of the four corners `e₀, e₁, e₂, −(e₀ + e₁ + e₂)`: squared lengths 2 and 6. -/
theorem edges : side2 (corner 3 0) (corner 3 1) ≈ᵣ Real.add Real.one Real.one ∧
    side2 (corner 3 0) (corner 3 3) ≈ᵣ Real.add (Real.add Real.one Real.one) (Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one)) :=
  ⟨chk [] (0 + (1 + -1 * 0) * (1 + -1 * 0) + (0 + -1 * 1) * (0 + -1 * 1) + (0 + -1 * 0) * (0 + -1 * 0)) (1 + 1) rfl,
   chk [] (0 + (1 + -1 * -1) * (1 + -1 * -1) + (0 + -1 * -1) * (0 + -1 * -1) + (0 + -1 * -1) * (0 + -1 * -1)) (1 + 1 + (1 + 1 + (1 + 1))) rfl⟩

/-- **The regular shape is not forced**: the four corners `e₀, e₁, e₂, −(e₀ + e₁ + e₂)` hold the centre, and their edges are unequal. -/
theorem lopsided : Inside 3 (upto 4) (corner 3) ∧ (upto 4).length = 4 ∧
    ¬ side2 (corner 3 0) (corner 3 1) ≈ᵣ side2 (corner 3 0) (corner 3 3) :=
  have two := Real.pos_add Real.pos_one Real.pos_one
  ⟨simplex_inside 3, rfl, fun h => Real.not_apart_of_eqv (Real.eqv_trans (Real.eqv_symm edges.1) (Real.eqv_trans h edges.2))
    (Or.inl (Real.pos_congr (chk [] (1 + 1 + (1 + 1)) (1 + 1 + (1 + 1 + (1 + 1)) + -(1 + 1)) rfl) (Real.pos_add two two)))⟩

/-- **Two on a line, three in a plane, four in space**: these are the fewest corners that hold the centre inside, and they are enough; in space the
tetrahedron does it. -/
theorem line_plane_space :
    ((∀ (I : Type u) (l : List I) (V : I → Vec), Inside 1 l V → 2 ≤ l.length) ∧
      Inside 1 [false, true] (ends Real.one (Real.neg Real.one))) ∧
    ((∀ (I : Type u) (l : List I) (V : I → Vec), Inside 2 l V → 3 ≤ l.length) ∧ Inside 2 [2, 1, 0] (corner 2)) ∧
    ((∀ (I : Type u) (l : List I) (V : I → Vec), Inside 3 l V → 4 ≤ l.length) ∧
      Polar.tIdx.length = 4 ∧ Inside 3 Polar.tIdx (fun i => ofV3 (Polar.vert i))) :=
  ⟨⟨(fewest 0).1, (line_iff _ _).2 (Or.inl ⟨Real.pos_one, Real.pos_congr (chk [] 1 (-(-1)) rfl) Real.pos_one⟩)⟩,
    ⟨(fewest 1).1, simplex_inside 2⟩, (fewest 2).1, rfl, tet_inside⟩

/-! ## Why the double refutations stay -/

/-- **The converse of `exists_ahead`, doubly refuted**: a corner strictly ahead in every direction apart from zero. -/
theorem ahead_converse {I : Type u} (d : Nat) (l : List I) (V : I → Vec)
    (h : ∀ n : Vec, (∃ i, i < d + 1 ∧ Real.Apart (n i) Real.zero) → ∃ c, c ∈ l ∧ Real.Pos (dot (d + 1) n (V c))) :
    ¬¬ Inside (d + 1) l V :=
  (not_outside_iff d l V).1 fun ⟨n, hn, ha⟩ => let ⟨c, hc, p⟩ := h n ha; not_pos_of_le (hn c hc) p

/-- With no directions and no corners both readings are refuted; hence `d + 1` in `not_neither`. -/
theorem zero_neither (V : Nat → Vec) : ¬ Inside 0 [] V ∧ ¬ Outside 0 [] V :=
  ⟨fun ⟨_, _, h⟩ => one_ne_zero (h (fun _ => Real.zero) (fun i hi => (Nat.not_lt_zero i hi).elim)).1,
   fun ⟨_, _, i, hi, _⟩ => Nat.not_lt_zero i hi⟩

theorem one_corner {a : Real} (h : Outside 1 [()] (fun _ _ => a)) : Real.Le a Real.zero ∨ Real.Le Real.zero a := by
  obtain ⟨n, hn, i, hi, ha⟩ := h
  have i0 : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
  subst i0
  have h1 : Real.Le (Real.mul (n 0) a) Real.zero := le_zero_congr (dot_line n (fun _ => a)) (hn () (List.Mem.head _))
  refine ha.elim (fun l => Or.inr ?_) fun l => Or.inl ?_
  · refine Real.le_of_not_lt fun q => ?_
    have : Real.Pos (Real.neg a) := pos_neg_of_lt q
    exact not_pos_of_le h1 (Real.pos_congr (chk [n 0, a] (-x0 * -x1) (x0 * x1) rfl) (Real.pos_mul (pos_neg_of_lt l) this))
  · exact le_of_not_pos fun q => not_pos_of_le h1 (Real.pos_mul ((Real.pos_iff_lt _).2 l) q)

/-- `outside_of_few` outright, already on the line, would give `a ≤ 0` or `0 ≤ a` for every real. -/
theorem few_outright (H : ∀ (l : List Unit) (V : Unit → Vec), l.length ≤ 1 → Outside 1 l V) : ∀ a : Real, Real.Le a Real.zero ∨ Real.Le Real.zero a :=
  fun a => one_corner (H [()] (fun _ _ => a) (Nat.le_refl 1))

/-- So would "not inside, therefore outside". -/
theorem not_inside_outright (H : ∀ (l : List Unit) (V : Unit → Vec), ¬ Inside 1 l V → Outside 1 l V) : ∀ a : Real, Real.Le a Real.zero ∨ Real.Le Real.zero a :=
  fun _ => one_corner (H [()] _ fun h => Nat.not_succ_le_self 1 (corners_of_inside h))

/-- "Not outside, therefore inside" would make every real that is not `≤ 0` positive. -/
theorem not_outside_outright (H : ∀ (l : List Bool) (V : Bool → Vec), ¬ Outside 1 l V → Inside 1 l V) (a : Real)
    (h : ¬ Real.Le a Real.zero) : Real.Pos a :=
  ((line_iff _ _).1 (H [false, true] (ends Real.one (Real.neg a)) fun o => h (outside_line o))).elim
    (fun h => Real.pos_congr (neg_neg a) h.2) (fun h => (not_pos_neg_one h.2).elim)

/-- `leave` outright, already in the plane, would give `a ≤ 0` or `0 ≤ a` for every real. -/
theorem leave_outright (H : ∀ (l : List Unit) (V : Unit → Vec), l.length ≤ 1 →
    ∃ n : Vec, (∀ c, c ∈ l → dot 2 n (V c) ≈ᵣ Real.zero) ∧ ∃ i, i < 2 ∧ Real.Apart (n i) Real.zero) : ∀ a : Real, Real.Le a Real.zero ∨ Real.Le Real.zero a := by
  intro a
  let r := Real.sqrt (Real.mul a a)
  have hr : Real.mul r r ≈ᵣ Real.mul a a := Real.sqrt_mul_self (Real.nonNeg_mul_self a)
  have nr : Real.NonNeg r := Real.sqrt_nonneg _
  let v : Vec := fun i => match i with | 0 => Real.add r a | _ + 1 => Real.add r (Real.neg a)
  obtain ⟨n, hn, i, hi, ha⟩ := H [()] (fun _ => v) (Nat.le_refl 1)
  have e := hn () (List.Mem.head _)
  have e' : Real.add (Real.mul (n 0) (Real.add r a)) (Real.mul (n 1) (Real.add r (Real.neg a))) ≈ᵣ Real.zero :=
    Real.eqv_trans (chk [n 0, Real.add r a, n 1, Real.add r (Real.neg a)] (x0 * x1 + x2 * Ring.v 3) (0 + x0 * x1 + x2 * Ring.v 3) rfl) e
  have z : Real.add (Real.mul r r) (Real.neg (Real.mul a a)) ≈ᵣ Real.zero :=
    Real.eqv_trans (Real.add_congr hr (Real.eqv_refl _)) (chk [a] (x0 * x0 + -(x0 * x0)) 0 rfl)
  have kill : ∀ {m s : Real}, Real.Apart m Real.zero → Real.mul m (Real.mul s s) ≈ᵣ Real.zero → s ≈ᵣ Real.zero := fun {m s} hm h => by
    obtain ⟨y, hy⟩ := Real.exists_inv_of_apart_zero hm
    refine Quat.eqv_zero_of_mul_self (Real.eqv_trans ?_ (Real.eqv_trans (Real.mul_congr (Real.eqv_refl y) h) (chk [y] (x0 * 0) 0 rfl)))
    exact Real.eqv_symm (Real.eqv_trans (chk [y, m, s] (x0 * (x1 * (x2 * x2))) (x1 * x0 * (x2 * x2)) rfl)
      (Real.eqv_trans (Real.mul_congr hy (Real.eqv_refl _)) (chk [s] (1 * (x0 * x0)) (x0 * x0) rfl)))
  have i01 : i = 0 ∨ i = 1 := by
    cases i with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (congrArg (· + 1) (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.zero_le k)))
  cases i01 with
  | inl q =>
    subst q
    have := kill (s := Real.add r a) ha (Real.eqv_trans (chk [n 0, r, a, n 1]
      (x0 * ((x1 + x2) * (x1 + x2))) ((x0 * (x1 + x2) + Ring.v 3 * (x1 + -x2)) * (x1 + x2) + -(Ring.v 3 * (x1 * x1 + -(x2 * x2)))) rfl)
      (Real.eqv_trans (Real.add_congr (Real.mul_congr e' (Real.eqv_refl _)) (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) z)))
        (chk [Real.add r a, n 1] (0 * x0 + -(x1 * 0)) 0 rfl)))
    exact Or.inl (le_zero_of_add nr (le_zero_congr (Real.add_comm _ _) (le_zero_of_eqv this)))
  | inr q =>
    subst q
    have := kill (s := Real.add r (Real.neg a)) ha (Real.eqv_trans (chk [n 0, r, a, n 1]
      (Ring.v 3 * ((x1 + -x2) * (x1 + -x2))) ((x0 * (x1 + x2) + Ring.v 3 * (x1 + -x2)) * (x1 + -x2) + -(x0 * (x1 * x1 + -(x2 * x2)))) rfl)
      (Real.eqv_trans (Real.add_congr (Real.mul_congr e' (Real.eqv_refl _)) (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) z)))
        (chk [Real.add r (Real.neg a), n 0] (0 * x0 + -(x1 * 0)) 0 rfl)))
    have k : Real.Le (Real.neg a) Real.zero := le_zero_of_add nr (le_zero_congr (Real.add_comm _ _) (le_zero_of_eqv this))
    exact Or.inr ((Real.le_zero_iff_nonNeg a).2 (Real.nonNeg_congr (neg_neg a) (nonNeg_neg_of_le k)))

/-- `reached_or_cut` outright, already on the line, would decide the sign of every real. -/
theorem farkas_outright (H : ∀ (l : List Unit) (V : Unit → Vec) (b : Vec), (∃ s, Cone 1 V l s b) ∨
    ∃ n, (∀ c, c ∈ l → Real.Le (dot 1 n (V c)) Real.zero) ∧ Real.Pos (dot 1 n b)) (a : Real) :
    Real.Pos a ∨ Real.Le a Real.zero :=
  (H [()] (fun _ _ => a) (fun _ => Real.one)).elim
    (fun ⟨_, h⟩ => Or.inl (
      let ⟨_, _, p⟩ := cone_ahead (fun _ => Real.one) h (Real.pos_congr (chk [] 1 (0 + 1 * 1) rfl) Real.pos_one)
      Real.pos_congr (chk [a] (0 + 1 * x0) x0 rfl) p))
    (fun ⟨n, hn, p⟩ => Or.inr (le_of_not_pos fun q => not_pos_of_le (hn () (List.Mem.head _))
      (Real.pos_congr (chk [n 0, a] ((0 + x0 * 1) * x1) (0 + x0 * x1) rfl) (Real.pos_mul p q))))

end Corners

end Geometry
