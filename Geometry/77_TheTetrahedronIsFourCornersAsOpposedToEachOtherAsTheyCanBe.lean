import Geometry.«72_AQuaternionRotatesSpaceByTwiceItsAngle»
import Geometry.«75_EnclosingACenterTakesCornersAtBothEndsOfEveryDirection»

/-!
# 77 — The tetrahedron is four corners as opposed to each other as they can be

(Title and readings approved by the author 2026-12-23.) No axioms.

Two corners of one length can be exact opposites: each the negative of the other. Three or more corners of positive length cannot all be opposite to each other
(`Opposed.not_all_opposite`). This module says how opposed they can all be, and that in space the answer is the tetrahedron. *Opposed* is measured by the scalar product: the more negative,
the more opposed.

* **The bound** (`Opposed.no_more`, `Opposed.optimal`): among `m + 1` corners of squared length `r` (`m ≥ 1`), in any number of directions, the pairs cannot all have scalar product below
  `−r/m`, and no common bound on them is lower. For length one: `−1` for two corners, `−1/2` for three, `−1/3` for four.
* **At the bound they cancel** (`Opposed.cancel`): if every pair has scalar product at most `−r/m` (`AsOpposed`), every pair has exactly that, and the corners add up to
  zero. For two corners this says that each is the negative of the other (`Opposed.two_are_negatives`; on the line, exactly that, `Opposed.line_iff'`).
* **Where the bound is reached**: on the line by two, `1` and `−1`; in the plane by three, a regular triangle; in space by four (`Opposed.line_opposed`, `Opposed.plane_opposed`, `Opposed.tc_four`). *As
  opposed as they can be* means reaching the bound. With fewer directions it need not be reached: three corners on a line and four in a plane do not reach it (`Opposed.line_three_not`,
  `Opposed.plane_four_not`), and nothing is said about what is best there. That the triangle is the only one up to turning is not proved here.
* **In space the four are the tetrahedron, turned and scaled** (`Opposed.any_length_pos`): four corners of positive length are as opposed as they can be exactly when they are a positive multiple of what a rotation of
  space makes of the tetrahedron's corners (`Opposed.tc_vertex`: those of 60 and 68), in their order or with the last two exchanged. The two orders exclude each other (`Opposed.exclusive_pos`; with
  negative multiples allowed both would hold, `Opposed.both_orders`), and which one holds is decided at the length of `(1, 1, 1)` (`Opposed.which`). As a set they are the turned tetrahedron (`Opposed.set_form`).
* **They hold the centre inside** (`Opposed.Four.inside`), in the sense of 75, where four corners in general need not be regular (`Corners.lopsided`).
-/

namespace Geometry
open NumberTheory
namespace Opposed
open Corners

/-! ## Any number of corners, in any space -/

/-- The sum of the first `n` values. -/
def total (f : Nat → Real) : Nat → Real
  | 0 => Real.zero
  | n + 1 => Real.add (total f n) (f n)

/-- The sum of the first `n` corners. -/
def sumV (V : Nat → Vec) : Nat → Vec
  | 0 => fun _ => Real.zero
  | n + 1 => ax (sumV V n) Real.one (V n)

theorem total_nonpos {f : Nat → Real} : ∀ n, (∀ i, i < n → Real.Le (f i) Real.zero) → Real.Le (total f n) Real.zero
  | 0, _ => Real.le_refl' _
  | n + 1, h => add_le_zero (total_nonpos n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

/-- If all terms but the `j`-th are at most `0`, the sum is at most the `j`-th; and if it is not less, they are all `0`. -/
theorem total_le {f : Nat → Real} {j : Nat} : ∀ n, j < n → (∀ i, i < n → i ≠ j → Real.Le (f i) Real.zero) →
    Real.Le (total f n) (f j) ∧ (Real.Le (f j) (total f n) → ∀ i, i < n → i ≠ j → Real.Eqv (f i) Real.zero)
  | 0, hj, _ => (Nat.not_lt_zero j hj).elim
  | n + 1, hj, h => by
    have le0 : ∀ {a b : Real}, Real.Le a Real.zero → Real.Le b Real.zero → Real.Le Real.zero (Real.add a b) →
        Real.Eqv a Real.zero ∧ Real.Eqv b Real.zero := fun {a b} ha hb hs => by
      have ha' := nonNeg_neg_of_le ha
      have hb' := nonNeg_neg_of_le hb
      have s := (Real.le_zero_iff_nonNeg _).1 hs
      exact ⟨Real.eqv_zero_of_nonNeg_of_nonNeg_neg (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b])
          (Ring.v 0 + Ring.v 1 + -Ring.v 1) (Ring.v 0) rfl) (Real.nonNeg_add s hb')) ha',
        Real.eqv_zero_of_nonNeg_of_nonNeg_neg (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b])
          (Ring.v 0 + Ring.v 1 + -Ring.v 0) (Ring.v 1) rfl) (Real.nonNeg_add s ha')) hb'⟩
    cases Nat.decEq j n with
    | isTrue e =>
      subst e
      have low : ∀ i, i < j → Real.Le (f i) Real.zero := fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)
      have t := total_nonpos j low
      refine ⟨le_of_sub (nonNeg_neg_of_le t) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [total f j, f j])
        (-Ring.v 0) (Ring.v 1 + -(Ring.v 0 + Ring.v 1)) rfl), fun hs i hi ne => ?_⟩
      have t0 : Real.Le Real.zero (total f j) := le_of_sub hs (Ring.eqv_of_check Real.cring (Ring.env Real.cring [total f j, f j])
        (Ring.v 0 + Ring.v 1 + -Ring.v 1) (Ring.v 0 + -0) rfl)
      have hi' : i < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) ne
      exact all_zero j low t0 i hi'
    | isFalse ne =>
      have hj' : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) ne
      have hn := h n (Nat.lt_succ_self n) (fun e => ne e.symm)
      obtain ⟨a, b⟩ := total_le n hj' fun i hi => h i (Nat.lt_succ_of_lt hi)
      refine ⟨Real.le_congr' (Real.eqv_refl _) (Ring.CRing.add_zero Real.cring _) (Real.add_le_add' a hn), fun hs i hi hij => ?_⟩
      have da : Real.Le (Real.add (total f n) (Real.neg (f j))) Real.zero := le_of_sub a (Ring.eqv_of_check Real.cring (Ring.env Real.cring [total f n, f j])
        (Ring.v 1 + -Ring.v 0) (0 + -(Ring.v 0 + -Ring.v 1)) rfl)
      have z := le0 da hn (le_of_sub hs (Ring.eqv_of_check Real.cring (Ring.env Real.cring [total f n, f j, f n])
        (Ring.v 0 + Ring.v 2 + -Ring.v 1) (Ring.v 0 + -Ring.v 1 + Ring.v 2 + -0) rfl))
      cases Nat.decEq i n with
      | isTrue e => rw [e]; exact z.2
      | isFalse hin =>
        exact b (le_of_sub ((Real.nonNeg_congr (Real.eqv_symm z.1) Real.nonNeg_zero)) (Real.eqv_refl _)) i
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hin) hij
where
  /-- Terms at most `0` with a sum at least `0` are all `0`. -/
  all_zero {f : Nat → Real} : ∀ n, (∀ i, i < n → Real.Le (f i) Real.zero) → Real.Le Real.zero (total f n) → ∀ i, i < n → Real.Eqv (f i) Real.zero
    | 0, _, _, i, hi => (Nat.not_lt_zero i hi).elim
    | n + 1, h, hs, i, hi => by
      have t := total_nonpos n fun i hi => h i (Nat.lt_succ_of_lt hi)
      have hn := h n (Nat.lt_succ_self n)
      have s := (Real.le_zero_iff_nonNeg _).1 hs
      cases Nat.decEq i n with
      | isTrue e =>
        rw [e]
        exact Real.eqv_zero_of_nonNeg_of_nonNeg_neg (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [total f n, f n])
          (Ring.v 0 + Ring.v 1 + -Ring.v 0) (Ring.v 1) rfl) (Real.nonNeg_add s (nonNeg_neg_of_le t))) (nonNeg_neg_of_le hn)
      | isFalse ne =>
        exact all_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)) ((Real.le_zero_iff_nonNeg _).2
          (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [total f n, f n])
            (Ring.v 0 + Ring.v 1 + -Ring.v 1) (Ring.v 0) rfl) (Real.nonNeg_add s (nonNeg_neg_of_le hn)))) i
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) ne)

theorem dot_comm : ∀ (d : Nat) (a b : Vec), Real.Eqv (dot d a b) (dot d b a)
  | 0, _, _ => Real.eqv_refl _
  | d + 1, a, b => Real.add_congr (dot_comm d a b) (Real.mul_comm _ _)

theorem dot_sum (d : Nat) (V : Nat → Vec) (a : Vec) : ∀ n, Real.Eqv (dot d a (sumV V n)) (total (fun i => dot d a (V i)) n)
  | 0 => dot_vanish d a fun _ _ => Real.eqv_refl _
  | n + 1 => Real.eqv_trans (dot_ax_right d (sumV V n) Real.one (V n) a)
      (Real.add_congr (dot_sum d V a n) (Ring.CRing.one_mul Real.cring _))

theorem total_scale (k r : Real) (f : Nat → Real) : ∀ n, Real.Eqv (total (fun i => Real.add (Real.mul k (f i)) r) n)
    (Real.add (Real.mul k (total f n)) (Real.mul (Real.natR n) r))
  | 0 => Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, r]) 0 (Ring.v 0 * 0 + 0 * Ring.v 1) rfl)
      (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_symm Real.natR_zero) (Real.eqv_refl r)))
  | n + 1 => Real.eqv_trans (Real.add_congr (total_scale k r f n) (Real.eqv_refl _))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, r, total f n, f n, Real.natR n])
        (Ring.v 0 * Ring.v 2 + Ring.v 4 * Ring.v 1 + (Ring.v 0 * Ring.v 3 + Ring.v 1)) (Ring.v 0 * (Ring.v 2 + Ring.v 3) + (Ring.v 4 + 1) * Ring.v 1) rfl)
        (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_symm (Real.natR_succ n)) (Real.eqv_refl r))))

/-- `m + 1` corners of one squared length `r`, every two of which have scalar product at most `−r/m`; used for `m ≥ 1`. -/
def AsOpposed (d m : Nat) (r : Real) (V : Nat → Vec) : Prop := (∀ i, i < m + 1 → Real.Eqv (dot d (V i) (V i)) r) ∧
  ∀ i j, i < m + 1 → j < m + 1 → i ≠ j → Real.Le (Real.mul (Real.natR m) (dot d (V i) (V j))) (Real.neg r)

theorem asOpposed_def (d m : Nat) (r : Real) (V : Nat → Vec) : AsOpposed d m r V = ((∀ i, i < m + 1 → Real.Eqv (dot d (V i) (V i)) r) ∧
  ∀ i j, i < m + 1 → j < m + 1 → i ≠ j → Real.Le (Real.mul (Real.natR m) (dot d (V i) (V j))) (Real.neg r)) := rfl

theorem natR_pos (m : Nat) : Real.Pos (Real.natR (m + 1)) :=
  Real.pos_congr (Real.eqv_symm (Real.natR_succ m)) (Real.pos_of_pos_of_le Real.pos_one (le_of_sub (Real.natR_nonneg m)
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.natR m]) (Ring.v 0) (Ring.v 0 + 1 + -1) rfl)))

/-- **Corners that opposed cancel**: `m + 1` corners (`m ≥ 1`) of squared length `r`, any two with scalar
product at most `−r/m`, add up to zero, and every two have scalar product exactly `−r/m`. In any number of directions. -/
theorem cancel {d m : Nat} {r : Real} {V : Nat → Vec} (h : AsOpposed d (m + 1) r V) :
    (∀ i, i < d → Real.Eqv (sumV V (m + 2) i) Real.zero) ∧
    ∀ i j, i < m + 2 → j < m + 2 → i ≠ j → Real.Eqv (Real.mul (Real.natR (m + 1)) (dot d (V i) (V j))) (Real.neg r) := by
  obtain ⟨hs, ho⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, k = Real.natR (m + 1) := ⟨_, rfl⟩
  rw [← hk] at ho ⊢
  have pk : Real.Pos k := hk ▸ natR_pos m
  let g : Nat → Nat → Real := fun j i => Real.add (Real.mul k (dot d (V j) (V i))) r
  have gT : ∀ j, Real.Eqv (total (g j) (m + 2)) (Real.add (Real.mul k (dot d (V j) (sumV V (m + 2)))) (Real.add (Real.mul k r) r)) := fun j =>
    Real.eqv_trans (total_scale k r (fun i => dot d (V j) (V i)) (m + 2)) (Real.add_congr (Real.mul_congr (Real.eqv_refl k) (Real.eqv_symm (dot_sum d V (V j) (m + 2))))
      (Real.eqv_trans (Real.mul_congr (Real.natR_succ (m + 1)) (Real.eqv_refl r)) (by
        rw [← hk]; exact Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, r]) ((Ring.v 0 + 1) * Ring.v 1) (Ring.v 0 * Ring.v 1 + Ring.v 1) rfl)))
  have gj : ∀ j, j < m + 2 → Real.Eqv (g j j) (Real.add (Real.mul k r) r) := fun j hj =>
    Real.add_congr (Real.mul_congr (Real.eqv_refl k) (hs j hj)) (Real.eqv_refl r)
  have off : ∀ j, j < m + 2 → ∀ i, i < m + 2 → i ≠ j → Real.Le (g j i) Real.zero := fun j hj i hi ne =>
    le_of_sub (ho j i hj hi (fun e => ne e.symm)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.mul k (dot d (V j) (V i)), r])
      (-Ring.v 1 + -Ring.v 0) (0 + -(Ring.v 0 + Ring.v 1)) rfl)
  -- each corner is at most across the sum
  have low : ∀ j, j < m + 2 → Real.Le (dot d (V j) (sumV V (m + 2))) Real.zero := fun j hj => by
    have a := Real.le_congr' (gT j) (gj j hj) (total_le (m + 2) hj (off j hj)).1
    have b : Real.Le (Real.mul k (dot d (V j) (sumV V (m + 2)))) Real.zero := le_of_sub a (Ring.eqv_of_check Real.cring
      (Ring.env Real.cring [Real.mul k (dot d (V j) (sumV V (m + 2))), Real.add (Real.mul k r) r]) (Ring.v 1 + -(Ring.v 0 + Ring.v 1)) (0 + -Ring.v 0) rfl)
    exact le_of_not_pos fun p => not_pos_of_le b (Real.pos_mul pk p)
  have S0 : ∀ i, i < d → Real.Eqv (sumV V (m + 2) i) Real.zero := dot_self_zero d
    (le_zero_congr (Real.eqv_symm (dot_sum d V (sumV V (m + 2)) (m + 2)))
      (total_nonpos (m + 2) fun i hi => le_zero_congr (dot_comm d _ _) (low i hi)))
  refine ⟨S0, fun i j hi hj ne => ?_⟩
  have z := (total_le (m + 2) hi (off i hi)).2 (Real.le_of_eqv (Real.eqv_trans (gj i hi) (Real.eqv_symm (Real.eqv_trans (gT i)
    (Real.eqv_trans (Real.add_congr (Real.mul_congr (Real.eqv_refl k) (dot_vanish d (V i) S0)) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, Real.add (Real.mul k r) r]) (Ring.v 0 * 0 + Ring.v 1) (Ring.v 1) rfl)))))) j hj (fun e => ne e.symm)
  exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.mul k (dot d (V i) (V j)), r]) (Ring.v 0) (Ring.v 0 + Ring.v 1 + -Ring.v 1) rfl)
    (Real.eqv_trans (Real.add_congr z (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _))

/-- **Not all pairs can be more opposed than `−r/m`.** -/
theorem no_more {d m : Nat} {r : Real} {V : Nat → Vec} (hs : ∀ i, i < m + 2 → Real.Eqv (dot d (V i) (V i)) r) :
    ¬ ∀ i j, i < m + 2 → j < m + 2 → i ≠ j → Real.Lt (Real.mul (Real.natR (m + 1)) (dot d (V i) (V j))) (Real.neg r) := fun h =>
  have l := h 0 1 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (fun e => Nat.noConfusion e)
  Real.lt_irrefl' _ (Real.lt_congr' ((cancel ⟨hs, fun i j hi hj ne => Real.le_of_lt' (h i j hi hj ne)⟩).2 0 1 (Nat.zero_lt_succ _)
    (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (fun e => Nat.noConfusion e)) (Real.eqv_refl _) l)

/-- **Two corners as opposed as they can be are each the negative of the other**, in any number of directions. -/
theorem two_are_negatives {d : Nat} {r : Real} {V : Nat → Vec} (h : AsOpposed d 1 r V) : ∀ i, i < d → Real.Eqv (V 1 i) (Real.neg (V 0 i)) := fun i hi =>
  have z := (cancel h).1 i hi
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [V 0 i, V 1 i]) (Ring.v 1) ((0 + 1 * Ring.v 0 + 1 * Ring.v 1) + -Ring.v 0) rfl)
    (Real.eqv_trans (Real.add_congr z (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _))

/-! ## The line, the plane and space -/

/-- The corners `(2, 0), (−1, s), (−1, −s)` of the plane (used with `s = √3`). -/
def planeV (s : Real) : Nat → Vec
  | 0 => fun i => match i with | 0 => Real.add Real.one Real.one | _ + 1 => Real.zero
  | 1 => fun i => match i with | 0 => Real.neg Real.one | _ + 1 => s
  | _ + 2 => fun i => match i with | 0 => Real.neg Real.one | _ + 1 => Real.neg s

/-- A point of space, as a vector. -/
def ofS (v : Vec3) : Vec
  | 0 => v.x
  | 1 => v.y
  | _ + 2 => v.z

theorem dot_ofS (v w : Vec3) : Real.Eqv (dot 3 (ofS v) (ofS w)) (Vec3.dot v w) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [v.x, v.y, v.z, w.x, w.y, w.z])
    (0 + Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5) (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5) rfl

/-- `3`. -/
def three : Real := Real.add (Real.add Real.one Real.one) Real.one

/-- The four corners `(1, 1, 1), (1, −1, −1), (−1, 1, −1), (−1, −1, 1)` of the tetrahedron. -/
def tc : Nat → Vec3
  | 0 => ⟨Real.one, Real.one, Real.one⟩
  | 1 => ⟨Real.one, Real.neg Real.one, Real.neg Real.one⟩
  | 2 => ⟨Real.neg Real.one, Real.one, Real.neg Real.one⟩
  | _ + 3 => ⟨Real.neg Real.one, Real.neg Real.one, Real.one⟩

/-- Four corners of space of squared length 3, every two with scalar product at most `−1`. -/
structure Four (v : Nat → Vec3) : Prop where
  self : ∀ i, i < 4 → Real.Eqv (Vec3.dot (v i) (v i)) three
  pair : ∀ i j, i < 4 → j < 4 → i ≠ j → Real.Le (Vec3.dot (v i) (v j)) (Real.neg Real.one)

theorem natR_three : Real.Eqv (Real.natR 3) three :=
  Real.eqv_trans (Real.natR_succ 2) (Real.add_congr (Real.eqv_trans (Real.natR_succ 1) (Real.add_congr
    (Real.eqv_trans (Real.natR_succ 0) (Real.eqv_trans (Real.add_congr Real.natR_zero (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _)))
    (Real.eqv_refl _))) (Real.eqv_refl _))

theorem Four.asOpposed {v : Nat → Vec3} (h : Four v) : AsOpposed 3 3 three (fun i => ofS (v i)) :=
  ⟨fun i hi => Real.eqv_trans (dot_ofS _ _) (h.self i hi), fun i j hi hj ne => by
    have a := h.pair i j hi hj ne
    have n3 : Real.NonNeg three := Real.nonNeg_add (Real.nonNeg_add Real.nonNeg_one Real.nonNeg_one) Real.nonNeg_one
    exact Real.le_congr' (Real.mul_congr (Real.eqv_symm natR_three) (Real.eqv_symm (dot_ofS _ _)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) ((1 + 1 + 1) * -1) (-(1 + 1 + 1)) rfl) (Real.mul_le_mul_of_nonNeg_left a n3)⟩

/-- **They cancel, and every scalar product is exactly `−1`.** -/
theorem Four.exact {v : Nat → Vec3} (h : Four v) :
    Vec3.Eqv (Vec3.add (Vec3.add (Vec3.add (v 0) (v 1)) (v 2)) (v 3)) Vec3.zero ∧
    ∀ i j, i < 4 → j < 4 → i ≠ j → Real.Eqv (Vec3.dot (v i) (v j)) (Real.neg Real.one) := by
  obtain ⟨z, e⟩ := cancel h.asOpposed
  have s : ∀ a b c d : Real, Real.Eqv (Real.add (Real.add (Real.add a b) c) d)
      (Real.add (Real.add (Real.add (Real.add Real.zero (Real.mul Real.one a)) (Real.mul Real.one b)) (Real.mul Real.one c)) (Real.mul Real.one d)) :=
    fun a b c d => Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, d]) (Ring.v 0 + Ring.v 1 + Ring.v 2 + Ring.v 3)
      (0 + 1 * Ring.v 0 + 1 * Ring.v 1 + 1 * Ring.v 2 + 1 * Ring.v 3) rfl
  refine ⟨⟨Real.eqv_trans (s _ _ _ _) (z 0 (Nat.succ_pos 2)), Real.eqv_trans (s _ _ _ _) (z 1 (Nat.succ_lt_succ (Nat.succ_pos 1))),
    Real.eqv_trans (s _ _ _ _) (z 2 (Nat.lt_succ_self 2))⟩, fun i j hi hj ne => ?_⟩
  obtain ⟨y, _, hy⟩ := inv_pos (natR_pos 2)
  have q := Real.eqv_trans (Real.mul_congr (Real.eqv_refl (Real.natR 3)) (Real.eqv_symm (dot_ofS (v i) (v j)))) (e i j hi hj ne)
  have k : ∀ t : Real, Real.Eqv t (Real.mul y (Real.mul (Real.natR 3) t)) := fun t => Real.eqv_symm (Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [y, Real.natR 3, t]) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * Ring.v 0 * Ring.v 2) rfl)
    (Real.eqv_trans (Real.mul_congr hy (Real.eqv_refl t)) (Ring.CRing.one_mul Real.cring t)))
  refine Real.eqv_trans (k _) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl y) (Real.eqv_trans q ?_)) (Real.eqv_symm (k _)))
  exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-(1 + 1 + 1)) ((1 + 1 + 1) * -1) rfl)
    (Real.mul_congr (Real.eqv_symm natR_three) (Real.eqv_refl _))

/-! ## Three unit vectors at right angles give a rotation -/

/-- `x ↦ x₁ u + x₂ v + x₃ w`. -/
def frame (u v w x : Vec3) : Vec3 := Vec3.add (Vec3.add (Vec3.smul x.x u) (Vec3.smul x.y v)) (Vec3.smul x.z w)

theorem dot_combo (a b c a' b' c' : Real) (u v w : Vec3) :
    Real.Eqv (Vec3.dot (frame u v w ⟨a, b, c⟩) (frame u v w ⟨a', b', c'⟩))
      (Real.add (Real.add (Real.add (Real.add (Real.add (Real.mul (Real.mul a a') (Vec3.dot u u)) (Real.mul (Real.mul b b') (Vec3.dot v v)))
        (Real.mul (Real.mul c c') (Vec3.dot w w))) (Real.mul (Real.add (Real.mul a b') (Real.mul b a')) (Vec3.dot u v)))
        (Real.mul (Real.add (Real.mul a c') (Real.mul c a')) (Vec3.dot u w))) (Real.mul (Real.add (Real.mul b c') (Real.mul c b')) (Vec3.dot v w))) := by
  have l : ∀ (k : Real) (p q r : Vec3), Real.Eqv (Vec3.dot (Vec3.add p (Vec3.smul k q)) r) (Real.add (Vec3.dot p r) (Real.mul k (Vec3.dot q r))) := fun k p q r =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, p.x, p.y, p.z, q.x, q.y, q.z, r.x, r.y, r.z])
      ((Ring.v 1 + Ring.v 0 * Ring.v 4) * Ring.v 7 + (Ring.v 2 + Ring.v 0 * Ring.v 5) * Ring.v 8 + (Ring.v 3 + Ring.v 0 * Ring.v 6) * Ring.v 9)
      (Ring.v 1 * Ring.v 7 + Ring.v 2 * Ring.v 8 + Ring.v 3 * Ring.v 9 + Ring.v 0 * (Ring.v 4 * Ring.v 7 + Ring.v 5 * Ring.v 8 + Ring.v 6 * Ring.v 9)) rfl
  have l0 : ∀ (k : Real) (q r : Vec3), Real.Eqv (Vec3.dot (Vec3.smul k q) r) (Real.mul k (Vec3.dot q r)) := fun k q r =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, q.x, q.y, q.z, r.x, r.y, r.z])
      (Ring.v 0 * Ring.v 1 * Ring.v 4 + Ring.v 0 * Ring.v 2 * Ring.v 5 + Ring.v 0 * Ring.v 3 * Ring.v 6)
      (Ring.v 0 * (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) rfl
  have cm : ∀ p q : Vec3, Real.Eqv (Vec3.dot p q) (Vec3.dot q p) := fun p q =>
    Real.add_congr (Real.add_congr (Real.mul_comm _ _) (Real.mul_comm _ _)) (Real.mul_comm _ _)
  -- the frame against any vector
  have F : ∀ (a b c : Real) (r : Vec3), Real.Eqv (Vec3.dot (frame u v w ⟨a, b, c⟩) r)
      (Real.add (Real.add (Real.mul a (Vec3.dot u r)) (Real.mul b (Vec3.dot v r))) (Real.mul c (Vec3.dot w r))) := fun a b c r =>
    Real.eqv_trans (l c (Vec3.add (Vec3.smul a u) (Vec3.smul b v)) w r)
      (Real.add_congr (Real.eqv_trans (l b (Vec3.smul a u) v r) (Real.add_congr (l0 a u r) (Real.eqv_refl _))) (Real.eqv_refl _))
  have G : ∀ p : Vec3, Real.Eqv (Vec3.dot p (frame u v w ⟨a', b', c'⟩))
      (Real.add (Real.add (Real.mul a' (Vec3.dot u p)) (Real.mul b' (Vec3.dot v p))) (Real.mul c' (Vec3.dot w p))) := fun p =>
    Real.eqv_trans (cm p _) (F a' b' c' p)
  exact Real.eqv_trans (F a b c _) (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.mul_congr (Real.eqv_refl a)
      (Real.eqv_trans (G u) (Real.add_congr (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl _) (cm v u))) (Real.mul_congr (Real.eqv_refl _) (cm w u)))))
      (Real.mul_congr (Real.eqv_refl b) (Real.eqv_trans (G v) (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl _) (cm w v))))))
      (Real.mul_congr (Real.eqv_refl c) (G w)))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, a', b', c', Vec3.dot u u, Vec3.dot v v, Vec3.dot w w, Vec3.dot u v, Vec3.dot u w, Vec3.dot v w])
      (Ring.v 0 * (Ring.v 3 * Ring.v 6 + Ring.v 4 * Ring.v 9 + Ring.v 5 * Ring.v 10) + Ring.v 1 * (Ring.v 3 * Ring.v 9 + Ring.v 4 * Ring.v 7 + Ring.v 5 * Ring.v 11)
        + Ring.v 2 * (Ring.v 3 * Ring.v 10 + Ring.v 4 * Ring.v 11 + Ring.v 5 * Ring.v 8))
      (Ring.v 0 * Ring.v 3 * Ring.v 6 + Ring.v 1 * Ring.v 4 * Ring.v 7 + Ring.v 2 * Ring.v 5 * Ring.v 8 + (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 3) * Ring.v 9
        + (Ring.v 0 * Ring.v 5 + Ring.v 2 * Ring.v 3) * Ring.v 10 + (Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 4) * Ring.v 11) rfl))

/-- One coordinate of the cross product of two sums. -/
theorem cross_combo (a b c a' b' c' u1 v1 w1 u2 v2 w2 : Real) :
    Real.Eqv (Real.add (Real.mul (Real.add (Real.add (Real.mul a u1) (Real.mul b v1)) (Real.mul c w1)) (Real.add (Real.add (Real.mul a' u2) (Real.mul b' v2)) (Real.mul c' w2)))
        (Real.neg (Real.mul (Real.add (Real.add (Real.mul a u2) (Real.mul b v2)) (Real.mul c w2)) (Real.add (Real.add (Real.mul a' u1) (Real.mul b' v1)) (Real.mul c' w1)))))
      (Real.add (Real.add (Real.mul (Real.add (Real.mul b c') (Real.neg (Real.mul c b'))) (Real.add (Real.mul v1 w2) (Real.neg (Real.mul v2 w1))))
        (Real.mul (Real.add (Real.mul c a') (Real.neg (Real.mul a c'))) (Real.add (Real.mul w1 u2) (Real.neg (Real.mul w2 u1)))))
        (Real.mul (Real.add (Real.mul a b') (Real.neg (Real.mul b a'))) (Real.add (Real.mul u1 v2) (Real.neg (Real.mul u2 v1))))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, a', b', c', u1, v1, w1, u2, v2, w2])
    ((Ring.v 0 * Ring.v 6 + Ring.v 1 * Ring.v 7 + Ring.v 2 * Ring.v 8) * (Ring.v 3 * Ring.v 9 + Ring.v 4 * Ring.v 10 + Ring.v 5 * Ring.v 11)
      + -((Ring.v 0 * Ring.v 9 + Ring.v 1 * Ring.v 10 + Ring.v 2 * Ring.v 11) * (Ring.v 3 * Ring.v 6 + Ring.v 4 * Ring.v 7 + Ring.v 5 * Ring.v 8)))
    ((Ring.v 1 * Ring.v 5 + -(Ring.v 2 * Ring.v 4)) * (Ring.v 7 * Ring.v 11 + -(Ring.v 10 * Ring.v 8))
      + (Ring.v 2 * Ring.v 3 + -(Ring.v 0 * Ring.v 5)) * (Ring.v 8 * Ring.v 9 + -(Ring.v 11 * Ring.v 6))
      + (Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 3)) * (Ring.v 6 * Ring.v 10 + -(Ring.v 9 * Ring.v 7))) rfl

/-- `u, v, w` are unit vectors at right angles, in the order of the axes. -/
structure Right (u v w : Vec3) : Prop where
  uu : Real.Eqv (Vec3.dot u u) Real.one
  vv : Real.Eqv (Vec3.dot v v) Real.one
  ww : Real.Eqv (Vec3.dot w w) Real.one
  uv : Real.Eqv (Vec3.dot u v) Real.zero
  uw : Real.Eqv (Vec3.dot u w) Real.zero
  vw : Real.Eqv (Vec3.dot v w) Real.zero
  cw : Vec3.Eqv (Vec3.cross u v) w
  cu : Vec3.Eqv (Vec3.cross v w) u
  cv : Vec3.Eqv (Vec3.cross w u) v

theorem frame_isRotation {u v w : Vec3} (h : Right u v w) : Vec3.IsRotation (frame u v w) where
  congr e := Vec3.add_congr (Vec3.add_congr ⟨Real.mul_congr e.1 (Real.eqv_refl _), Real.mul_congr e.1 (Real.eqv_refl _), Real.mul_congr e.1 (Real.eqv_refl _)⟩
    ⟨Real.mul_congr e.2.1 (Real.eqv_refl _), Real.mul_congr e.2.1 (Real.eqv_refl _), Real.mul_congr e.2.1 (Real.eqv_refl _)⟩)
    ⟨Real.mul_congr e.2.2 (Real.eqv_refl _), Real.mul_congr e.2.2 (Real.eqv_refl _), Real.mul_congr e.2.2 (Real.eqv_refl _)⟩
  add x y :=
    have k : ∀ p q r : Real, Real.Eqv (Real.add (Real.add (Real.mul (Real.add x.x y.x) p) (Real.mul (Real.add x.y y.y) q)) (Real.mul (Real.add x.z y.z) r))
        (Real.add (Real.add (Real.add (Real.mul x.x p) (Real.mul x.y q)) (Real.mul x.z r)) (Real.add (Real.add (Real.mul y.x p) (Real.mul y.y q)) (Real.mul y.z r))) :=
      fun p q r => Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.x, x.y, x.z, y.x, y.y, y.z, p, q, r])
        ((Ring.v 0 + Ring.v 3) * Ring.v 6 + (Ring.v 1 + Ring.v 4) * Ring.v 7 + (Ring.v 2 + Ring.v 5) * Ring.v 8)
        (Ring.v 0 * Ring.v 6 + Ring.v 1 * Ring.v 7 + Ring.v 2 * Ring.v 8 + (Ring.v 3 * Ring.v 6 + Ring.v 4 * Ring.v 7 + Ring.v 5 * Ring.v 8)) rfl
    ⟨k _ _ _, k _ _ _, k _ _ _⟩
  smul a x :=
    have k : ∀ p q r : Real, Real.Eqv (Real.add (Real.add (Real.mul (Real.mul a x.x) p) (Real.mul (Real.mul a x.y) q)) (Real.mul (Real.mul a x.z) r))
        (Real.mul a (Real.add (Real.add (Real.mul x.x p) (Real.mul x.y q)) (Real.mul x.z r))) :=
      fun p q r => Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, x.x, x.y, x.z, p, q, r])
        (Ring.v 0 * Ring.v 1 * Ring.v 4 + Ring.v 0 * Ring.v 2 * Ring.v 5 + Ring.v 0 * Ring.v 3 * Ring.v 6)
        (Ring.v 0 * (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) rfl
    ⟨k _ _ _, k _ _ _, k _ _ _⟩
  dot x y := Real.eqv_trans (dot_combo x.x x.y x.z y.x y.y y.z u v w)
    (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr (Real.eqv_refl _) h.uu)
      (Real.mul_congr (Real.eqv_refl _) h.vv)) (Real.mul_congr (Real.eqv_refl _) h.ww)) (Real.mul_congr (Real.eqv_refl _) h.uv))
      (Real.mul_congr (Real.eqv_refl _) h.uw)) (Real.mul_congr (Real.eqv_refl _) h.vw))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x.x, x.y, x.z, y.x, y.y, y.z])
        (Ring.v 0 * Ring.v 3 * 1 + Ring.v 1 * Ring.v 4 * 1 + Ring.v 2 * Ring.v 5 * 1 + (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 3) * 0
          + (Ring.v 0 * Ring.v 5 + Ring.v 2 * Ring.v 3) * 0 + (Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 4) * 0)
        (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5) rfl))
  cross x y :=
    have c : ∀ {p q r p' q' r' : Real}, Real.Eqv p p' → Real.Eqv q q' → Real.Eqv r r' → Real.Eqv
        (Real.add (Real.add (Real.mul (Vec3.cross x y).x p) (Real.mul (Vec3.cross x y).y q)) (Real.mul (Vec3.cross x y).z r))
        (Real.add (Real.add (Real.mul (Vec3.cross x y).x p') (Real.mul (Vec3.cross x y).y q')) (Real.mul (Vec3.cross x y).z r')) := fun h1 h2 h3 =>
      Real.add_congr (Real.add_congr (Real.mul_congr (Real.eqv_refl _) h1) (Real.mul_congr (Real.eqv_refl _) h2)) (Real.mul_congr (Real.eqv_refl _) h3)
    ⟨Real.eqv_trans (cross_combo x.x x.y x.z y.x y.y y.z u.y v.y w.y u.z v.z w.z) (c h.cu.1 h.cv.1 h.cw.1),
     Real.eqv_trans (cross_combo x.x x.y x.z y.x y.y y.z u.z v.z w.z u.x v.x w.x) (c h.cu.2.1 h.cv.2.1 h.cw.2.1),
     Real.eqv_trans (cross_combo x.x x.y x.z y.x y.y y.z u.x v.x w.x u.y v.y w.y) (c h.cu.2.2 h.cv.2.2 h.cw.2.2)⟩

/-! ## Four corners as opposed as they can be are the tetrahedron, turned -/

theorem hh1 : Real.Eqv (Real.add Circle.halfR Circle.halfR) Real.one := Circle.halfR_add_halfR

/-- `h (a + b)`: for `h = 1/2`, the point halfway between two corners. -/
def mid (h : Real) (a b : Vec3) : Vec3 := Vec3.smul h (Vec3.add a b)

theorem mid_dot (h : Real) (a b c e : Vec3) : Real.Eqv (Vec3.dot (mid h a b) (mid h c e))
    (Real.mul (Real.mul h h) (Real.add (Real.add (Vec3.dot a c) (Vec3.dot a e)) (Real.add (Vec3.dot b c) (Vec3.dot b e)))) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, e.x, e.y, e.z])
    (Ring.v 0 * (Ring.v 1 + Ring.v 4) * (Ring.v 0 * (Ring.v 7 + Ring.v 10)) + Ring.v 0 * (Ring.v 2 + Ring.v 5) * (Ring.v 0 * (Ring.v 8 + Ring.v 11))
      + Ring.v 0 * (Ring.v 3 + Ring.v 6) * (Ring.v 0 * (Ring.v 9 + Ring.v 12)))
    (Ring.v 0 * Ring.v 0 * ((Ring.v 1 * Ring.v 7 + Ring.v 2 * Ring.v 8 + Ring.v 3 * Ring.v 9 + (Ring.v 1 * Ring.v 10 + Ring.v 2 * Ring.v 11 + Ring.v 3 * Ring.v 12))
      + (Ring.v 4 * Ring.v 7 + Ring.v 5 * Ring.v 8 + Ring.v 6 * Ring.v 9 + (Ring.v 4 * Ring.v 10 + Ring.v 5 * Ring.v 11 + Ring.v 6 * Ring.v 12)))) rfl

theorem dot_comm3 (p q : Vec3) : Real.Eqv (Vec3.dot p q) (Vec3.dot q p) :=
  Real.add_congr (Real.add_congr (Real.mul_comm _ _) (Real.mul_comm _ _)) (Real.mul_comm _ _)

/-- `u × (u × v) = (u · v) u − (u · u) v`. -/
theorem cross_cross (u v : Vec3) : Vec3.Eqv (Vec3.cross u (Vec3.cross u v))
    (Vec3.add (Vec3.smul (Vec3.dot u v) u) (Vec3.smul (Real.neg (Vec3.dot u u)) v)) := by
  have k : ∀ a b c p q r : Real, Real.Eqv
      (Real.add (Real.mul b (Real.add (Real.mul a q) (Real.neg (Real.mul b p)))) (Real.neg (Real.mul c (Real.add (Real.mul c p) (Real.neg (Real.mul a r))))))
      (Real.add (Real.mul (Real.add (Real.add (Real.mul a p) (Real.mul b q)) (Real.mul c r)) a)
        (Real.mul (Real.neg (Real.add (Real.add (Real.mul a a) (Real.mul b b)) (Real.mul c c))) p)) := fun a b c p q r =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, p, q, r])
      (Ring.v 1 * (Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 3)) + -(Ring.v 2 * (Ring.v 2 * Ring.v 3 + -(Ring.v 0 * Ring.v 5))))
      ((Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5) * Ring.v 0 + -(Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) * Ring.v 3) rfl
  have cyc : ∀ a b c : Real, Real.Eqv (Real.add (Real.add b c) a) (Real.add (Real.add a b) c) := fun a b c =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c]) (Ring.v 1 + Ring.v 2 + Ring.v 0) (Ring.v 0 + Ring.v 1 + Ring.v 2) rfl
  have fix : ∀ {A B a b : Real} (x y : Real), Real.Eqv A a → Real.Eqv B b → Real.Eqv (Real.add (Real.mul A x) (Real.mul (Real.neg B) y))
      (Real.add (Real.mul a x) (Real.mul (Real.neg b) y)) := fun x y h h' =>
    Real.add_congr (Real.mul_congr h (Real.eqv_refl x)) (Real.mul_congr (Real.neg_congr h') (Real.eqv_refl y))
  exact ⟨k u.x u.y u.z v.x v.y v.z, Real.eqv_trans (k u.y u.z u.x v.y v.z v.x) (fix _ _ (cyc _ _ _) (cyc _ _ _)),
    Real.eqv_trans (k u.z u.x u.y v.z v.x v.y) (fix _ _ (Real.eqv_symm (cyc _ _ _)) (Real.eqv_symm (cyc _ _ _)))⟩

theorem cross_swap3 (u v : Vec3) : Vec3.Eqv (Vec3.cross u v) (Vec3.neg (Vec3.cross v u)) :=
  have k : ∀ a b p q : Real, Real.Eqv (Real.add (Real.mul a q) (Real.neg (Real.mul b p))) (Real.neg (Real.add (Real.mul p b) (Real.neg (Real.mul q a)))) :=
    fun a b p q => Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, p, q]) (Ring.v 0 * Ring.v 3 + -(Ring.v 1 * Ring.v 2))
      (-(Ring.v 2 * Ring.v 1 + -(Ring.v 3 * Ring.v 0))) rfl
  ⟨k _ _ _ _, k _ _ _ _, k _ _ _ _⟩

/-- For unit `u` across `v`, crossing twice with `u` is reversal. -/
theorem cross_twice {u v : Vec3} (hu : Real.Eqv (Vec3.dot u u) Real.one) (h : Real.Eqv (Vec3.dot u v) Real.zero) :
    Vec3.Eqv (Vec3.cross u (Vec3.cross u v)) (Vec3.neg v) :=
  have k : ∀ x y : Real, Real.Eqv (Real.add (Real.mul (Vec3.dot u v) x) (Real.mul (Real.neg (Vec3.dot u u)) y)) (Real.neg y) := fun x y =>
    Real.eqv_trans (Real.add_congr (Real.mul_congr h (Real.eqv_refl x)) (Real.mul_congr (Real.neg_congr hu) (Real.eqv_refl y)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (0 * Ring.v 0 + -1 * Ring.v 1) (-Ring.v 1) rfl)
  Vec3.eqv_trans (cross_cross u v) ⟨k _ _, k _ _, k _ _⟩

theorem neg_neg3 (v : Vec3) : Vec3.Eqv (Vec3.neg (Vec3.neg v)) v :=
  ⟨Ring.CRing.neg_neg Real.cring _, Ring.CRing.neg_neg Real.cring _, Ring.CRing.neg_neg Real.cring _⟩
theorem neg_congr3 {v w : Vec3} (h : Vec3.Eqv v w) : Vec3.Eqv (Vec3.neg v) (Vec3.neg w) :=
  ⟨Real.neg_congr h.1, Real.neg_congr h.2.1, Real.neg_congr h.2.2⟩

/-- Unit vectors at right angles, the third being the product of the first two. -/
theorem right_of {u v w : Vec3} (uu : Real.Eqv (Vec3.dot u u) Real.one) (vv : Real.Eqv (Vec3.dot v v) Real.one) (ww : Real.Eqv (Vec3.dot w w) Real.one)
    (uv : Real.Eqv (Vec3.dot u v) Real.zero) (uw : Real.Eqv (Vec3.dot u w) Real.zero) (vw : Real.Eqv (Vec3.dot v w) Real.zero)
    (cw : Vec3.Eqv w (Vec3.cross u v)) : Right u v w where
  uu := uu
  vv := vv
  ww := ww
  uv := uv
  uw := uw
  vw := vw
  cw := Vec3.eqv_symm cw
  -- v × (u × v) = −(v × (v × u)) = u
  cu := by
    have a : Vec3.Eqv w (Vec3.neg (Vec3.cross v u)) := Vec3.eqv_trans cw (cross_swap3 u v)
    have b : Vec3.Eqv (Vec3.cross v w) (Vec3.neg (Vec3.cross w v)) := cross_swap3 v w
    have c : Vec3.Eqv (Vec3.cross v (Vec3.neg (Vec3.cross v u))) (Vec3.neg (Vec3.cross v (Vec3.cross v u))) := by
      have k : ∀ p q x y : Real, Real.Eqv (Real.add (Real.mul p (Real.neg y)) (Real.neg (Real.mul q (Real.neg x)))) (Real.neg (Real.add (Real.mul p y) (Real.neg (Real.mul q x)))) :=
        fun p q x y => Ring.eqv_of_check Real.cring (Ring.env Real.cring [p, q, x, y]) (Ring.v 0 * -Ring.v 3 + -(Ring.v 1 * -Ring.v 2)) (-(Ring.v 0 * Ring.v 3 + -(Ring.v 1 * Ring.v 2))) rfl
      exact ⟨k _ _ _ _, k _ _ _ _, k _ _ _ _⟩
    exact Vec3.eqv_trans (Vec3.cross_congr (Vec3.eqv_refl v) a) (Vec3.eqv_trans c
      (Vec3.eqv_trans (neg_congr3 (cross_twice vv (Real.eqv_trans (dot_comm3 v u) uv))) (neg_neg3 u)))
  cv := Vec3.eqv_trans (cross_swap3 w u) (Vec3.eqv_trans (neg_congr3 (Vec3.eqv_trans (Vec3.cross_congr (Vec3.eqv_refl u) cw) (cross_twice uu uv))) (neg_neg3 v))

/-- A real whose square is `1` is `1` or `−1`: one of the two can be asserted outright. -/
theorem pm_one {s : Real} (h : Real.Eqv (Real.mul s s) Real.one) : Real.Eqv s Real.one ∨ Real.Eqv s (Real.neg Real.one) := by
  have key : ∀ {p q : Real}, Real.Pos p → Real.Eqv (Real.mul p q) Real.zero → Real.Eqv q Real.zero := fun {p q} hp e => by
    obtain ⟨y, _, hy⟩ := inv_pos hp
    exact Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.mul_congr hy (Real.eqv_refl q)) (Ring.CRing.one_mul Real.cring q)))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [p, y, q]) (Ring.v 0 * Ring.v 1 * Ring.v 2) (Ring.v 1 * (Ring.v 0 * Ring.v 2)) rfl)
        (Real.eqv_trans (Real.mul_congr (Real.eqv_refl y) e) (Ring.CRing.mul_zero Real.cring y)))
  have z : ∀ {t : Real}, Real.Eqv t (Real.add (Real.mul s s) (Real.neg Real.one)) → Real.Eqv t Real.zero := fun e =>
    Real.eqv_trans e (Real.eqv_trans (Real.add_congr h (Real.eqv_refl _)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + -1) 0 rfl))
  have lt : Real.Lt (Real.neg Real.one) Real.one := Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + 1) (1 + -(-1)) rfl)
    (Real.pos_add Real.pos_one Real.pos_one)
  cases Real.lt_or_lt_of_lt lt s with
  | inl l =>
    have q := key (q := Real.add s (Real.neg Real.one)) l (z (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s])
      ((Ring.v 0 + -(-1)) * (Ring.v 0 + -1)) (Ring.v 0 * Ring.v 0 + -1) rfl))
    exact Or.inl (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s]) (Ring.v 0) (Ring.v 0 + -1 + 1) rfl)
      (Real.eqv_trans (Real.add_congr q (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _)))
  | inr l =>
    have q := key (q := Real.neg (Real.add s Real.one)) l (z (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s])
      ((1 + -Ring.v 0) * -(Ring.v 0 + 1)) (Ring.v 0 * Ring.v 0 + -1) rfl))
    exact Or.inr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [s]) (Ring.v 0) (-(-(Ring.v 0 + 1)) + -1) rfl)
      (Real.eqv_trans (Real.add_congr (Real.neg_congr q) (Real.eqv_refl _)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-0 + -1) (-1) rfl)))

def dd (i j : Nat) : Ring.Expr := Ring.v i * Ring.v j + Ring.v (i + 1) * Ring.v (j + 1) + Ring.v (i + 2) * Ring.v (j + 2)
def c1 : Ring.Expr := Ring.v 1 * Ring.v 5 + -(Ring.v 2 * Ring.v 4)
def c2 : Ring.Expr := Ring.v 2 * Ring.v 3 + -(Ring.v 0 * Ring.v 5)
def c3 : Ring.Expr := Ring.v 0 * Ring.v 4 + -(Ring.v 1 * Ring.v 3)
def aE : Ring.Expr := (dd 0 0 * dd 3 3 + -(dd 0 3 * dd 0 3)) * Ring.v 6
def bE : Ring.Expr := (c1 * Ring.v 6 + c2 * Ring.v 7 + c3 * Ring.v 8) * c1 + (dd 3 3 * Ring.v 0 + -(dd 0 3 * Ring.v 3)) * dd 0 6
  + (dd 0 0 * Ring.v 3 + -(dd 0 3 * Ring.v 0)) * dd 3 6
set_option maxRecDepth 100000 in
theorem ab_ok : Ring.check aE bE = true := rfl

theorem smul_dot (t : Real) (p q : Vec3) : Real.Eqv (Vec3.dot (Vec3.smul t p) q) (Real.mul t (Vec3.dot p q)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, p.x, p.y, p.z, q.x, q.y, q.z])
    (Ring.v 0 * Ring.v 1 * Ring.v 4 + Ring.v 0 * Ring.v 2 * Ring.v 5 + Ring.v 0 * Ring.v 3 * Ring.v 6)
    (Ring.v 0 * (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) rfl
theorem smul_eq_one {t : Real} (h : Real.Eqv t Real.one) (p : Vec3) : Vec3.Eqv (Vec3.smul t p) p :=
  have k : ∀ x : Real, Real.Eqv (Real.mul t x) x := fun x => Real.eqv_trans (Real.mul_congr h (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x)
  ⟨k _, k _, k _⟩
theorem smul_eq_neg {t : Real} (h : Real.Eqv t (Real.neg Real.one)) (p : Vec3) : Vec3.Eqv (Vec3.smul t p) (Vec3.neg p) :=
  have k : ∀ x : Real, Real.Eqv (Real.mul t x) (Real.neg x) := fun x => Real.eqv_trans (Real.mul_congr h (Real.eqv_refl x))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (-1 * Ring.v 0) (-Ring.v 0) rfl)
  ⟨k _, k _, k _⟩
theorem cross_neg (p q : Vec3) : Vec3.Eqv (Vec3.cross p (Vec3.neg q)) (Vec3.neg (Vec3.cross p q)) :=
  have k : ∀ p q x y : Real, Real.Eqv (Real.add (Real.mul p (Real.neg y)) (Real.neg (Real.mul q (Real.neg x)))) (Real.neg (Real.add (Real.mul p y) (Real.neg (Real.mul q x)))) :=
    fun p q x y => Ring.eqv_of_check Real.cring (Ring.env Real.cring [p, q, x, y]) (Ring.v 0 * -Ring.v 3 + -(Ring.v 1 * -Ring.v 2)) (-(Ring.v 0 * Ring.v 3 + -(Ring.v 1 * Ring.v 2))) rfl
  ⟨k _ _ _ _, k _ _ _ _, k _ _ _ _⟩
theorem add_swap (p q r : Vec3) : Vec3.Eqv (Vec3.add (Vec3.add p q) r) (Vec3.add (Vec3.add p r) q) :=
  have k : ∀ x y z : Real, Real.Eqv (Real.add (Real.add x y) z) (Real.add (Real.add x z) y) := fun x y z =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, z]) (Ring.v 0 + Ring.v 1 + Ring.v 2) (Ring.v 0 + Ring.v 2 + Ring.v 1) rfl
  ⟨k _ _ _, k _ _ _, k _ _ _⟩

/-- **A vector across two unit vectors at right angles is a multiple of their product.** -/
theorem along_cross {u v w : Vec3} (uu : Real.Eqv (Vec3.dot u u) Real.one) (vv : Real.Eqv (Vec3.dot v v) Real.one)
    (uv : Real.Eqv (Vec3.dot u v) Real.zero) (uw : Real.Eqv (Vec3.dot u w) Real.zero) (vw : Real.Eqv (Vec3.dot v w) Real.zero) :
    Vec3.Eqv w (Vec3.smul (Vec3.dot (Vec3.cross u v) w) (Vec3.cross u v)) := by
  -- `(|u|²|v|² − (u·v)²) w = (w·(u×v)) (u×v) + (…)(u·w) + (…)(v·w)`, one coordinate
  have k : ∀ a b c p q r x y z : Real, Real.Eqv
      (Real.mul (Real.add (Real.mul (Real.add (Real.add (Real.mul a a) (Real.mul b b)) (Real.mul c c)) (Real.add (Real.add (Real.mul p p) (Real.mul q q)) (Real.mul r r)))
        (Real.neg (Real.mul (Real.add (Real.add (Real.mul a p) (Real.mul b q)) (Real.mul c r)) (Real.add (Real.add (Real.mul a p) (Real.mul b q)) (Real.mul c r))))) x)
      (Real.add (Real.add (Real.mul (Real.add (Real.add (Real.mul (Real.add (Real.mul b r) (Real.neg (Real.mul c q))) x)
          (Real.mul (Real.add (Real.mul c p) (Real.neg (Real.mul a r))) y)) (Real.mul (Real.add (Real.mul a q) (Real.neg (Real.mul b p))) z)) (Real.add (Real.mul b r) (Real.neg (Real.mul c q))))
        (Real.mul (Real.add (Real.mul (Real.add (Real.add (Real.mul p p) (Real.mul q q)) (Real.mul r r)) a) (Real.neg (Real.mul (Real.add (Real.add (Real.mul a p) (Real.mul b q)) (Real.mul c r)) p)))
          (Real.add (Real.add (Real.mul a x) (Real.mul b y)) (Real.mul c z))))
        (Real.mul (Real.add (Real.mul (Real.add (Real.add (Real.mul a a) (Real.mul b b)) (Real.mul c c)) p) (Real.neg (Real.mul (Real.add (Real.add (Real.mul a p) (Real.mul b q)) (Real.mul c r)) a)))
          (Real.add (Real.add (Real.mul p x) (Real.mul q y)) (Real.mul r z)))) := fun a b c p q r x y z =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, p, q, r, x, y, z]) aE bE ab_ok
  have cyc : ∀ a b c : Real, Real.Eqv (Real.add (Real.add b c) a) (Real.add (Real.add a b) c) := fun a b c =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c]) (Ring.v 1 + Ring.v 2 + Ring.v 0) (Ring.v 0 + Ring.v 1 + Ring.v 2) rfl
  have fin : ∀ {UU VV UV UW VW T x P A B : Real}, Real.Eqv UU Real.one → Real.Eqv VV Real.one → Real.Eqv UV Real.zero → Real.Eqv UW Real.zero → Real.Eqv VW Real.zero →
      Real.Eqv T (Vec3.dot (Vec3.cross u v) w) →
      Real.Eqv (Real.mul (Real.add (Real.mul UU VV) (Real.neg (Real.mul UV UV))) x) (Real.add (Real.add (Real.mul T P) (Real.mul A UW)) (Real.mul B VW)) →
      Real.Eqv x (Real.mul (Vec3.dot (Vec3.cross u v) w) P) := fun {UU VV UV UW VW T x P A B} h1 h2 h3 h4 h5 h6 e =>
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (Ring.v 0) ((1 * 1 + -(0 * 0)) * Ring.v 0) rfl)
      (Real.eqv_trans (Real.eqv_symm (Real.mul_congr (Real.add_congr (Real.mul_congr h1 h2) (Real.neg_congr (Real.mul_congr h3 h3))) (Real.eqv_refl x)))
        (Real.eqv_trans e (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.mul_congr h6 (Real.eqv_refl P)) (Real.mul_congr (Real.eqv_refl A) h4)) (Real.mul_congr (Real.eqv_refl B) h5))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Vec3.dot (Vec3.cross u v) w, P, A, B]) (Ring.v 0 * Ring.v 1 + Ring.v 2 * 0 + Ring.v 3 * 0) (Ring.v 0 * Ring.v 1) rfl))))
  have t := fun {a b : Real} (h : Real.Eqv a b) {c : Real} (h' : Real.Eqv b c) => Real.eqv_trans h h'
  refine ⟨fin uu vv uv uw vw (Real.eqv_refl _) (k u.x u.y u.z v.x v.y v.z w.x w.y w.z),
    fin (t (cyc _ _ _) uu) (t (cyc _ _ _) vv) (t (cyc _ _ _) uv) (t (cyc _ _ _) uw) (t (cyc _ _ _) vw) (cyc _ _ _) (k u.y u.z u.x v.y v.z v.x w.y w.z w.x),
    fin (t (Real.eqv_symm (cyc _ _ _)) uu) (t (Real.eqv_symm (cyc _ _ _)) vv) (t (Real.eqv_symm (cyc _ _ _)) uv) (t (Real.eqv_symm (cyc _ _ _)) uw)
      (t (Real.eqv_symm (cyc _ _ _)) vw) (Real.eqv_symm (cyc _ _ _)) (k u.z u.x u.y v.z v.x v.y w.z w.x w.y)⟩

theorem pick {h a b c e : Real} (hh : Real.Eqv (Real.add h h) Real.one) (z : Real.Eqv (Real.add (Real.add (Real.add a b) c) e) Real.zero) :
    Real.Eqv (Real.add (Real.mul (Real.add h h) a) (Real.mul h (Real.add (Real.add (Real.add a b) c) e))) a ∧
    Real.Eqv (Real.add (Real.mul (Real.add h h) a) (Real.neg (Real.mul h (Real.add (Real.add (Real.add a b) c) e)))) a :=
  ⟨Real.eqv_trans (Real.add_congr (Real.mul_congr hh (Real.eqv_refl a)) (Real.mul_congr (Real.eqv_refl h) z))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a]) (1 * Ring.v 1 + Ring.v 0 * 0) (Ring.v 1) rfl),
   Real.eqv_trans (Real.add_congr (Real.mul_congr hh (Real.eqv_refl a)) (Real.neg_congr (Real.mul_congr (Real.eqv_refl h) z)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a]) (1 * Ring.v 1 + -(Ring.v 0 * 0)) (Ring.v 1) rfl)⟩

/-- The frame of the three halfway points takes the tetrahedron's corners to the four corners. -/
theorem frame_tc {h : Real} (hh : Real.Eqv (Real.add h h) Real.one) {a b c e : Vec3} (z : Vec3.Eqv (Vec3.add (Vec3.add (Vec3.add a b) c) e) Vec3.zero) :
    Vec3.Eqv a (frame (mid h a b) (mid h a c) (mid h a e) (tc 0)) ∧ Vec3.Eqv b (frame (mid h a b) (mid h a c) (mid h a e) (tc 1)) ∧
    Vec3.Eqv c (frame (mid h a b) (mid h a c) (mid h a e) (tc 2)) ∧ Vec3.Eqv e (frame (mid h a b) (mid h a c) (mid h a e) (tc 3)) := by
  have E := fun (a b c e : Real) => Ring.env Real.cring [h, a, b, c, e]
  have k0 : ∀ {a b c e : Real}, Real.Eqv (Real.add (Real.add (Real.add a b) c) e) Real.zero → Real.Eqv a (Real.add (Real.add
      (Real.mul Real.one (Real.mul h (Real.add a b))) (Real.mul Real.one (Real.mul h (Real.add a c)))) (Real.mul Real.one (Real.mul h (Real.add a e)))) := fun {a b c e} z =>
    Real.eqv_trans (Real.eqv_symm (pick hh z).1) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a, b, c, e])
      ((Ring.v 0 + Ring.v 0) * Ring.v 1 + Ring.v 0 * (Ring.v 1 + Ring.v 2 + Ring.v 3 + Ring.v 4))
      (1 * (Ring.v 0 * (Ring.v 1 + Ring.v 2)) + 1 * (Ring.v 0 * (Ring.v 1 + Ring.v 3)) + 1 * (Ring.v 0 * (Ring.v 1 + Ring.v 4))) rfl)
  have k1 : ∀ {a b c e : Real}, Real.Eqv (Real.add (Real.add (Real.add a b) c) e) Real.zero → Real.Eqv b (Real.add (Real.add
      (Real.mul Real.one (Real.mul h (Real.add a b))) (Real.mul (Real.neg Real.one) (Real.mul h (Real.add a c)))) (Real.mul (Real.neg Real.one) (Real.mul h (Real.add a e)))) := fun {a b c e} z =>
    Real.eqv_trans (Real.eqv_symm (pick (a := b) (b := a) (c := c) (e := e) hh (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.add_comm b a) (Real.eqv_refl c)) (Real.eqv_refl e)) z)).2)
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a, b, c, e])
      ((Ring.v 0 + Ring.v 0) * Ring.v 2 + -(Ring.v 0 * (Ring.v 2 + Ring.v 1 + Ring.v 3 + Ring.v 4)))
      (1 * (Ring.v 0 * (Ring.v 1 + Ring.v 2)) + -1 * (Ring.v 0 * (Ring.v 1 + Ring.v 3)) + -1 * (Ring.v 0 * (Ring.v 1 + Ring.v 4))) rfl)
  have k2 : ∀ {a b c e : Real}, Real.Eqv (Real.add (Real.add (Real.add a b) c) e) Real.zero → Real.Eqv c (Real.add (Real.add
      (Real.mul (Real.neg Real.one) (Real.mul h (Real.add a b))) (Real.mul Real.one (Real.mul h (Real.add a c)))) (Real.mul (Real.neg Real.one) (Real.mul h (Real.add a e)))) := fun {a b c e} z =>
    Real.eqv_trans (Real.eqv_symm (pick (a := c) (b := a) (c := b) (e := e) hh (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, e])
      (Ring.v 2 + Ring.v 0 + Ring.v 1 + Ring.v 3) (Ring.v 0 + Ring.v 1 + Ring.v 2 + Ring.v 3) rfl) z)).2)
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a, b, c, e])
      ((Ring.v 0 + Ring.v 0) * Ring.v 3 + -(Ring.v 0 * (Ring.v 3 + Ring.v 1 + Ring.v 2 + Ring.v 4)))
      (-1 * (Ring.v 0 * (Ring.v 1 + Ring.v 2)) + 1 * (Ring.v 0 * (Ring.v 1 + Ring.v 3)) + -1 * (Ring.v 0 * (Ring.v 1 + Ring.v 4))) rfl)
  have k3 : ∀ {a b c e : Real}, Real.Eqv (Real.add (Real.add (Real.add a b) c) e) Real.zero → Real.Eqv e (Real.add (Real.add
      (Real.mul (Real.neg Real.one) (Real.mul h (Real.add a b))) (Real.mul (Real.neg Real.one) (Real.mul h (Real.add a c)))) (Real.mul Real.one (Real.mul h (Real.add a e)))) := fun {a b c e} z =>
    Real.eqv_trans (Real.eqv_symm (pick (a := e) (b := a) (c := b) (e := c) hh (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, c, e])
      (Ring.v 3 + Ring.v 0 + Ring.v 1 + Ring.v 2) (Ring.v 0 + Ring.v 1 + Ring.v 2 + Ring.v 3) rfl) z)).2)
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h, a, b, c, e])
      ((Ring.v 0 + Ring.v 0) * Ring.v 4 + -(Ring.v 0 * (Ring.v 4 + Ring.v 1 + Ring.v 2 + Ring.v 3)))
      (-1 * (Ring.v 0 * (Ring.v 1 + Ring.v 2)) + -1 * (Ring.v 0 * (Ring.v 1 + Ring.v 3)) + 1 * (Ring.v 0 * (Ring.v 1 + Ring.v 4))) rfl)
  exact ⟨⟨k0 z.1, k0 z.2.1, k0 z.2.2⟩, ⟨k1 z.1, k1 z.2.1, k1 z.2.2⟩, ⟨k2 z.1, k2 z.2.1, k2 z.2.2⟩, ⟨k3 z.1, k3 z.2.1, k3 z.2.2⟩⟩

/-- The exchange of the last two corners. -/
def sw : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ + 3 => 2

theorem lt_four {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, i < 4 → P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | _ + 4, h => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))).elim

/-- **Four corners as opposed as they can be are the tetrahedron, turned**: some rotation of space takes the tetrahedron's corners to them, in their order or with
the last two exchanged. -/
theorem Four.turned {v : Nat → Vec3} (H : Four v) : ∃ f, Vec3.IsRotation f ∧
    ((∀ i, i < 4 → Vec3.Eqv (v i) (f (tc i))) ∨ ∀ i, i < 4 → Vec3.Eqv (v i) (f (tc (sw i)))) := by
  obtain ⟨z, e⟩ := H.exact
  obtain ⟨h, hh⟩ : ∃ h, Real.Eqv (Real.add h h) Real.one := ⟨_, hh1⟩
  have l0 : 0 < 4 := Nat.succ_pos 3
  have l1 : 1 < 4 := Nat.succ_lt_succ (Nat.succ_pos 2)
  have l2 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1))
  have l3 : 3 < 4 := Nat.lt_succ_self 3
  have s := H.self
  have e01 := e 0 1 l0 l1 (fun e => Nat.noConfusion e)
  have e02 := e 0 2 l0 l2 (fun e => Nat.noConfusion e)
  have e03 := e 0 3 l0 l3 (fun e => Nat.noConfusion e)
  have e12 := e 1 2 l1 l2 (fun e => Nat.noConfusion (Nat.succ.inj e))
  have e13 := e 1 3 l1 l3 (fun e => Nat.noConfusion (Nat.succ.inj e))
  have e23 := e 2 3 l2 l3 (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e)))
  have r : ∀ {i j : Nat}, Real.Eqv (Vec3.dot (v i) (v j)) (Real.neg Real.one) → Real.Eqv (Vec3.dot (v j) (v i)) (Real.neg Real.one) := fun h =>
    Real.eqv_trans (dot_comm3 _ _) h
  have one : ∀ {a b : Vec3}, Real.Eqv (Vec3.dot a a) three → Real.Eqv (Vec3.dot b b) three → Real.Eqv (Vec3.dot a b) (Real.neg Real.one) →
      Real.Eqv (Vec3.dot (mid h a b) (mid h a b)) Real.one := fun {a b} ha hb hab =>
    Real.eqv_trans (mid_dot h a b a b) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.add_congr (Real.add_congr ha hab)
      (Real.add_congr (Real.eqv_trans (dot_comm3 b a) hab) hb))) (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h])
        (Ring.v 0 * Ring.v 0 * (1 + 1 + 1 + -1 + (-1 + (1 + 1 + 1)))) ((Ring.v 0 + Ring.v 0) * (Ring.v 0 + Ring.v 0)) rfl)
        (Real.eqv_trans (Real.mul_congr hh hh) (Ring.CRing.one_mul Real.cring Real.one))))
  have nil : ∀ {a b c : Vec3}, Real.Eqv (Vec3.dot a a) three → Real.Eqv (Vec3.dot a c) (Real.neg Real.one) → Real.Eqv (Vec3.dot a b) (Real.neg Real.one) →
      Real.Eqv (Vec3.dot b c) (Real.neg Real.one) → Real.Eqv (Vec3.dot (mid h a b) (mid h a c)) Real.zero := fun {a b c} ha hac hab hbc =>
    Real.eqv_trans (mid_dot h a b a c) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.add_congr (Real.add_congr ha hac)
      (Real.add_congr (Real.eqv_trans (dot_comm3 b a) hab) hbc))) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [h])
        (Ring.v 0 * Ring.v 0 * (1 + 1 + 1 + -1 + (-1 + -1))) 0 rfl))
  have uu := one (s 0 l0) (s 1 l1) e01
  have vv := one (s 0 l0) (s 2 l2) e02
  have ww := one (s 0 l0) (s 3 l3) e03
  have uv := nil (s 0 l0) e02 e01 e12
  have uw := nil (s 0 l0) e03 e01 e13
  have vw := nil (s 0 l0) e03 e02 e23
  have al := along_cross uu vv uv uw vw
  obtain ⟨t, ht⟩ : ∃ t, t = Vec3.dot (Vec3.cross (mid h (v 0) (v 1)) (mid h (v 0) (v 2))) (mid h (v 0) (v 3)) := ⟨_, rfl⟩
  rw [← ht] at al
  have tt : Real.Eqv (Real.mul t t) Real.one := by
    have a : Real.Eqv (Vec3.dot (mid h (v 0) (v 3)) (mid h (v 0) (v 3))) (Real.mul t (Vec3.dot (Vec3.cross (mid h (v 0) (v 1)) (mid h (v 0) (v 2))) (mid h (v 0) (v 3)))) :=
      Real.eqv_trans (Vec3.dot_congr al (Vec3.eqv_refl _)) (smul_dot t _ _)
    rw [← ht] at a
    exact Real.eqv_trans (Real.eqv_symm a) ww
  cases pm_one tt with
  | inl t1 =>
    have cw : Vec3.Eqv (mid h (v 0) (v 3)) (Vec3.cross (mid h (v 0) (v 1)) (mid h (v 0) (v 2))) := Vec3.eqv_trans al (smul_eq_one t1 _)
    have F := frame_tc hh z
    exact ⟨_, frame_isRotation (right_of uu vv ww uv uw vw cw), Or.inl (lt_four F.1 F.2.1 F.2.2.1 F.2.2.2)⟩
  | inr t1 =>
    have cw : Vec3.Eqv (mid h (v 0) (v 3)) (Vec3.neg (Vec3.cross (mid h (v 0) (v 1)) (mid h (v 0) (v 2)))) := Vec3.eqv_trans al (smul_eq_neg t1 _)
    have cw' : Vec3.Eqv (mid h (v 0) (v 2)) (Vec3.cross (mid h (v 0) (v 1)) (mid h (v 0) (v 3))) :=
      Vec3.eqv_symm (Vec3.eqv_trans (Vec3.cross_congr (Vec3.eqv_refl _) cw) (Vec3.eqv_trans (cross_neg _ _)
        (Vec3.eqv_trans (neg_congr3 (cross_twice uu uv)) (neg_neg3 _))))
    have F := frame_tc hh (a := v 0) (b := v 1) (c := v 3) (e := v 2) (Vec3.eqv_trans (add_swap _ _ _) z)
    exact ⟨_, frame_isRotation (right_of uu ww vv uw uv (Real.eqv_trans (dot_comm3 _ _) vw) cw'), Or.inr (lt_four F.1 F.2.1 F.2.2.2 F.2.2.1)⟩

theorem tc_four : Four tc := by
  have L : ∀ (x y z p q r : Ring.Expr) (N : Ring.Expr), Ring.check (x * p + y * q + z * r) N = true →
      Real.Eqv (Ring.eval Real.cring (Ring.env Real.cring []) (x * p + y * q + z * r)) (Ring.eval Real.cring (Ring.env Real.cring []) N) :=
    fun _ _ _ _ _ _ _ h => Ring.eqv_of_check Real.cring (Ring.env Real.cring []) _ _ h
  have o01 : Real.Eqv (Vec3.dot (tc 0) (tc 1)) (Real.neg Real.one) := L 1 1 1 1 (-1) (-1) (-1) rfl
  have o02 : Real.Eqv (Vec3.dot (tc 0) (tc 2)) (Real.neg Real.one) := L 1 1 1 (-1) 1 (-1) (-1) rfl
  have o03 : Real.Eqv (Vec3.dot (tc 0) (tc 3)) (Real.neg Real.one) := L 1 1 1 (-1) (-1) 1 (-1) rfl
  have o12 : Real.Eqv (Vec3.dot (tc 1) (tc 2)) (Real.neg Real.one) := L 1 (-1) (-1) (-1) 1 (-1) (-1) rfl
  have o13 : Real.Eqv (Vec3.dot (tc 1) (tc 3)) (Real.neg Real.one) := L 1 (-1) (-1) (-1) (-1) 1 (-1) rfl
  have o23 : Real.Eqv (Vec3.dot (tc 2) (tc 3)) (Real.neg Real.one) := L (-1) 1 (-1) (-1) (-1) 1 (-1) rfl
  have w : ∀ {i j : Nat}, Real.Eqv (Vec3.dot (tc i) (tc j)) (Real.neg Real.one) → Real.Le (Vec3.dot (tc i) (tc j)) (Real.neg Real.one) := Real.le_of_eqv
  have w' : ∀ {i j : Nat}, Real.Eqv (Vec3.dot (tc j) (tc i)) (Real.neg Real.one) → Real.Le (Vec3.dot (tc i) (tc j)) (Real.neg Real.one) := fun h =>
    Real.le_of_eqv (Real.eqv_trans (dot_comm3 _ _) h)
  have s0 : Real.Eqv (Vec3.dot (tc 0) (tc 0)) three := L 1 1 1 1 1 1 (1 + 1 + 1) rfl
  have s1 : Real.Eqv (Vec3.dot (tc 1) (tc 1)) three := L 1 (-1) (-1) 1 (-1) (-1) (1 + 1 + 1) rfl
  have s2 : Real.Eqv (Vec3.dot (tc 2) (tc 2)) three := L (-1) 1 (-1) (-1) 1 (-1) (1 + 1 + 1) rfl
  have s3 : Real.Eqv (Vec3.dot (tc 3) (tc 3)) three := L (-1) (-1) 1 (-1) (-1) 1 (1 + 1 + 1) rfl
  exact ⟨lt_four s0 s1 s2 s3, fun i j hi hj => lt_four (P := fun i => i ≠ j → Real.Le (Vec3.dot (tc i) (tc j)) (Real.neg Real.one))
    (lt_four (P := fun j => 0 ≠ j → Real.Le (Vec3.dot (tc 0) (tc j)) (Real.neg Real.one)) (fun n => (n rfl).elim) (fun _ => w o01) (fun _ => w o02) (fun _ => w o03) j hj)
    (lt_four (P := fun j => 1 ≠ j → Real.Le (Vec3.dot (tc 1) (tc j)) (Real.neg Real.one)) (fun _ => w' o01) (fun n => (n rfl).elim) (fun _ => w o12) (fun _ => w o13) j hj)
    (lt_four (P := fun j => 2 ≠ j → Real.Le (Vec3.dot (tc 2) (tc j)) (Real.neg Real.one)) (fun _ => w' o02) (fun _ => w' o12) (fun n => (n rfl).elim) (fun _ => w o23) j hj)
    (lt_four (P := fun j => 3 ≠ j → Real.Le (Vec3.dot (tc 3) (tc j)) (Real.neg Real.one)) (fun _ => w' o03) (fun _ => w' o13) (fun _ => w' o23) (fun n => (n rfl).elim) j hj) i hi⟩

theorem sw_lt : ∀ i, i < 4 → sw i < 4 := lt_four (Nat.succ_pos 3) (Nat.succ_lt_succ (Nat.succ_pos 2)) (Nat.lt_succ_self 3) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))
theorem sw_sw : ∀ i, i < 4 → sw (sw i) = i := lt_four rfl rfl rfl rfl

/-- A rotation keeps corners as opposed as they were. -/
theorem Four.rotate {v w : Nat → Vec3} {f : Vec3 → Vec3} (H : Four v) (hf : Vec3.IsRotation f) (σ : Nat → Nat) (hσ : ∀ i, i < 4 → σ i < 4)
    (inj : ∀ i, i < 4 → σ (σ i) = i) (h : ∀ i, i < 4 → Vec3.Eqv (w i) (f (v (σ i)))) : Four w :=
  ⟨fun i hi => Real.eqv_trans (Vec3.dot_congr (h i hi) (h i hi)) (Real.eqv_trans (hf.dot _ _) (H.self _ (hσ i hi))),
   fun i j hi hj ne => Real.le_congr' (Real.eqv_symm (Real.eqv_trans (Vec3.dot_congr (h i hi) (h j hj)) (hf.dot _ _))) (Real.eqv_refl _)
     (H.pair _ _ (hσ i hi) (hσ j hj) fun e => ne ((inj i hi).symm.trans ((congrArg σ e).trans (inj j hj))))⟩

/-- **As opposed as they can be: exactly the tetrahedron, turned.** -/
theorem four_iff (v : Nat → Vec3) : Four v ↔ ∃ f, Vec3.IsRotation f ∧
    ((∀ i, i < 4 → Vec3.Eqv (v i) (f (tc i))) ∨ ∀ i, i < 4 → Vec3.Eqv (v i) (f (tc (sw i)))) :=
  ⟨Four.turned, fun ⟨_, hf, h⟩ => h.elim (tc_four.rotate hf (fun i => i) (fun _ h => h) (fun _ _ => rfl)) (tc_four.rotate hf sw sw_lt sw_sw)⟩

/-- The four corners are those of the tetrahedron of modules 60 and 68. -/
theorem tc_vertex (v : Vec3) : Hurwitz.IsVertex v ↔ ∃ i, i < 4 ∧ Vec3.Eqv v (tc i) := by
  have n1 : Real.Eqv (Real.ofRat (SFrac.neg SFrac.one)) (Real.neg Real.one) := Real.eqv_symm (Circle.ofRat_neg SFrac.one)
  have r := Real.eqv_refl Real.one
  constructor
  · intro ⟨w, hw, e⟩
    cases hw with
    | head => exact ⟨0, Nat.succ_pos 3, Vec3.eqv_trans e ⟨r, r, r⟩⟩
    | tail _ hw => cases hw with
      | head => exact ⟨1, Nat.succ_lt_succ (Nat.succ_pos 2), Vec3.eqv_trans e ⟨r, n1, n1⟩⟩
      | tail _ hw => cases hw with
        | head => exact ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)), Vec3.eqv_trans e ⟨n1, r, n1⟩⟩
        | tail _ hw => cases hw with
          | head => exact ⟨3, Nat.lt_succ_self 3, Vec3.eqv_trans e ⟨n1, n1, r⟩⟩
          | tail _ hw => exact nomatch hw
  · intro ⟨i, hi, e⟩
    have s := fun {a b : Real} (h : Real.Eqv a b) => Real.eqv_symm h
    exact lt_four (P := fun i => Vec3.Eqv v (tc i) → Hurwitz.IsVertex v)
      (fun e => ⟨_, List.Mem.head _, Vec3.eqv_trans e ⟨r, r, r⟩⟩)
      (fun e => ⟨_, List.Mem.tail _ (List.Mem.head _), Vec3.eqv_trans e ⟨r, s n1, s n1⟩⟩)
      (fun e => ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), Vec3.eqv_trans e ⟨s n1, r, s n1⟩⟩)
      (fun e => ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), Vec3.eqv_trans e ⟨s n1, s n1, r⟩⟩) i hi e

/-! ## Such corners hold the centre inside (75) -/

/-- A vector's first three coordinates, as a point of space. -/
def toS (x : Vec) : Vec3 := ⟨x 0, x 1, x 2⟩

theorem lt_three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, i < 3 → P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | _ + 3, h => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))).elim

theorem ofS_congr {v w : Vec3} (h : Vec3.Eqv v w) : ∀ i, i < 3 → Real.Eqv (ofS v i) (ofS w i) := lt_three h.1 h.2.1 h.2.2

/-- A rotation carries what some corners reach to what their images reach. -/
theorem cone_turn {I J : Type} {V : I → Vec} {W : J → Vec} {l' : List J} {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) : ∀ {l : List I} {s : Real} {x : Vec},
    (∀ c, c ∈ l → ∃ c', c' ∈ l' ∧ ∀ i, i < 3 → Real.Eqv (W c' i) (ofS (f (toS (V c))) i)) → Cone 3 V l s x → Cone 3 W l' s (ofS (f (toS x)))
  | [], _, x, _, h => by
    have z : Vec3.Eqv (toS x) (Vec3.smul Real.zero Vec3.zero) :=
      have k := fun {t : Real} (e : Real.Eqv t Real.zero) => Real.eqv_trans e (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 0 (0 * 0) rfl)
      ⟨k (h.2 0 (Nat.succ_pos 2)), k (h.2 1 (Nat.succ_lt_succ (Nat.succ_pos 1))), k (h.2 2 (Nat.lt_succ_self 2))⟩
    have fz : Vec3.Eqv (f (toS x)) Vec3.zero := Vec3.eqv_trans (hf.congr z) (Vec3.eqv_trans (hf.smul _ _)
      ⟨Ring.CRing.zero_mul Real.cring _, Ring.CRing.zero_mul Real.cring _, Ring.CRing.zero_mul Real.cring _⟩)
    exact cone_congr (Real.eqv_symm h.1) (fun i hi => Real.eqv_symm (Real.eqv_trans (ofS_congr fz i hi) (lt_three (P := fun i => Real.Eqv (ofS Vec3.zero i) Real.zero) (Real.eqv_refl _) (Real.eqv_refl _) (Real.eqv_refl _) i hi))) (cone_zero l')
  | c :: l, s, x, m, ⟨k, t, y, hk, hy, e, g⟩ => by
    obtain ⟨c', hc, ec⟩ := m c (List.Mem.head _)
    have a := cone_ax hk (cone_turn hf (fun c hc => m c (List.Mem.tail _ hc)) hy) (cone_corner hc (V := W) (d := 3))
    have x1 : Vec3.Eqv (toS x) (Vec3.add (Vec3.smul k (toS (V c))) (toS y)) := ⟨g 0 (Nat.succ_pos 2), g 1 (Nat.succ_lt_succ (Nat.succ_pos 1)), g 2 (Nat.lt_succ_self 2)⟩
    have x2 := Vec3.eqv_trans (hf.congr x1) (Vec3.eqv_trans (hf.add _ _) (Vec3.add_congr (hf.smul _ _) (Vec3.eqv_refl _)))
    refine cone_congr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t, k]) (Ring.v 0 + Ring.v 1 * 1) (Ring.v 1 + Ring.v 0) rfl) (Real.eqv_symm e)) (fun i hi => ?_) a
    refine Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl k) (ec i hi))) (Real.eqv_symm (Real.eqv_trans (ofS_congr x2 i hi) ?_))
    exact lt_three (P := fun i => Real.Eqv (ofS (Vec3.add (Vec3.smul k (f (toS (V c)))) (f (toS y))) i) (Real.add (ofS (f (toS y)) i) (Real.mul k (ofS (f (toS (V c))) i))))
      (Real.add_comm _ _) (Real.add_comm _ _) (Real.add_comm _ _) i hi

/-- A rotation can be undone. -/
theorem undo {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) (w : Vec3) : ∃ y, Vec3.Eqv (f y) w := by
  obtain ⟨q, hq, e⟩ := Axis.rotation_is_spin hf
  have hq' : Quat.NormOne (Quat.conj q) := Real.eqv_trans (Vec3.nsq_conj q) hq
  have cc : NumberTheory.Quat.Eqv (Quat.conj (Quat.conj q)) q :=
    ⟨Real.eqv_refl _, Ring.CRing.neg_neg Real.cring _, Ring.CRing.neg_neg Real.cring _, Ring.CRing.neg_neg Real.cring _⟩
  exact ⟨Vec3.rot (Quat.conj q) w, Vec3.eqv_trans (e _) (Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_symm cc) (Vec3.eqv_refl _)) (Vec3.rot_conj_rot hq' w))⟩

/-- A coordinate of a unit vector lies between `−1` and `1`. -/
theorem coord_le {a r : Real} (hr : Real.NonNeg r) (h : Real.Eqv (Real.add (Real.mul a a) r) Real.one) : Real.Le (Real.neg Real.one) a ∧ Real.Le a Real.one := by
  have k : ∀ {b : Real}, Real.Eqv (Real.add (Real.mul b b) r) Real.one → Real.Le b Real.one := fun {b} h => Real.le_of_not_lt fun l => by
    have q := Real.mul_self_lt_mul_self Real.nonNeg_one l
    exact Real.not_lt_of_le (le_of_sub hr (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b, r]) (Ring.v 1) (Ring.v 0 * Ring.v 0 + Ring.v 1 + -(Ring.v 0 * Ring.v 0)) rfl)
      (Real.add_congr (Real.eqv_trans h (Real.eqv_symm (Ring.CRing.one_mul Real.cring Real.one))) (Real.eqv_refl _)))) q
  have b := k (b := Real.neg a) (Real.eqv_trans (Real.add_congr (Ring.CRing.neg_mul_neg Real.cring a a) (Real.eqv_refl r)) h)
  exact ⟨Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) (1 + -(-Ring.v 0)) (Ring.v 0 + -(-1)) rfl) b, k h⟩

/-- A unit vector of space, as coordinates, scaled by `e`, lies in the box of size `e`. -/
theorem unit_box {y : Vec3} (hy : Real.Eqv (Vec3.dot y y) Real.one) {e : Real} (he : Real.NonNeg e) : Box 3 e (sm e (ofS y)) := by
  have s := Real.nonNeg_mul_self
  have g : ∀ {a : Real}, Real.Le (Real.neg Real.one) a ∧ Real.Le a Real.one → Real.Le (Real.neg e) (Real.mul e a) ∧ Real.Le (Real.mul e a) e := fun {a} h =>
    ⟨Real.le_congr' (Ring.eqv_of_check Real.cring (Ring.env Real.cring [e]) (Ring.v 0 * -1) (-Ring.v 0) rfl) (Real.eqv_refl _) (Real.mul_le_mul_of_nonNeg_left h.1 he),
      Real.le_congr' (Real.eqv_refl _) (Ring.CRing.mul_one Real.cring e) (Real.mul_le_mul_of_nonNeg_left h.2 he)⟩
  exact lt_three
    (g (coord_le (Real.nonNeg_add (s y.y) (s y.z)) (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [y.x, y.y, y.z])
      (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) hy)))
    (g (coord_le (Real.nonNeg_add (s y.x) (s y.z)) (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [y.x, y.y, y.z])
      (Ring.v 1 * Ring.v 1 + (Ring.v 0 * Ring.v 0 + Ring.v 2 * Ring.v 2)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) hy)))
    (g (coord_le (Real.nonNeg_add (s y.x) (s y.y)) (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [y.x, y.y, y.z])
      (Ring.v 2 * Ring.v 2 + (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) hy)))

/-- **Turning a solid keeps the centre inside.** -/
theorem inside_turn {I J : Type} {V : I → Vec} {W : J → Vec} {l : List I} {l' : List J} {f : Vec3 → Vec3} (hf : Vec3.IsRotation f)
    (m : ∀ c, c ∈ l → ∃ c', c' ∈ l' ∧ ∀ i, i < 3 → Real.Eqv (W c' i) (ofS (f (toS (V c))) i)) (h : Inside 3 l V) : Inside 3 l' W := by
  obtain ⟨e, pe, H⟩ := h
  obtain ⟨k, pk, hk⟩ := inv_pos pe
  have reach : ∀ w : Vec3, Real.Eqv (Vec3.dot w w) Real.one → Cone 3 W l' (Real.mul k Real.one) (ofS w) := fun w hw => by
    obtain ⟨y, hy⟩ := undo hf w
    have yy : Real.Eqv (Vec3.dot y y) Real.one := Real.eqv_trans (Real.eqv_symm (hf.dot y y)) (Real.eqv_trans (Vec3.dot_congr hy hy) hw)
    have a := cone_sm (Real.nonNeg_of_pos pk) (cone_turn hf m (H _ (unit_box yy (Real.nonNeg_of_pos pe))))
    have b : Vec3.Eqv (f (toS (sm e (ofS y)))) (Vec3.smul e w) := Vec3.eqv_trans (hf.smul e y) (Vec3.smul_congr e hy)
    have q : ∀ t : Real, Real.Eqv (Real.mul k (Real.mul e t)) t := fun t => Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, e, t]) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * Ring.v 0 * Ring.v 2) rfl)
      (Real.eqv_trans (Real.mul_congr hk (Real.eqv_refl t)) (Ring.CRing.one_mul Real.cring t))
    exact cone_congr (Real.eqv_refl _) (fun i hi => Real.eqv_trans (Real.mul_congr (Real.eqv_refl k) (ofS_congr b i hi))
      (lt_three (P := fun i => Real.Eqv (Real.mul k (ofS (Vec3.smul e w) i)) (ofS w i)) (q _) (q _) (q _) i hi)) a
  have r := Real.eqv_refl
  have nz : Real.Eqv (Real.neg Real.zero) (Real.neg Real.zero) := r _
  have un : ∀ {w : Vec3}, Real.Eqv (Vec3.dot w w) Real.one → Real.Eqv (Vec3.dot (Vec3.neg w) (Vec3.neg w)) Real.one := fun {w} h =>
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.x, w.y, w.z]) (-Ring.v 0 * -Ring.v 0 + -Ring.v 1 * -Ring.v 1 + -Ring.v 2 * -Ring.v 2)
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) h
  have A : ∀ (j : Nat) (w : Vec3), Real.Eqv (Vec3.dot w w) Real.one → (∀ i, i < 3 → Real.Eqv (ofS w i) (unit j i)) →
      (∃ a, Cone 3 W l' a (unit j)) ∧ ∃ b, Cone 3 W l' b (back j) := fun j w hw u =>
    ⟨⟨_, cone_congr (r _) u (reach w hw)⟩, _, cone_congr (r _) (fun i hi => Real.eqv_trans
      (lt_three (P := fun i => Real.Eqv (ofS (Vec3.neg w) i) (Real.neg (ofS w i))) (r _) (r _) (r _) i hi) (Real.neg_congr (u i hi))) (reach _ (un hw))⟩
  have B : ∀ j, j < 3 → (∃ a, Cone 3 W l' a (unit j)) ∧ ∃ b, Cone 3 W l' b (back j) :=
    lt_three (A 0 Vec3.e1 Vec3.dot_axes.1 (lt_three (r _) (r _) (r _))) (A 1 Vec3.e2 Vec3.dot_axes.2.1 (lt_three (r _) (r _) (r _)))
      (A 2 Vec3.e3 Vec3.dot_axes.2.2.1 (lt_three (r _) (r _) (r _)))
  refine inside_of_axes ⟨_, ?_, cone_congr (r _) (fun i hi => ?_) (cone_ax Real.nonNeg_one (reach Vec3.e1 Vec3.dot_axes.1) (reach _ (un Vec3.dot_axes.1)))⟩ B
  · exact Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [k]) (Ring.v 0 + Ring.v 0) (Ring.v 0 * 1 + 1 * (Ring.v 0 * 1)) rfl) (Real.pos_add pk pk)
  · have q : ∀ t : Real, Real.Eqv (Real.add t (Real.mul Real.one (Real.neg t))) Real.zero := fun t =>
      Ring.eqv_of_check Real.cring (Ring.env Real.cring [t]) (Ring.v 0 + 1 * -Ring.v 0) 0 rfl
    exact lt_three (P := fun i => Real.Eqv (Real.add (ofS Vec3.e1 i) (Real.mul Real.one (ofS (Vec3.neg Vec3.e1) i))) Real.zero) (q _) (q _) (q _) i hi

/-- Module 59's corner with signs `s`, for the four of its tetrahedron, as one of `tc`. -/
def tn : Polar.B3 → Nat
  | (true, true, true) => 0
  | (true, true, false) => 1
  | (true, false, true) => 1
  | (true, false, false) => 1
  | (false, true, true) => 2
  | (false, true, false) => 2
  | (false, false, true) => 3
  | (false, false, false) => 3

theorem tet_tc : ∀ c, c ∈ Polar.tIdx → tn c < 4 ∧ Vec3.Eqv (toS (ofV3 (Polar.vert c))) (tc (tn c)) := fun c hc => by
  have r := Vec3.eqv_refl
  cases hc with
  | head => exact ⟨Nat.lt_succ_self 3, r _⟩
  | tail _ hc => cases hc with
    | head => exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)), r _⟩
    | tail _ hc => cases hc with
      | head => exact ⟨Nat.succ_lt_succ (Nat.succ_pos 2), r _⟩
      | tail _ hc => cases hc with
        | head => exact ⟨Nat.succ_pos 3, r _⟩
        | tail _ hc => exact nomatch hc

theorem mem_four : ∀ i, i < 4 → i ∈ [0, 1, 2, 3] :=
  lt_four (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

/-- **Four corners as opposed as they can be hold the centre inside.** -/
theorem Four.inside {v : Nat → Vec3} (H : Four v) : Inside 3 [0, 1, 2, 3] (fun i => ofS (v i)) := by
  obtain ⟨f, hf, h⟩ := H.turned
  have go : ∀ σ : Nat → Nat, (∀ i, i < 4 → σ i < 4) → (∀ i, i < 4 → σ (σ i) = i) → (∀ i, i < 4 → Vec3.Eqv (v i) (f (tc (σ i)))) →
      Inside 3 [0, 1, 2, 3] (fun i => ofS (v i)) := fun σ hσ inv h =>
    inside_turn hf (fun c hc => by
      obtain ⟨hn, e⟩ := tet_tc c hc
      have a := h (σ (tn c)) (hσ _ hn)
      rw [inv _ hn] at a
      exact ⟨σ (tn c), mem_four _ (hσ _ hn), ofS_congr (Vec3.eqv_trans a (hf.congr (Vec3.eqv_symm e)))⟩) tet_inside
  exact h.elim (go (fun i => i) (fun _ h => h) (fun _ _ => rfl)) (go sw sw_lt sw_sw)

/-! ## The line and the plane reach their bounds too -/

/-- The line's two corners, `1` and `−1`. -/
def lineV : Nat → Vec
  | 0 => fun _ => Real.one
  | _ + 1 => fun _ => Real.neg Real.one

theorem natR_one : Real.Eqv (Real.natR 1) Real.one :=
  Real.eqv_trans (Real.natR_succ 0) (Real.eqv_trans (Real.add_congr Real.natR_zero (Real.eqv_refl _)) (Ring.CRing.zero_add Real.cring _))
theorem natR_two : Real.Eqv (Real.natR 2) (Real.add Real.one Real.one) := Real.eqv_trans (Real.natR_succ 1) (Real.add_congr natR_one (Real.eqv_refl _))

theorem lt_two {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, i < 2 → P i
  | 0, _ => h0
  | 1, _ => h1
  | _ + 2, h => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))).elim

/-- **On the line, `1` and `−1` are as opposed as two corners can be** (scalar product `−1`). -/
theorem line_opposed : AsOpposed 1 1 Real.one lineV := by
  have g : ∀ i j, Real.Eqv (dot 1 (lineV i) (lineV j)) (Real.neg Real.one) → Real.Le (Real.mul (Real.natR 1) (dot 1 (lineV i) (lineV j))) (Real.neg Real.one) := fun i j h =>
    Real.le_of_eqv (Real.eqv_trans (Real.mul_congr natR_one h) (Ring.CRing.one_mul Real.cring _))
  have a : Real.Eqv (dot 1 (lineV 0) (lineV 1)) (Real.neg Real.one) := Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 + 1 * -1) (-1) rfl
  have s0 : Real.Eqv (dot 1 (lineV 0) (lineV 0)) Real.one := Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 + 1 * 1) 1 rfl
  have s1 : Real.Eqv (dot 1 (lineV 1) (lineV 1)) Real.one := Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 + -1 * -1) 1 rfl
  exact ⟨lt_two s0 s1, fun i j hi hj => lt_two (P := fun i => i ≠ j → Real.Le (Real.mul (Real.natR 1) (dot 1 (lineV i) (lineV j))) (Real.neg Real.one))
    (lt_two (P := fun j => 0 ≠ j → Real.Le (Real.mul (Real.natR 1) (dot 1 (lineV 0) (lineV j))) (Real.neg Real.one)) (fun n => (n rfl).elim) (fun _ => g 0 1 a) j hj)
    (lt_two (P := fun j => 1 ≠ j → Real.Le (Real.mul (Real.natR 1) (dot 1 (lineV 1) (lineV j))) (Real.neg Real.one))
      (fun _ => g 1 0 (Real.eqv_trans (dot_comm 1 _ _) a)) (fun n => (n rfl).elim) j hj) i hi⟩

/-- `√3`. -/
def r3 : Real := Real.sqrt three
theorem r3_sq : Real.Eqv (Real.mul r3 r3) three :=
  Real.sqrt_mul_self (Real.nonNeg_add (Real.nonNeg_add Real.nonNeg_one Real.nonNeg_one) Real.nonNeg_one)

/-- **In the plane, the regular triangle `(2, 0), (−1, √3), (−1, −√3)` is as opposed as three corners can be** (squared length 4, scalar products −2: half as opposed as
negatives). -/
theorem plane_opposed : AsOpposed 2 2 (Real.add three Real.one) (planeV r3) := by
  obtain ⟨t, ht⟩ : ∃ t, t = r3 := ⟨_, rfl⟩
  have tt : Real.Eqv (Real.mul t t) three := ht ▸ r3_sq
  rw [← ht]
  let M := Real.neg (Real.add Real.one Real.one)
  have g : ∀ i j, Real.Eqv (dot 2 (planeV t i) (planeV t j)) M → Real.Le (Real.mul (Real.natR 2) (dot 2 (planeV t i) (planeV t j))) (Real.neg (Real.add three Real.one)) :=
    fun i j h => Real.le_of_eqv (Real.eqv_trans (Real.mul_congr natR_two h) (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) ((1 + 1) * -(1 + 1)) (-(1 + 1 + 1 + 1)) rfl))
  have a01 : Real.Eqv (dot 2 (planeV t 0) (planeV t 1)) M := Ring.eqv_of_check Real.cring (Ring.env Real.cring [t]) (0 + (1 + 1) * -1 + 0 * Ring.v 0) (-(1 + 1)) rfl
  have a02 : Real.Eqv (dot 2 (planeV t 0) (planeV t 2)) M := Ring.eqv_of_check Real.cring (Ring.env Real.cring [t]) (0 + (1 + 1) * -1 + 0 * -Ring.v 0) (-(1 + 1)) rfl
  have a12 : Real.Eqv (dot 2 (planeV t 1) (planeV t 2)) M := Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t]) (0 + -1 * -1 + Ring.v 0 * -Ring.v 0) (1 + -(Ring.v 0 * Ring.v 0)) rfl)
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.neg_congr tt)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + -(1 + 1 + 1)) (-(1 + 1)) rfl))
  have s0 : Real.Eqv (dot 2 (planeV t 0) (planeV t 0)) (Real.add three Real.one) := Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 + (1 + 1) * (1 + 1) + 0 * 0) (1 + 1 + 1 + 1) rfl
  have s1 : Real.Eqv (dot 2 (planeV t 1) (planeV t 1)) (Real.add three Real.one) := Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t]) (0 + -1 * -1 + Ring.v 0 * Ring.v 0) (Ring.v 0 * Ring.v 0 + 1) rfl) (Real.add_congr tt (Real.eqv_refl _))
  have s2 : Real.Eqv (dot 2 (planeV t 2) (planeV t 2)) (Real.add three Real.one) := Real.eqv_trans
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [t]) (0 + -1 * -1 + -Ring.v 0 * -Ring.v 0) (Ring.v 0 * Ring.v 0 + 1) rfl) (Real.add_congr tt (Real.eqv_refl _))
  have c : ∀ {i j : Nat}, Real.Eqv (dot 2 (planeV t j) (planeV t i)) M → Real.Eqv (dot 2 (planeV t i) (planeV t j)) M := fun h => Real.eqv_trans (dot_comm 2 _ _) h
  let P : Nat → Nat → Prop := fun i j => i ≠ j → Real.Le (Real.mul (Real.natR 2) (dot 2 (planeV t i) (planeV t j))) (Real.neg (Real.add three Real.one))
  exact ⟨lt_three s0 s1 s2, fun i j hi hj => lt_three (P := fun i => P i j)
    (lt_three (P := P 0) (fun n => (n rfl).elim) (fun _ => g 0 1 a01) (fun _ => g 0 2 a02) j hj)
    (lt_three (P := P 1) (fun _ => g 1 0 (c a01)) (fun n => (n rfl).elim) (fun _ => g 1 2 a12) j hj)
    (lt_three (P := P 2) (fun _ => g 2 0 (c a02)) (fun _ => g 2 1 (c a12)) (fun n => (n rfl).elim) j hj) i hi⟩

/-! ## The bound is the best possible, where it is reached -/

local notation "v0" => Ring.v 0
local notation "v1" => Ring.v 1
local notation "v2" => Ring.v 2
local notation "v3" => Ring.v 3

/-- **No configuration beats the bound**: whatever bounds `m` times every scalar product from above is at least `−r`. -/
theorem optimal {d m : Nat} {r s : Real} {V : Nat → Vec} (hs : ∀ i, i < m + 2 → Real.Eqv (dot d (V i) (V i)) r)
    (h : ∀ i j, i < m + 2 → j < m + 2 → i ≠ j → Real.Le (Real.mul (Real.natR (m + 1)) (dot d (V i) (V j))) s) : Real.Le (Real.neg r) s :=
  Real.le_of_not_lt fun l => no_more hs fun i j hi hj ne => lt_of h l i j hi hj ne
where
  aux {a b c : Real} (h : Real.Le a b) (l : Real.Lt b c) : Real.Lt a c :=
    Real.pos_congr (chk [a, b, c] (v2 + -v1 + (v1 + -v0)) (v2 + -v0) rfl) (Real.pos_of_pos_of_le l (le_of_sub h (chk [Real.add c (Real.neg b), Real.add b (Real.neg a)] v1 (v0 + v1 + -v0) rfl)))
  lt_of {I : Nat} {f : Nat → Nat → Real} {s t : Real} (h : ∀ i j, i < I → j < I → i ≠ j → Real.Le (f i j) s) (l : Real.Lt s t) :
    ∀ i j, i < I → j < I → i ≠ j → Real.Lt (f i j) t := fun i j hi hj ne => aux (h i j hi hj ne) l

/-- **Three or more corners of positive length are not all negatives of each other**, in any number of directions. -/
theorem not_all_opposite {d m : Nat} {r : Real} {V : Nat → Vec} (pr : Real.Pos r) (hs : ∀ i, i < m + 3 → Real.Eqv (dot d (V i) (V i)) r) :
    ¬ ∀ i j, i < m + 3 → j < m + 3 → i ≠ j → ∀ k, k < d → Real.Eqv (V j k) (Real.neg (V i k)) := fun h =>
  no_more hs fun i j hi hj ne => by
    have e : Real.Eqv (dot d (V i) (V j)) (Real.neg r) := Real.eqv_trans (dot_congr d (fun _ _ => Real.eqv_refl _) (fun k hk => Real.eqv_trans (h i j hi hj ne k hk)
      (chk [V i k] (-v0) (-1 * v0) rfl))) (Real.eqv_trans (dot_sm_right d (Real.neg Real.one) (V i) (V i)) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (hs i hi)) (chk [r] (-1 * v0) (-v0) rfl)))
    exact Real.pos_congr (Real.eqv_trans (chk [Real.natR (m+1), r] (v0 * v1) (-v1 + -((v0 + 1) * -v1)) rfl)
      (Real.add_congr (Real.eqv_refl _) (Real.neg_congr (Real.mul_congr (Real.eqv_symm (Real.natR_succ (m+1))) (Real.eqv_symm e))))) (Real.pos_mul (natR_pos m) pr)

/-- **With too few directions the bound is not reached**: not by three corners on a line … -/
theorem line_three_not {r : Real} {V : Nat → Vec} (pr : Real.Pos r) : ¬ AsOpposed 1 2 r V := fun h => by
  have z := (cancel h).1 0 (Nat.succ_pos 0)
  have e := fun i j hi hj ne => (cancel h).2 i j hi hj ne
  have l0 : 0 < 3 := Nat.succ_pos 2
  have l1 : 1 < 3 := Nat.succ_lt_succ (Nat.succ_pos 1)
  have l2 : 2 < 3 := Nat.lt_succ_self 2
  have a := e 0 1 l0 l1 (fun e => Nat.noConfusion e)
  have b := e 0 2 l0 l2 (fun e => Nat.noConfusion e)
  have s := h.1 0 l0
  have a' := Real.eqv_trans (Real.mul_congr (Real.eqv_symm natR_two) (Real.eqv_refl _)) a
  have s1 := h.1 1 l1
  have s2 := h.1 2 l2
  have c := Real.eqv_trans (Real.mul_congr (Real.eqv_symm natR_two) (Real.eqv_refl _)) b
  -- (ab)² = r², but 2ab = -r
  have q1 : Real.Eqv (Real.mul r r) (Real.mul (dot 1 (V 0) (V 1)) (dot 1 (V 0) (V 1))) := Real.eqv_trans (Real.mul_congr (Real.eqv_symm s) (Real.eqv_symm s1))
    (chk [V 0 0, V 1 0] ((0 + v0*v0)*(0+v1*v1)) ((0 + v0*v1)*(0+v0*v1)) rfl)
  have q2 : Real.Eqv (Real.mul (Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one)) (Real.mul r r)) (Real.mul r r) :=
    Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) q1) (Real.eqv_trans (chk [dot 1 (V 0) (V 1)] ((1+1+(1+1))*(v0*v0)) (((1+1)*v0)*((1+1)*v0)) rfl)
      (Real.eqv_trans (Real.mul_congr a' a') (chk [r] (-v0 * -v0) (v0*v0) rfl)))
  have p := Real.pos_mul pr pr
  have p3 := Real.pos_add p (Real.pos_add p p)
  have : Real.Eqv (Real.add (Real.mul r r) (Real.add (Real.mul r r) (Real.mul r r))) Real.zero :=
    Real.eqv_trans (chk [Real.mul r r] (v0+(v0+v0)) ((1+1+(1+1))*v0 + -v0) rfl) (Real.eqv_trans (Real.add_congr q2 (Real.eqv_refl _)) (chk [Real.mul r r] (v0 + -v0) 0 rfl))
  exact not_pos_of_le (Real.le_of_eqv this) p3

/-- … nor by four corners of space that lie in one plane. -/
theorem plane_four_not {v : Nat → Vec3} (H : Four v) : ¬ ∀ i, i < 4 → Real.Eqv (v i).z Real.zero := fun h => by
  have o : Outside 3 [0,1,2,3] (fun i => ofS (v i)) := ⟨unit 2, fun c hc => by
    have hc' : c < 4 := by
      cases hc with
      | head => exact Nat.succ_pos 3
      | tail _ hc => cases hc with
        | head => exact Nat.succ_lt_succ (Nat.succ_pos 2)
        | tail _ hc => cases hc with
          | head => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1))
          | tail _ hc => cases hc with
            | head => exact Nat.lt_succ_self 3
            | tail _ hc => exact nomatch hc
    exact Real.le_of_eqv (Real.eqv_trans (dot_comm 3 _ _) (Real.eqv_trans (dot_unit 3 _ (Nat.lt_succ_self 2)) (h c hc'))),
    2, Nat.lt_succ_self 2, by rw [show unit 2 2 = Real.one from ext_self _ _ _]; exact apart_of_pos Real.pos_one⟩
  exact not_both ⟨H.inside, o⟩

/-- `Four` is `AsOpposed` for four corners of space of squared length 3. -/
theorem four_iff_asOpposed (v : Nat → Vec3) : Four v ↔ AsOpposed 3 3 three (fun i => ofS (v i)) := by
  refine ⟨Four.asOpposed, fun h => ⟨fun i hi => Real.eqv_trans (Real.eqv_symm (dot_ofS _ _)) (h.1 i hi), fun i j hi hj ne => ?_⟩⟩
  have pp := natR_pos 2
  refine Circle.le_of_mul_le_mul_pos pp (Real.le_congr' (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (dot_ofS _ _)) (Real.mul_comm _ _))
    (Real.eqv_trans (chk [] (-(1+1+1)) (-1*(1+1+1)) rfl) (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm natR_three))) (h.2 i j hi hj ne))

/-- **On the line**: two corners of any length are as opposed as they can be exactly when each is the negative of the other. -/
theorem line_iff' (r : Real) (V : Nat → Vec) : AsOpposed 1 1 r V ↔ Real.Eqv (Real.mul (V 0 0) (V 0 0)) r ∧ Real.Eqv (V 1 0) (Real.neg (V 0 0)) := by
  constructor
  · intro h
    exact ⟨Real.eqv_trans (chk [V 0 0] (v0*v0) (0+v0*v0) rfl) (h.1 0 (Nat.succ_pos 1)), two_are_negatives h 0 (Nat.succ_pos 0)⟩
  · intro ⟨a, b⟩
    have s0 : Real.Eqv (dot 1 (V 0) (V 0)) r := Real.eqv_trans (chk [V 0 0] (0+v0*v0) (v0*v0) rfl) a
    have s1 : Real.Eqv (dot 1 (V 1) (V 1)) r := Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.mul_congr b b)) (Real.eqv_trans (chk [V 0 0] (0+ -v0* -v0) (v0*v0) rfl) a)
    have c : Real.Eqv (dot 1 (V 0) (V 1)) (Real.neg r) := Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl _) b)) (Real.eqv_trans (chk [V 0 0] (0+ v0* -v0) (-(v0*v0)) rfl) (Real.neg_congr a))
    have g : ∀ {t}, Real.Eqv t (Real.neg r) → Real.Le (Real.mul (Real.natR 1) t) (Real.neg r) := fun h => Real.le_of_eqv (Real.eqv_trans (Real.mul_congr natR_one h) (Ring.CRing.one_mul Real.cring _))
    exact ⟨lt_two s0 s1, fun i j hi hj => lt_two (P := fun i => i ≠ j → Real.Le (Real.mul (Real.natR 1) (dot 1 (V i) (V j))) (Real.neg r))
      (lt_two (P := fun j => 0 ≠ j → Real.Le (Real.mul (Real.natR 1) (dot 1 (V 0) (V j))) (Real.neg r)) (fun n => (n rfl).elim) (fun _ => g c) j hj)
      (lt_two (P := fun j => 1 ≠ j → Real.Le (Real.mul (Real.natR 1) (dot 1 (V 1) (V j))) (Real.neg r)) (fun _ => g (Real.eqv_trans (dot_comm 1 _ _) c)) (fun n => (n rfl).elim) j hj) i hi⟩

/-- Four corners of space of any positive length, as opposed as they can be, are the tetrahedron, turned and scaled. -/
theorem AsOpposed.turned {r : Real} (pr : Real.Pos r) {v : Nat → Vec3} : AsOpposed 3 3 r (fun i => ofS (v i)) →
    ∃ f c, Vec3.IsRotation f ∧ Real.Eqv (Real.mul (Real.mul c c) three) r ∧ ((∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc i)))) ∨ ∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc (sw i))))) := by
  intro h
  have p3 : Real.Pos three := Real.pos_add (Real.pos_add Real.pos_one Real.pos_one) Real.pos_one
  obtain ⟨u, pu, hu⟩ := inv_pos pr
  let d := Real.sqrt (Real.mul u three)
  have dd : Real.Eqv (Real.mul d d) (Real.mul u three) := Real.sqrt_mul_self (Real.nonNeg_mul (Real.nonNeg_of_pos pu) (Real.nonNeg_of_pos p3))
  obtain ⟨t, ht⟩ : ∃ t, t = d := ⟨_, rfl⟩
  have dd : Real.Eqv (Real.mul t t) (Real.mul u three) := ht ▸ dd
  have d2 : Real.Eqv (Real.mul (Real.mul t t) r) three := Real.eqv_trans (Real.mul_congr dd (Real.eqv_refl _)) (Real.eqv_trans (chk [u, three, r] (v0*v1*v2) (v2*v0*v1) rfl)
    (Real.eqv_trans (Real.mul_congr hu (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _)))
  have nt : Real.Pos (Real.mul t t) := Real.pos_congr (Real.eqv_symm dd) (Real.pos_mul pu p3)
  obtain ⟨y, _, hy⟩ := inv_pos nt
  let c := Real.mul t y
  have tc1 : Real.Eqv (Real.mul c t) Real.one := Real.eqv_trans (chk [t, y] (v0*v1*v0) (v0*v0*v1) rfl) hy
  have dm : ∀ i j, Real.Eqv (Vec3.dot (Vec3.smul t (v i)) (Vec3.smul t (v j))) (Real.mul (Real.mul t t) (Vec3.dot (v i) (v j))) := fun i j =>
    chk [t, (v i).x, (v i).y, (v i).z, (v j).x, (v j).y, (v j).z] (v0*v1*(v0*Ring.v 4) + v0*v2*(v0*Ring.v 5) + v0*v3*(v0*Ring.v 6)) (v0*v0*(v1*Ring.v 4+v2*Ring.v 5+v3*Ring.v 6)) rfl
  have F : Four (fun i => Vec3.smul t (v i)) := (four_iff_asOpposed _).2 ⟨fun i hi => Real.eqv_trans (dot_ofS _ _) (Real.eqv_trans (dm i i)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.eqv_trans (Real.eqv_symm (dot_ofS _ _)) (h.1 i hi))) d2)), fun i j hi hj ne =>
      Real.le_congr' (Real.eqv_trans (chk [Real.mul t t, Real.natR 3, dot 3 (ofS (v i)) (ofS (v j))] (v0*(v1*v2)) (v1*(v0*v2)) rfl)
        (Real.mul_congr (Real.eqv_refl _) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (dot_ofS _ _)) (Real.eqv_trans (Real.eqv_symm (dm i j)) (Real.eqv_symm (dot_ofS _ _))))))
        (Real.eqv_trans (chk [Real.mul t t, r] (v0 * -v1) (-(v0*v1)) rfl) (Real.neg_congr d2)) (Real.mul_le_mul_of_nonNeg_left (h.2 i j hi hj ne) (Real.nonNeg_of_pos nt))⟩
  obtain ⟨f, hf, o⟩ := F.turned
  have back : ∀ {w z : Vec3}, Vec3.Eqv (Vec3.smul t w) z → Vec3.Eqv w (Vec3.smul c z) := fun {w z} e => by
    have k : ∀ {a b}, Real.Eqv (Real.mul t a) b → Real.Eqv a (Real.mul c b) := fun {a b} e => Real.eqv_trans (Real.eqv_symm (Ring.CRing.one_mul Real.cring a))
      (Real.eqv_trans (Real.mul_congr (Real.eqv_symm tc1) (Real.eqv_refl _)) (Real.eqv_trans (chk [c, t, a] (v0*v1*v2) (v0*(v1*v2)) rfl) (Real.mul_congr (Real.eqv_refl _) e)))
    exact ⟨k e.1, k e.2.1, k e.2.2⟩
  refine ⟨f, c, hf, ?_, o.elim (fun o => Or.inl fun i hi => back (o i hi)) (fun o => Or.inr fun i hi => back (o i hi))⟩
  exact Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm d2)) (Real.eqv_trans (chk [c, t, r] (v0*v0*(v1*v1*v2)) (v0*v1*(v0*v1)*v2) rfl)
    (Real.eqv_trans (Real.mul_congr (Real.mul_congr tc1 tc1) (Real.eqv_refl _)) (chk [r] (1*1*v0) v0 rfl)))

/-- **As opposed as they can be: exactly the tetrahedron, turned and scaled**, for four corners of space of any positive length. -/
theorem any_length {r : Real} (pr : Real.Pos r) (v : Nat → Vec3) : AsOpposed 3 3 r (fun i => ofS (v i)) ↔
    ∃ f c, Vec3.IsRotation f ∧ Real.Eqv (Real.mul (Real.mul c c) three) r ∧
      ((∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc i)))) ∨ ∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc (sw i))))) := by
  refine ⟨AsOpposed.turned pr, fun ⟨f, c, hf, hc, o⟩ => ?_⟩
  have dm : ∀ p q : Vec3, Real.Eqv (Vec3.dot (Vec3.smul c p) (Vec3.smul c q)) (Real.mul (Real.mul c c) (Vec3.dot p q)) := fun p q =>
    chk [c, p.x, p.y, p.z, q.x, q.y, q.z] (v0*v1*(v0*Ring.v 4) + v0*v2*(v0*Ring.v 5) + v0*v3*(v0*Ring.v 6)) (v0*v0*(v1*Ring.v 4+v2*Ring.v 5+v3*Ring.v 6)) rfl
  have go : ∀ σ : Nat → Nat, (∀ i, i < 4 → σ i < 4) → (∀ i, i < 4 → σ (σ i) = i) → (∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc (σ i))))) →
      AsOpposed 3 3 r (fun i => ofS (v i)) := fun σ hσ inv h => by
    have F : Four (fun i => f (tc (σ i))) := tc_four.rotate hf σ hσ inv fun _ _ => Vec3.eqv_refl _
    have d : ∀ i j, i < 4 → j < 4 → Real.Eqv (dot 3 (ofS (v i)) (ofS (v j))) (Real.mul (Real.mul c c) (Vec3.dot (f (tc (σ i))) (f (tc (σ j))))) := fun i j hi hj =>
      Real.eqv_trans (dot_ofS _ _) (Real.eqv_trans (Vec3.dot_congr (h i hi) (h j hj)) (dm _ _))
    refine ⟨fun i hi => Real.eqv_trans (d i i hi hi) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (F.self i hi)) hc), fun i j hi hj ne => Real.le_of_eqv ?_⟩
    exact Real.eqv_trans (Real.mul_congr natR_three (Real.eqv_trans (d i j hi hj) (Real.mul_congr (Real.eqv_refl _) (F.exact.2 i j hi hj ne))))
      (Real.eqv_trans (chk [Real.mul c c, three] (v1 * (v0 * -1)) (-(v0 * v1)) rfl) (Real.neg_congr hc))
  exact o.elim (go (fun i => i) (fun _ h => h) (fun _ _ => rfl)) (go sw sw_lt sw_sw)

/-! ## Which order, and the corners as a set -/

/-- The triple product of the first three corners: it tells the two orders apart. -/
def tri (v : Nat → Vec3) : Real := Vec3.dot (Vec3.cross (v 0) (v 1)) (v 2)

/-- `4`. -/
def four : Real := Real.add (Real.add Real.one Real.one) (Real.add Real.one Real.one)

theorem tri_turn {f : Vec3 → Vec3} {σ : Nat → Nat} {v : Nat → Vec3} (hf : Vec3.IsRotation f) (h : ∀ i, i < 4 → Vec3.Eqv (v i) (f (tc (σ i)))) :
    Real.Eqv (tri v) (tri (fun i => tc (σ i))) :=
  Real.eqv_trans (Vec3.dot_congr (Vec3.cross_congr (h 0 (Nat.succ_pos 3)) (h 1 (Nat.succ_lt_succ (Nat.succ_pos 2)))) (h 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))))
    (Real.eqv_trans (Vec3.dot_congr (hf.cross _ _) (Vec3.eqv_refl _)) (hf.dot _ _))

theorem tri_tc : Real.Eqv (tri tc) four :=
  chk [] ((1 * -1 + -(1 * -1)) * -1 + (1*1 + -(1 * -1))*1 + (1 * -1 + -(1*1)) * -1) (1+1+(1+1)) rfl

theorem tri_sw : Real.Eqv (tri fun i => tc (sw i)) (Real.neg four) :=
  chk [] ((1 * -1 + -(1 * -1)) * -1 + (1*1 + -(1 * -1)) * -1 + (1 * -1 + -(1*1)) * 1) (-(1+1+(1+1))) rfl

theorem four_pos : Real.Pos four := Real.pos_add (Real.pos_add Real.pos_one Real.pos_one) (Real.pos_add Real.pos_one Real.pos_one)

/-- **The two orders exclude each other.** -/
theorem exclusive {v : Nat → Vec3} {f g : Vec3 → Vec3} (hf : Vec3.IsRotation f) (hg : Vec3.IsRotation g) (a : ∀ i, i < 4 → Vec3.Eqv (v i) (f (tc i)))
    (b : ∀ i, i < 4 → Vec3.Eqv (v i) (g (tc (sw i)))) : False := by
  have x := Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (tri_turn (σ := fun i => i) hf a) tri_tc)) (Real.eqv_trans (tri_turn hg b) tri_sw)
  exact not_pos_of_le (Real.le_of_eqv (Real.eqv_trans (Real.add_congr x (Real.eqv_refl _)) (chk [four] (-v0 + v0) 0 rfl))) (Real.pos_add four_pos four_pos)

/-- **As a set**: the four corners are the images of the tetrahedron's vertices (60, 68) under one rotation. -/
theorem set_form {v : Nat → Vec3} (H : Four v) : ∃ f, Vec3.IsRotation f ∧ ∀ x, (∃ i, i < 4 ∧ Vec3.Eqv x (v i)) ↔ ∃ u, Hurwitz.IsVertex u ∧ Vec3.Eqv x (f u) := by
  obtain ⟨f, hf, o⟩ := H.turned
  refine ⟨f, hf, fun x => ?_⟩
  have go : ∀ σ : Nat → Nat, (∀ i, i < 4 → σ i < 4) → (∀ i, i < 4 → σ (σ i) = i) → (∀ i, i < 4 → Vec3.Eqv (v i) (f (tc (σ i)))) →
    ((∃ i, i < 4 ∧ Vec3.Eqv x (v i)) ↔ ∃ u, Hurwitz.IsVertex u ∧ Vec3.Eqv x (f u)) := fun σ hσ inv h =>
    ⟨fun ⟨i, hi, e⟩ => ⟨_, (tc_vertex _).2 ⟨_, hσ i hi, Vec3.eqv_refl _⟩, Vec3.eqv_trans e (h i hi)⟩, fun ⟨u, hu, e⟩ => by
      obtain ⟨i, hi, eu⟩ := (tc_vertex _).1 hu
      have a := h (σ i) (hσ i hi)
      rw [inv i hi] at a
      exact ⟨σ i, hσ i hi, Vec3.eqv_trans e (Vec3.eqv_trans (hf.congr eu) (Vec3.eqv_symm a))⟩⟩
  exact o.elim (go (fun i => i) (fun _ h => h) (fun _ _ => rfl)) (go sw sw_lt sw_sw)

theorem ne_pm : ¬ Real.Eqv (Real.neg four) four := fun e => not_pos_of_le (Real.le_of_eqv (Real.eqv_trans (Real.add_congr (Real.eqv_symm e) (Real.eqv_refl _)) (chk [four] (-v0 + v0) 0 rfl))) (Real.pos_add four_pos four_pos)

theorem nble {a b : Nat} (h : Nat.ble a b = false) : ¬ a ≤ b := fun hle => Bool.noConfusion (h.symm.trans (Nat.ble_eq_true_of_le hle))

/-- **Which of the two orders holds is decided**, by computing the triple product. -/
def which {v : Nat → Vec3} (H : Four v) : Decidable (∃ f, Vec3.IsRotation f ∧ ∀ i, i < 4 → Vec3.Eqv (v i) (f (tc i))) :=
  have T : Real.Eqv (tri v) four ∨ Real.Eqv (tri v) (Real.neg four) := by
    obtain ⟨f, hf, o⟩ := H.turned
    exact o.imp (fun o => Real.eqv_trans (tri_turn (σ := fun i => i) hf o) tri_tc) (fun o => Real.eqv_trans (tri_turn hf o) tri_sw)
  match SFrac.decLe (Real.one.seq 3) (SFrac.add ((tri v).seq 3) (SFrac.add (SFrac.dyadic 3) (SFrac.dyadic 3))) with
  | isTrue h => isTrue (by
      have g : Real.Lt (Real.neg Real.one) (tri v) := Real.pos_sub_of_gap (n := 3) (fun h' => by
        -- 1 ≤ t + 1/4 and t ≤ -1 + 1/4
        have q := SFrac.le_trans h (SFrac.add_le_add_right _ h')
        revert q
        exact nble (rfl : Nat.ble _ _ = false))
      have t := T.resolve_right fun e => not_pos_of_le (Real.le_of_eqv (Real.eqv_refl Real.zero)) (Real.pos_of_pos_of_le (Real.pos_add g (Real.pos_add (Real.pos_add Real.pos_one Real.pos_one) Real.pos_one))
        (Real.le_of_eqv (Real.eqv_trans (Real.add_congr (Real.add_congr e (Real.eqv_refl _)) (Real.eqv_refl _)) (chk [] (-(1+1+(1+1)) + -(-1) + (1+1+1)) 0 rfl))))
      obtain ⟨f, hf, o⟩ := H.turned
      exact o.elim (fun o => ⟨f, hf, o⟩) fun o => (ne_pm (Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (tri_turn hf o) tri_sw)) t)).elim)
  | isFalse h => isFalse (fun ⟨f, hf, o⟩ => by
      have g : Real.Lt (tri v) Real.one := Real.pos_sub_of_gap (n := 3) h
      have t := Real.eqv_trans (tri_turn (σ := fun i => i) hf o) tri_tc
      exact not_pos_of_le (Real.le_of_eqv (Real.eqv_refl Real.zero)) (Real.pos_of_pos_of_le (Real.pos_add g (Real.pos_add (Real.pos_add Real.pos_one Real.pos_one) Real.pos_one))
        (Real.le_of_eqv (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.eqv_refl _) (Real.neg_congr t)) (Real.eqv_refl _)) (chk [] (1 + -(1+1+(1+1)) + (1+1+1)) 0 rfl)))))

/-! ## Positive scales -/

/-- the half-turn (x,y,z) ↦ (-x,-z,-y) -/
def flipT : Vec3 → Vec3 := frame ⟨Real.neg Real.one, Real.zero, Real.zero⟩ ⟨Real.zero, Real.zero, Real.neg Real.one⟩ ⟨Real.zero, Real.neg Real.one, Real.zero⟩
theorem flipT_rot : Vec3.IsRotation flipT := frame_isRotation {
  uu := chk [] (-1*-1+0*0+0*0) 1 rfl
  vv := chk [] (0*0+0*0+ -1*-1) 1 rfl
  ww := chk [] (0*0+ -1*-1+0*0) 1 rfl
  uv := chk [] (-1*0+0*0+0*-1) 0 rfl
  uw := chk [] (-1*0+0*-1+0*0) 0 rfl
  vw := chk [] (0*0+0*-1+ -1*0) 0 rfl
  cw := ⟨chk [] (0*-1+ -(0*0)) 0 rfl, chk [] (0*0+ -(-1*-1)) (-1) rfl, chk [] (-1*0+ -(0*0)) 0 rfl⟩
  cu := ⟨chk [] (0*0+ -(-1*-1)) (-1) rfl, chk [] (-1*0+ -(0*0)) 0 rfl, chk [] (0*-1+ -(0*0)) 0 rfl⟩
  cv := ⟨chk [] (-1*0+ -(0*0)) 0 rfl, chk [] (0*-1+ -(0*0)) 0 rfl, chk [] (0*0+ -(-1*-1)) (-1) rfl⟩ }
theorem flipT_eq (v : Vec3) : Vec3.Eqv (flipT v) ⟨Real.neg v.x, Real.neg v.z, Real.neg v.y⟩ :=
  ⟨chk [v.x,v.y,v.z] (v0*-1+v1*0+v2*0) (-v0) rfl, chk [v.x,v.y,v.z] (v0*0+v1*0+v2*-1) (-v2) rfl, chk [v.x,v.y,v.z] (v0*0+v1*-1+v2*0) (-v1) rfl⟩
/-- The half turn of a corner is the negative of the exchanged one -/
theorem flipT_tc : ∀ i, i < 4 → Vec3.Eqv (flipT (tc i)) (Vec3.neg (tc (sw i))) :=
  lt_four (Vec3.eqv_trans (flipT_eq _) (Vec3.eqv_refl _)) (Vec3.eqv_trans (flipT_eq _) (Vec3.eqv_refl _))
   (Vec3.eqv_trans (flipT_eq _) (Vec3.eqv_refl _)) (Vec3.eqv_trans (flipT_eq _) (Vec3.eqv_refl _))
theorem neg_smul (c : Real) (v : Vec3) : Vec3.Eqv (Vec3.smul (Real.neg c) (Vec3.neg v)) (Vec3.smul c v) :=
  ⟨chk [c,v.x] (-v0*-v1) (v0*v1) rfl, chk [c,v.y] (-v0*-v1) (v0*v1) rfl, chk [c,v.z] (-v0*-v1) (v0*v1) rfl⟩

/-- **Why the scale must be positive**: with `c` of either sign, both orders hold for the tetrahedron itself. -/
theorem both_orders :
  (∃ f c, Vec3.IsRotation f ∧ Real.Eqv (Real.mul (Real.mul c c) three) three ∧ ∀ i, i < 4 → Vec3.Eqv (tc i) (Vec3.smul c (f (tc i)))) ∧
  (∃ f c, Vec3.IsRotation f ∧ Real.Eqv (Real.mul (Real.mul c c) three) three ∧ ∀ i, i < 4 → Vec3.Eqv (tc i) (Vec3.smul c (f (tc (sw i))))) := by
  have idr : Vec3.IsRotation (fun v => v) := ⟨fun h => h, fun _ _ => Vec3.eqv_refl _, fun _ _ => Vec3.eqv_refl _, fun _ _ => Real.eqv_refl _, fun _ _ => Vec3.eqv_refl _⟩
  refine ⟨⟨fun v => v, Real.one, idr, chk [] (1*1*(1+1+1)) (1+1+1) rfl, fun i _ => Vec3.eqv_symm (smul_eq_one (Real.eqv_refl _) _)⟩,
    ⟨flipT, Real.neg Real.one, flipT_rot, chk [] (-1*-1*(1+1+1)) (1+1+1) rfl, fun i hi => ?_⟩⟩
  have h := flipT_tc (sw i) (sw_lt i hi)
  rw [sw_sw i hi] at h
  exact Vec3.eqv_symm (Vec3.eqv_trans (Vec3.smul_congr _ h) (Vec3.eqv_trans (neg_smul Real.one _) (smul_eq_one (Real.eqv_refl _) _)))

/-- **As opposed as they can be: exactly the tetrahedron, turned and scaled by a positive real**, at any positive length. -/
theorem any_length_pos {r : Real} (pr : Real.Pos r) (v : Nat → Vec3) : AsOpposed 3 3 r (fun i => ofS (v i)) ↔
    ∃ f c, Vec3.IsRotation f ∧ Real.Pos c ∧ Real.Eqv (Real.mul (Real.mul c c) three) r ∧
      ((∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc i)))) ∨ ∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc (sw i))))) := by
  refine ⟨fun H => ?_, fun ⟨f,c,hf,_,hc,o⟩ => (any_length pr v).2 ⟨f,c,hf,hc,o⟩⟩
  obtain ⟨f, c, hf, hc, o⟩ := (any_length pr v).1 H
  obtain ⟨y, _, hy⟩ := inv_pos pr
  have ap : Real.Apart c Real.zero := Real.apart_zero_of_mul_eqv_one (y := Real.mul (Real.mul c three) y)
    (Real.eqv_trans (chk [c, three, y] (v0*(v0*v1*v2)) (v0*v0*v1*v2) rfl) (Real.eqv_trans (Real.mul_congr hc (Real.eqv_refl _)) hy))
  cases ap with
  | inr p => exact ⟨f, c, hf, (Real.pos_iff_lt c).2 p, hc, o⟩
  | inl n =>
    have flip : ∀ i j, i < 4 → sw j = i → j < 4 → Vec3.Eqv (Vec3.smul c (f (tc i))) (Vec3.smul (Real.neg c) (f (flipT (tc j)))) := fun i j hi e hj => by
      have h := hf.congr (flipT_tc j hj)
      rw [e] at h
      have m : Vec3.Eqv (f (Vec3.neg (tc i))) (Vec3.neg (f (tc i))) := by
        have k : ∀ w : Vec3, Vec3.Eqv (Vec3.neg w) (Vec3.smul (Real.neg Real.one) w) := fun w => Vec3.eqv_symm (smul_eq_neg (Real.eqv_refl _) w)
        exact Vec3.eqv_trans (hf.congr (k _)) (Vec3.eqv_trans (hf.smul _ _) (Vec3.eqv_symm (k _)))
      exact Vec3.eqv_symm (Vec3.eqv_trans (Vec3.smul_congr _ (Vec3.eqv_trans h m)) (neg_smul c _))
    refine ⟨fun v => f (flipT v), Real.neg c, Vec3.comp_isRotation hf flipT_rot, pos_neg_of_lt n, Real.eqv_trans (chk [c, three] (-v0*-v0*v1) (v0*v0*v1) rfl) hc, ?_⟩
    exact o.elim (fun o => Or.inr fun i hi => Vec3.eqv_trans (o i hi) (flip i (sw i) hi (sw_sw i hi) (sw_lt i hi)))
      (fun o => Or.inl fun i hi => Vec3.eqv_trans (o i hi) (flip (sw i) i (sw_lt i hi) rfl hi))

theorem tri_scaled {f : Vec3 → Vec3} {c : Real} {σ : Nat → Nat} {v : Nat → Vec3} (hf : Vec3.IsRotation f)
    (h : ∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc (σ i))))) :
    Real.Eqv (tri v) (Real.mul (Real.mul (Real.mul c c) c) (tri (fun i => tc (σ i)))) := by
  have a := Vec3.dot_congr (Vec3.cross_congr (h 0 (lt_four (P:=fun _ => 0<4) (Nat.succ_pos 3) (Nat.succ_pos 3) (Nat.succ_pos 3) (Nat.succ_pos 3) 0 (Nat.succ_pos 3))) (h 1 (Nat.succ_lt_succ (Nat.succ_pos 2)))) (h 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1))))
  refine Real.eqv_trans a (Real.eqv_trans ?_ (Real.mul_congr (Real.eqv_refl _) (tri_turn (σ := σ) (v := fun i => f (tc (σ i))) hf fun _ _ => Vec3.eqv_refl _)))
  let p := f (tc (σ 0)); let q := f (tc (σ 1)); let s := f (tc (σ 2))
  exact chk [c, p.x, p.y, p.z, q.x, q.y, q.z, s.x, s.y, s.z]
    ((v0*v2*(v0*Ring.v 6) + -(v0*Ring.v 3*(v0*Ring.v 5)))*(v0*Ring.v 7) + (v0*Ring.v 3*(v0*Ring.v 4) + -(v0*v1*(v0*Ring.v 6)))*(v0*Ring.v 8) + (v0*v1*(v0*Ring.v 5) + -(v0*v2*(v0*Ring.v 4)))*(v0*Ring.v 9))
    (v0*v0*v0*((v2*Ring.v 6 + -(Ring.v 3*Ring.v 5))*Ring.v 7 + (Ring.v 3*Ring.v 4 + -(v1*Ring.v 6))*Ring.v 8 + (v1*Ring.v 5 + -(v2*Ring.v 4))*Ring.v 9)) rfl

/-- **The two orders exclude each other at every length**, for positive scales. -/
theorem exclusive_pos {v : Nat → Vec3} {f h : Vec3 → Vec3} {c c' : Real} (hf : Vec3.IsRotation f) (hh : Vec3.IsRotation h) (pc : Real.Pos c) (pc' : Real.Pos c')
    (a : ∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c (f (tc i)))) (b : ∀ i, i < 4 → Vec3.Eqv (v i) (Vec3.smul c' (h (tc (sw i))))) : False := by
  have x := Real.eqv_trans (tri_scaled (σ := fun i => i) hf a) (Real.mul_congr (Real.eqv_refl _) tri_tc)
  have y := Real.eqv_trans (tri_scaled hh b) (Real.mul_congr (Real.eqv_refl _) tri_sw)
  have p := Real.pos_congr (Real.eqv_symm x) (Real.pos_mul (Real.pos_mul (Real.pos_mul pc pc) pc) four_pos)
  have q := Real.pos_mul (Real.pos_mul (Real.pos_mul pc' pc') pc') four_pos
  exact not_pos_both p (Real.pos_congr (Real.eqv_trans (chk [Real.mul (Real.mul c' c') c', four] (v0*v1) (-(v0*-v1)) rfl) (Real.neg_congr (Real.eqv_symm y))) q)

/-- Three or more corners of positive length that are as opposed as they can be: none is the negative of another. -/
theorem none_opposite {d m : Nat} {r : Real} {V : Nat → Vec} (pr : Real.Pos r) (h : AsOpposed d (m + 2) r V) {i j : Nat} (hi : i < m+3) (hj : j < m+3) (ne : i ≠ j) :
    ¬ ∀ k, k < d → Real.Eqv (V j k) (Real.neg (V i k)) := fun e => by
  have a : Real.Eqv (dot d (V i) (V j)) (Real.neg r) := Real.eqv_trans (dot_congr d (fun _ _ => Real.eqv_refl _) (fun k hk => Real.eqv_trans (e k hk) (chk [V i k] (-v0) (-1*v0) rfl)))
    (Real.eqv_trans (dot_sm_right d (Real.neg Real.one) (V i) (V i)) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (h.1 i hi)) (chk [r] (-1*v0) (-v0) rfl)))
  have b := (cancel h).2 i j hi hj ne
  have c : Real.Eqv (Real.mul (Real.natR (m+1)) r) Real.zero := 
    Real.eqv_trans (chk [Real.natR (m+1), r] (v0*v1) (-((v0+1)*-v1) + -v1) rfl) (Real.eqv_trans (Real.add_congr (Real.neg_congr
      (Real.eqv_trans (Real.mul_congr (Real.eqv_symm (Real.natR_succ (m+1))) (Real.eqv_symm a)) b)) (Real.eqv_refl _)) (chk [r] (-(-v0)+ -v0) 0 rfl))
  exact not_pos_of_le (le_zero_of_eqv c) (Real.pos_mul (natR_pos m) pr)

end Opposed
end Geometry
