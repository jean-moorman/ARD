import NumberTheory.«33_TheLimitsOfTheHalvingTowerAreTheReals»

/-!
# 34 — The reals are distinguished by apartness

Equality of reals is not decidable, so distinctions between reals are witnessed, not decided.

* **Positivity** (Bishop): `x > 0` when some term exceeds its tolerance, `1/2ⁿ < xₙ` (`Real.Pos`);
  that is, `0` lies below `x` in its cut (`Real.pos_iff_below`). It respects equality
  (`Real.pos_congr`), is eventually bounded below by a dyadic (`Real.pos_eventually`,
  `Real.pos_of_eventually`), and is closed under sums and products (`Real.pos_add`,
  `Real.pos_mul`).
* **A single gap suffices.** If at some index `aₙ > bₙ + 2/2ⁿ`, then `a − b` is positive
  (`Real.pos_sub_of_gap`).
* **Order** `x < y` (`Real.Lt`): irreflexive, transitive, compatible with addition and equality.
* **Approximate splitting:** if `x < y`, then for every `z`, `x < z` or `z < y`
  (`Real.lt_or_lt_of_lt`). The case split is a comparison of rationals, which is decided.
* **Apartness** `x # y` (`Real.Apart`: `x < y` or `y < x`) is symmetric, irreflexive and
  cotransitive (`Real.apart_cotrans`), and **tight**: two reals are equal exactly when they are not
  apart (`Real.eqv_iff_not_apart`). The proof decides, at each index, whether the terms are within
  `2/2ⁿ`; no excluded middle is used.
* **Inverses.** A real is invertible exactly when it is apart from `0`
  (`Real.apart_zero_iff_invertible`). Given a dyadic bound away from `0` as data, the inverse is a
  computed real, `(1/x)ₖ = 1 / x_{(k+N)+2j}` (`Real.invOfBound`, `Real.mul_invOfBound`).
* **The converse comparison.** A cut whose locatedness comes as a decision, with a rational below
  and one above (`DecidedCut`), gives a real (`DecidedCut.toReal`): narrow the bracket by asking
  about the points a quarter in from each end, which shrinks it to `3/4`, and read the lower ends.
  The cut of that real is the original cut (`DecidedCut.toCut_toReal`).
* **Conversely, a real decides its cut.** The locatedness of the cut of a real is computed, as
  data (`Real.locate`), by one comparison of rationals; so every cut that agrees with the cut of
  a real is a decided cut (`DecidedCut.ofReal`, `DecidedCut.ofReal_toCut`), and every real gives
  one (`Real.toDecidedCut`). With `Real.toCut` (module 33): sequences give cuts freely, and a cut
  is the cut of a real exactly when its locatedness can be given as a decision, both directions
  as constructions.

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

namespace SFrac

local infix:50 " ≈q " => Eqv

theorem lt_of_add_lt_add_left {a b : SFrac} (c : SFrac) (h : lt (add c a) (add c b)) : lt a b :=
  lt_of_add_lt_add_right c (lt_congr (add_comm c a) (add_comm c b) h)

theorem le_add_of_le_sub {a b c : SFrac} (h : le c (add b (neg a))) : le (add a c) b :=
  le_congr (add_comm c a) (sub_add_cancel b a) (add_le_add_right a h)

theorem le_sub_of_add_le {a b c : SFrac} (h : le (add a c) b) : le c (add b (neg a)) :=
  le_congr (Ring.eqv_of_check cring (Ring.env cring [a, c]) ((Ring.v 0 + Ring.v 1) - Ring.v 0)
    (Ring.v 1) rfl) (eqv_refl _) (add_le_add_right (neg a) h)

theorem dyadic_add_le_of_le {j m : Nat} (h : j + 1 ≤ m) :
    le (add (dyadic m) (dyadic m)) (dyadic j) :=
  le_congr (eqv_refl _) (dyadic_add_dyadic j) (add_le_add (dyadic_anti h) (dyadic_anti h))

theorem not_eqv_zero_of_le_abs {a : SFrac} {j : Nat} (h : le (dyadic j) (abs a)) :
    ¬ a ≈q zero := fun h0 =>
  dyadic_pos j (le_congr (eqv_refl _) (eqv_trans (abs_congr h0) abs_zero) h)

/-- A product of positive rationals is positive. -/
theorem mul_pos {p q : SFrac} (hp : lt zero p) (hq : lt zero q) : lt zero (mul p q) :=
  fun h => (mul_eqv_zero (le_antisymm h (mul_nonneg (le_of_lt hp) (le_of_lt hq)))).elim
    (fun h0 => hp (le_congr (eqv_symm h0) (eqv_refl _) (le_refl zero)))
    (fun h0 => hq (le_congr (eqv_symm h0) (eqv_refl _) (le_refl zero)))

theorem mul_lt_mul_of_pos_left {c a b : SFrac} (hc : lt zero c) (h : lt a b) :
    lt (mul c a) (mul c b) := fun h' =>
  mul_pos hc (sub_pos_of_lt h) (le_congr (eqv_symm (Ring.eqv_of_check cring
      (Ring.env cring [c, a, b]) (Ring.v 0 * (Ring.v 2 - Ring.v 1))
      (Ring.v 0 * Ring.v 2 - Ring.v 0 * Ring.v 1) rfl)) (eqv_refl _) (sub_nonpos_of_le h'))
where
  sub_nonpos_of_le {x y : SFrac} (h : le x y) : le (add x (neg y)) zero :=
    le_congr (eqv_refl _) (add_neg y) (add_le_add_right (neg y) h)

theorem dyadic_mul_two_pow (j : Nat) : mul (dyadic j) (ofNat (2 ^ j)) ≈q one := by
  show (1 * 2 ^ j + 0 * 0) * 1 + 0 * (2 ^ j * 1) = (1 * 0 + 0 * 2 ^ j) * 1 + 1 * (2 ^ j * 1)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add, Nat.one_mul]

/-- If `|a| ≥ 1/2ʲ`, then `|1/a| ≤ 2ʲ`. -/
theorem abs_inv_le {a : SFrac} {j : Nat} (h : le (dyadic j) (abs a)) :
    le (abs (inv a)) (ofNat (2 ^ j)) :=
  match lt_or_le (ofNat (2 ^ j)) (abs (inv a)) with
  | Or.inr h' => h'
  | Or.inl h' => absurd (le_refl one) (by
      -- 1 = dⱼ · 2ʲ < dⱼ · |1/a| ≤ |a| · |1/a| = |a · 1/a| = 1
      have h1 := mul_lt_mul_of_pos_left (dyadic_pos j) h'
      have h2 : le (mul (dyadic j) (abs (inv a))) (mul (abs a) (abs (inv a))) :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
      have h3 : mul (abs a) (abs (inv a)) ≈q one :=
        eqv_trans (eqv_symm (abs_mul _ _)) (eqv_trans (abs_congr (mul_inv
          (not_eqv_zero_of_le_abs h))) (abs_unique zero_le_one (Or.inl (eqv_refl _))))
      exact lt_congr (dyadic_mul_two_pow j) h3 (lt_of_lt_of_le h1 h2))

/-- `1/a − 1/b = (1/a)(1/b)(b − a)` for nonzero `a`, `b`. -/
theorem inv_sub_inv {a b : SFrac} (ha : ¬ a ≈q zero) (hb : ¬ b ≈q zero) :
    add (inv a) (neg (inv b)) ≈q mul (mul (inv a) (inv b)) (add b (neg a)) :=
  eqv_symm (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [inv a, inv b, a, b])
      ((Ring.v 0 * Ring.v 1) * (Ring.v 3 - Ring.v 2))
      (Ring.v 0 * (Ring.v 3 * Ring.v 1) - Ring.v 1 * (Ring.v 2 * Ring.v 0)) rfl)
    (eqv_trans (add_congr (mul_congr (eqv_refl _) (mul_inv hb))
        (neg_congr (mul_congr (eqv_refl _) (mul_inv ha))))
      (add_congr (mul_one _) (neg_congr (mul_one _)))))

/-- If `|a|, |b| ≥ 1/2ʲ`, then `|1/a − 1/b| ≤ 2ʲ · 2ʲ · |a − b|`. -/
theorem dist_inv_le {a b : SFrac} {j : Nat} (ha : le (dyadic j) (abs a))
    (hb : le (dyadic j) (abs b)) :
    le (dist (inv a) (inv b)) (mul (ofNat (2 ^ j * 2 ^ j)) (dist a b)) :=
  le_congr (eqv_symm (abs_congr (inv_sub_inv (not_eqv_zero_of_le_abs ha)
      (not_eqv_zero_of_le_abs hb))))
    (mul_congr (eqv_symm (ofNat_mul _ _)) (eqv_refl _))
    (le_congr (eqv_symm (eqv_trans (abs_mul _ _) (mul_congr (abs_mul _ _) (eqv_refl _))))
      (eqv_refl _)
      (mul_le_mul_nonneg (mul_le_mul_nonneg (abs_inv_le ha) (abs_inv_le hb) (abs_nonneg _)
          (ofNat_nonneg _))
        (le_congr (dist_comm _ _) (eqv_refl _) (le_refl _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (dist_nonneg _ _)))

end SFrac

namespace Real

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

/-! ## Positivity -/

/-- `x` is positive: some term exceeds its tolerance, `1/2ⁿ < xₙ`. -/
def Pos (x : Real) : Prop := ∃ n, lt (dyadic n) (x.seq n)

theorem pos_def (x : Real) : Pos x = ∃ n, lt (dyadic n) (x.seq n) := rfl

/-- Positivity is `0` lying below `x` in its cut. -/
theorem pos_iff_below (x : Real) : Pos x ↔ Below x SFrac.zero :=
  ⟨fun ⟨n, h⟩ => ⟨n, lt_congr (SFrac.eqv_symm (zero_add _)) (SFrac.eqv_refl _) h⟩,
   fun ⟨n, h⟩ => ⟨n, lt_congr (zero_add _) (SFrac.eqv_refl _) h⟩⟩

theorem pos_congr {x y : Real} (hxy : Eqv x y) (h : Pos x) : Pos y :=
  (pos_iff_below y).2 (below_of_eqv hxy ((pos_iff_below x).1 h))

/-- A positive real is eventually bounded below by a dyadic. -/
theorem pos_eventually {x : Real} (h : Pos x) :
    ∃ j N, ∀ m, N ≤ m → le (dyadic j) (x.seq m) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, hj⟩ := exists_room hn
  refine ⟨j + 1, n + j + 1, fun m hm => le_of_lt ?_⟩
  have hjm : j + 1 ≤ m := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left j n)) hm
  -- (dₙ + dₘ) + d_{j+1} ≤ dₙ + dⱼ < xₙ ≤ (dₙ + dₘ) + xₘ
  have hroom : le (SFrac.add (SFrac.add (dyadic n) (dyadic m)) (dyadic (j + 1)))
      (SFrac.add (dyadic n) (dyadic j)) :=
    le_congr (SFrac.eqv_symm (SFrac.add_assoc _ _ _)) (SFrac.eqv_refl _)
      (add_le_add_left _ (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j)
        (add_le_add (dyadic_anti hjm) (le_refl _))))
  exact lt_of_add_lt_add_left (SFrac.add (dyadic n) (dyadic m))
    (lt_of_le_of_lt hroom (lt_of_lt_of_le hj (seq_le_add x n m)))

/-- A real eventually bounded below by a dyadic is positive. -/
theorem pos_of_eventually {x : Real} {j N : Nat} (h : ∀ m, N ≤ m → le (dyadic j) (x.seq m)) :
    Pos x :=
  ⟨N + (j + 1), lt_of_lt_of_le (lt_of_le_of_lt (dyadic_anti (Nat.le_add_left _ _))
    (dyadic_succ_lt j)) (h _ (Nat.le_add_right _ _))⟩

theorem pos_add {a b : Real} (ha : Pos a) (hb : Pos b) : Pos (add a b) :=
  let ⟨j₁, N₁, h₁⟩ := pos_eventually ha
  let ⟨j₂, N₂, h₂⟩ := pos_eventually hb
  pos_of_eventually (j := j₁) (N := N₁ + N₂) fun m hm =>
    le_congr (SFrac.add_zero _) (SFrac.eqv_refl _)
      (add_le_add (h₁ (m + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hm)))
        (le_trans (dyadic_nonneg j₂)
          (h₂ (m + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hm)))))

theorem dyadic_mul_dyadic (a b : Nat) :
    SFrac.mul (dyadic a) (dyadic b) ≈q dyadic (a + b) :=
  SFrac.eqv_trans (dyad_mul (zofNat 1) (zofNat 1) a b) (dyad_congr (zofNat_mul 1 1) _)

theorem pos_mul {a b : Real} (ha : Pos a) (hb : Pos b) : Pos (mul a b) :=
  let ⟨j₁, N₁, h₁⟩ := pos_eventually ha
  let ⟨j₂, N₂, h₂⟩ := pos_eventually hb
  pos_of_eventually (j := j₁ + j₂) (N := N₁ + N₂) fun _ hm =>
    le_congr (dyadic_mul_dyadic j₁ j₂) (SFrac.eqv_refl _)
      (mul_le_mul_nonneg
        (h₁ _ (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hm) (Nat.le_add_right _ _)))
        (h₂ _ (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hm) (Nat.le_add_right _ _)))
        (dyadic_nonneg _) (le_trans (dyadic_nonneg j₂)
          (h₂ _ (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hm) (Nat.le_add_right _ _)))))

/-! ## A single gap suffices -/

/-- If at some index `aₙ > bₙ + 2/2ⁿ`, then `a − b` is positive. -/
theorem pos_sub_of_gap {a b : Real} {n : Nat}
    (h : lt (SFrac.add (b.seq n) (SFrac.add (dyadic n) (dyadic n))) (a.seq n)) :
    Pos (add a (neg b)) := by
  obtain ⟨j, hj⟩ := exists_room h
  refine pos_of_eventually (j := j + 1) (N := n + j + 1) fun m hm => ?_
  let A := a.seq (m + 1)
  let B := b.seq (m + 1)
  let e := dyadic (m + 1)
  let D := dyadic n
  have hjm : j + 2 ≤ m + 1 :=
    Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left j n)) hm)
  have h1 : le (a.seq n) (SFrac.add (SFrac.add D e) A) := seq_le_add a n (m + 1)
  have h2 : le B (SFrac.add (SFrac.add e D) (b.seq n)) := seq_le_add b (m + 1) n
  have ee : le (SFrac.add e e) (dyadic (j + 1)) := dyadic_add_le_of_le hjm
  -- (B + dⱼ) + (D + e) < (e + e) + A + (D + e)
  have chain : lt (SFrac.add (SFrac.add B (dyadic j)) (SFrac.add D e))
      (SFrac.add (SFrac.add (SFrac.add e e) A) (SFrac.add D e)) :=
    lt_of_le_of_lt (add_le_add_right _ (add_le_add_right (dyadic j) h2))
      (lt_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [e, D, b.seq n, dyadic j])
          (((((Ring.v 0 + Ring.v 1) + Ring.v 2) + Ring.v 3) + (Ring.v 1 + Ring.v 0)))
          ((Ring.v 0 + Ring.v 0) + ((Ring.v 2 + (Ring.v 1 + Ring.v 1)) + Ring.v 3)) rfl))
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [e, D, A])
          ((Ring.v 0 + Ring.v 0) + ((Ring.v 1 + Ring.v 0) + Ring.v 2))
          (((Ring.v 0 + Ring.v 0) + Ring.v 2) + (Ring.v 1 + Ring.v 0)) rfl)
        (lt_of_lt_of_le (add_lt_add_left _ hj) (add_le_add_left _ h1)))
  have c2 : lt (SFrac.add B (dyadic j)) (SFrac.add (dyadic (j + 1)) A) :=
    lt_of_lt_of_le (lt_of_add_lt_add_right _ chain) (add_le_add_right A ee)
  -- B + d_{j+1} + d_{j+1} < d_{j+1} + A, so d_{j+1} < A − B
  have c3 : lt (SFrac.add (SFrac.add B (dyadic (j + 1))) (dyadic (j + 1)))
      (SFrac.add A (dyadic (j + 1))) :=
    lt_congr (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _)
        (SFrac.eqv_symm (dyadic_add_dyadic j))) (SFrac.eqv_symm (SFrac.add_assoc _ _ _)))
      (SFrac.add_comm _ _) c2
  exact le_sub_of_add_le (le_of_lt (lt_of_add_lt_add_right _ c3))

/-! ## Order -/

/-- `x < y`: `y − x` is positive. -/
def Lt (x y : Real) : Prop := Pos (add y (neg x))

theorem lt_def (x y : Real) : Lt x y = Pos (add y (neg x)) := rfl

theorem lt_congr' {x x' y y' : Real} (hx : Eqv x x') (hy : Eqv y y') (h : Lt x y) : Lt x' y' :=
  pos_congr (add_congr hy (neg_congr hx)) h

theorem lt_irrefl' (x : Real) : ¬ Lt x x := fun ⟨n, h⟩ =>
  lt_congr (SFrac.eqv_refl _) (SFrac.add_neg _) h (dyadic_nonneg n)

theorem lt_trans' {x y z : Real} (h₁ : Lt x y) (h₂ : Lt y z) : Lt x z :=
  pos_congr (Ring.eqv_of_check cring (Ring.env cring [x, y, z])
    ((Ring.v 2 - Ring.v 1) + (Ring.v 1 - Ring.v 0)) (Ring.v 2 - Ring.v 0) rfl) (pos_add h₂ h₁)

theorem lt_add_right' {x y : Real} (z : Real) (h : Lt x y) : Lt (add x z) (add y z) :=
  pos_congr (Ring.eqv_of_check cring (Ring.env cring [x, y, z])
    (Ring.v 1 - Ring.v 0) ((Ring.v 1 + Ring.v 2) - (Ring.v 0 + Ring.v 2)) rfl) h

theorem pos_iff_lt (x : Real) : Pos x ↔ Lt zero x :=
  have e : Eqv x (add x (neg zero)) :=
    Ring.eqv_of_check cring (Ring.env cring [x]) (Ring.v 0) (Ring.v 0 - 0) rfl
  ⟨pos_congr e, pos_congr (eqv_symm e)⟩

/-- Approximate splitting: if `x < y`, then every `z` lies above `x` or below `y`. -/
theorem lt_or_lt_of_lt {x y : Real} (h : Lt x y) (z : Real) : Lt x z ∨ Lt z y := by
  obtain ⟨j, N, hN⟩ := pos_eventually h
  let k := N + j + 5
  have hk : le (dyadic j) (SFrac.add (y.seq k) (SFrac.neg (x.seq k))) :=
    hN (N + j + 4) (Nat.le_trans (Nat.le_add_right N j) (Nat.le_add_right _ _))
  have hxy : le (SFrac.add (x.seq k) (dyadic j)) (y.seq k) := le_add_of_le_sub hk
  have small : lt (SFrac.add (dyadic k) (dyadic k)) (dyadic (j + 1)) :=
    lt_of_le_of_lt (dyadic_add_le_of_le (j := j + 2)
      (Nat.le_trans (Nat.le_add_left (j + 3) N) (by
        rw [← Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_add_right 3 2) (N + j))))
      (dyadic_succ_lt (j + 1))
  match lt_or_le (SFrac.add (x.seq k) (dyadic (j + 1))) (z.seq k) with
  | Or.inl hz =>
    exact Or.inl (pos_sub_of_gap (n := k)
      (lt_of_lt_of_le (add_lt_add_left _ small) (le_of_lt hz)))
  | Or.inr hz =>
    refine Or.inr (pos_sub_of_gap (n := k) ?_)
    -- z_k + 2d_k < z_k + d_{j+1} ≤ x_k + d_{j+1} + d_{j+1} = x_k + d_j ≤ y_k
    have e1 : SFrac.add (SFrac.add (x.seq k) (dyadic (j + 1))) (dyadic (j + 1)) ≈q
        SFrac.add (x.seq k) (dyadic j) :=
      SFrac.eqv_trans (SFrac.add_assoc _ _ _)
        (SFrac.add_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j))
    have h2 : le (SFrac.add (z.seq k) (dyadic (j + 1))) (y.seq k) :=
      le_trans (add_le_add_right (dyadic (j + 1)) hz)
        (le_congr (SFrac.eqv_symm e1) (SFrac.eqv_refl _) hxy)
    have h3 : lt (SFrac.add (z.seq k) (SFrac.add (dyadic k) (dyadic k)))
        (SFrac.add (z.seq k) (dyadic (j + 1))) := add_lt_add_left (z.seq k) small
    exact lt_of_lt_of_le h3 h2

/-! ## Apartness -/

/-- `x # y`: `x < y` or `y < x`. -/
def Apart (x y : Real) : Prop := Lt x y ∨ Lt y x

theorem apart_def (x y : Real) : Apart x y = (Lt x y ∨ Lt y x) := rfl

theorem apart_symm {x y : Real} (h : Apart x y) : Apart y x := h.symm

theorem apart_irrefl (x : Real) : ¬ Apart x x := fun h => h.elim (lt_irrefl' x) (lt_irrefl' x)

theorem apart_congr {x x' y y' : Real} (hx : Eqv x x') (hy : Eqv y y') (h : Apart x y) :
    Apart x' y' :=
  h.elim (fun h => Or.inl (lt_congr' hx hy h)) (fun h => Or.inr (lt_congr' hy hx h))

/-- Apartness is cotransitive: if `x # y`, every `z` is apart from `x` or from `y`. -/
theorem apart_cotrans {x y : Real} (h : Apart x y) (z : Real) : Apart x z ∨ Apart z y :=
  h.elim
    (fun h => (lt_or_lt_of_lt h z).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)))
    (fun h => (lt_or_lt_of_lt h z).elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inl (Or.inr h)))

theorem not_apart_of_eqv {x y : Real} (h : Eqv x y) : ¬ Apart x y := fun ha =>
  apart_irrefl y (apart_congr h (eqv_refl y) ha)

/-- Apartness is tight: reals that are not apart are equal. -/
theorem eqv_of_not_apart {x y : Real} (h : ¬ Apart x y) : Eqv x y :=
  eqv_of_close fun n =>
    match decLe (dist (x.seq n) (y.seq n)) (SFrac.add (dyadic n) (dyadic n)) with
    | isTrue h' => h'
    | isFalse h' => by
      exfalso
      apply h
      rcases abs_cases (SFrac.add (x.seq n) (SFrac.neg (y.seq n))) with ha | ha
      · -- 2dₙ < xₙ − yₙ, so y < x
        have hlt := lt_congr (SFrac.eqv_refl _) ha h'
        exact Or.inr (pos_sub_of_gap (n := n)
          (lt_congr (SFrac.add_comm _ _) (sub_add_cancel (x.seq n) (y.seq n))
            (add_lt_add_right (y.seq n) hlt)))
      · -- 2dₙ < yₙ − xₙ, so x < y
        have e : SFrac.neg (SFrac.add (x.seq n) (SFrac.neg (y.seq n))) ≈q
            SFrac.add (y.seq n) (SFrac.neg (x.seq n)) :=
          Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x.seq n, y.seq n])
            (-(Ring.v 0 - Ring.v 1)) (Ring.v 1 - Ring.v 0) rfl
        have hlt := lt_congr (SFrac.eqv_refl _) (SFrac.eqv_trans ha e) h'
        exact Or.inl (pos_sub_of_gap (n := n)
          (lt_congr (SFrac.add_comm _ _) (sub_add_cancel (y.seq n) (x.seq n))
            (add_lt_add_right (x.seq n) hlt)))

/-- Two reals are equal exactly when they are not apart. -/
theorem eqv_iff_not_apart (x y : Real) : Eqv x y ↔ ¬ Apart x y :=
  ⟨not_apart_of_eqv, eqv_of_not_apart⟩

/-! ## Inverses -/

/-- A real apart from `0` is eventually bounded away from `0` by a dyadic. -/
theorem abs_eventually_of_apart_zero {x : Real} (h : Apart x zero) :
    ∃ j N, ∀ m, N ≤ m → le (dyadic j) (abs (x.seq m)) :=
  h.elim
    (fun hlt =>
      have e : Eqv (add zero (neg x)) (neg x) :=
        Ring.eqv_of_check cring (Ring.env cring [x]) (0 - Ring.v 0) (-Ring.v 0) rfl
      let ⟨j, N, hN⟩ := pos_eventually (pos_congr e hlt)
      ⟨j, N, fun m hm => le_trans (hN m hm) (neg_le_abs _)⟩)
    (fun hlt =>
      let ⟨j, N, hN⟩ := pos_eventually ((pos_iff_lt x).2 hlt)
      ⟨j, N, fun m hm => le_trans (hN m hm) (le_abs _)⟩)

/-- The inverse of a real bounded away from `0` from index `N` on by `1/2ʲ`:
`(1/x)ₖ = 1 / x_{(k+N)+2j}`. -/
def invOfBound (x : Real) (j N : Nat) (h : ∀ m, N ≤ m → le (dyadic j) (abs (x.seq m))) : Real :=
  ⟨fun k => inv (x.seq ((k + N) + (j + j))), fun m n =>
    have hm : N ≤ (m + N) + (j + j) := Nat.le_trans (Nat.le_add_left N m) (Nat.le_add_right _ _)
    have hn : N ≤ (n + N) + (j + j) := Nat.le_trans (Nat.le_add_left N n) (Nat.le_add_right _ _)
    have hc : 2 ^ j * 2 ^ j ≤ 2 ^ (j + j) := Nat.le_of_eq (two_pow_add j j)
    le_trans (dist_inv_le (h _ hm) (h _ hn))
      (le_trans (mul_le_mul_nonneg (le_refl _) (x.reg _ _) (ofNat_nonneg _)
          (dyadic_add_nonneg _ _))
        (le_congr (SFrac.eqv_symm (SFrac.mul_add _ _ _)) (SFrac.eqv_refl _)
          (add_le_add
            (le_trans (mul_dyadic_le hc (m + N)) (dyadic_anti (Nat.le_add_right m N)))
            (le_trans (mul_dyadic_le hc (n + N)) (dyadic_anti (Nat.le_add_right n N))))))⟩

theorem mul_invOfBound (x : Real) (j N : Nat)
    (h : ∀ m, N ≤ m → le (dyadic j) (abs (x.seq m))) : Eqv (mul x (invOfBound x j N h)) one :=
  eqv_of_const_four (2 ^ j) fun k =>
    let s := mulShift x (invOfBound x j N h)
    let a := x.seq (k + s)
    let i := ((k + s) + N) + (j + j)
    let b := x.seq i
    have hb : le (dyadic j) (abs b) :=
      h i (Nat.le_trans (Nat.le_add_left N (k + s)) (Nat.le_add_right _ _))
    have e : SFrac.add (SFrac.mul a (inv b)) (SFrac.neg SFrac.one) ≈q
        SFrac.mul (SFrac.add a (SFrac.neg b)) (inv b) :=
      SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _)
          (SFrac.neg_congr (SFrac.eqv_symm (mul_inv (not_eqv_zero_of_le_abs hb)))))
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [a, b, inv b])
          (Ring.v 0 * Ring.v 2 - Ring.v 1 * Ring.v 2) ((Ring.v 0 - Ring.v 1) * Ring.v 2) rfl)
    have hd : le (dist a b) (four k) :=
      dist_le_four (eqv_refl x) (Nat.le_add_right k s)
        (Nat.le_trans (Nat.le_add_right k s) (Nat.le_trans (Nat.le_add_right _ N)
          (Nat.le_add_right _ _)))
    le_congr (abs_congr (SFrac.eqv_symm e)) (SFrac.mul_comm _ _)
      (le_congr (SFrac.eqv_symm (abs_mul _ _)) (SFrac.eqv_refl _)
        (mul_le_mul_nonneg hd (abs_inv_le hb) (dist_nonneg _ _) (ofNat_nonneg _)))

/-- A real apart from `0` is invertible. -/
theorem exists_inv_of_apart_zero {x : Real} (h : Apart x zero) : ∃ y, Eqv (mul x y) one :=
  let ⟨j, N, hN⟩ := abs_eventually_of_apart_zero h
  ⟨invOfBound x j N hN, mul_invOfBound x j N hN⟩

theorem pos_one : Pos one := ⟨1, fun h => Nat.not_succ_le_self 1 h⟩

theorem ofNat_succ_pos (n : Nat) : lt SFrac.zero (ofNat (n + 1)) := fun h => by
  have h' : (n + 1) * 1 + 0 * 1 ≤ 0 * 1 + 0 * 1 := h
  rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero] at h'
  exact Nat.not_succ_le_zero n h'

/-- An invertible real is apart from `0`. -/
theorem apart_zero_of_mul_eqv_one {x y : Real} (h : Eqv (mul x y) one) : Apart x zero := by
  obtain ⟨j, N, hN⟩ := pos_eventually (pos_congr (eqv_symm h) pos_one)
  let B := bound y
  let m := N + (j + B) + 2
  let k := m + mulShift x y
  have hk1 : le (dyadic j) (SFrac.mul (x.seq k) (y.seq k)) := hN m (Nat.le_trans
    (Nat.le_add_right N (j + B)) (Nat.le_add_right _ _))
  have hb : le (SFrac.mul (x.seq k) (y.seq k)) (SFrac.mul (ofNat B) (abs (x.seq k))) :=
    le_trans (le_abs _) (le_congr (SFrac.eqv_symm (abs_mul _ _)) (SFrac.mul_comm _ _)
      (mul_le_mul_nonneg (le_refl _) (abs_le_bound y k) (abs_nonneg _) (ofNat_nonneg _)))
  have hx : le (dyadic (j + B)) (abs (x.seq k)) :=
    match lt_or_le (abs (x.seq k)) (dyadic (j + B)) with
    | Or.inr h' => h'
    | Or.inl h' => absurd (le_trans hk1 hb) (lt_of_lt_of_le
        (mul_lt_mul_of_pos_left (ofNat_succ_pos _) h') (mul_dyadic_le (le_two_pow B) j))
  have hkj : j + B + 1 + 1 ≤ k :=
    Nat.le_trans (Nat.le_add_left _ N) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
      (Nat.le_add_right _ _))
  have small : lt (SFrac.add (dyadic k) (dyadic k)) (dyadic (j + B)) :=
    lt_of_le_of_lt (dyadic_add_le_of_le hkj) (dyadic_succ_lt _)
  rcases abs_cases (x.seq k) with ha | ha
  · -- x_k ≥ 1/2^{j+B} > 2/2ᵏ: x is positive
    exact Or.inr (pos_sub_of_gap (a := x) (b := zero) (n := k)
      (lt_of_lt_of_le (lt_congr (SFrac.eqv_symm (zero_add _)) (SFrac.eqv_refl _) small)
        (le_congr (SFrac.eqv_refl _) ha hx)))
  · -- −x_k ≥ 1/2^{j+B}: x is negative
    have hneg : le (dyadic (j + B)) (SFrac.neg (x.seq k)) := le_congr (SFrac.eqv_refl _) ha hx
    exact Or.inl (pos_sub_of_gap (a := zero) (b := x) (n := k)
      (lt_congr (SFrac.eqv_refl _) (SFrac.add_neg (x.seq k))
        (lt_of_lt_of_le (add_lt_add_left (x.seq k) small) (add_le_add_left _ hneg))))

/-- A real is invertible exactly when it is apart from `0`. -/
theorem apart_zero_iff_invertible (x : Real) : Apart x zero ↔ ∃ y, Eqv (mul x y) one :=
  ⟨exists_inv_of_apart_zero, fun ⟨_, hy⟩ => apart_zero_of_mul_eqv_one hy⟩

end Real

/-! ## The converse comparison: a decided cut gives a real -/

open SFrac in
/-- A cut whose locatedness comes as a decision: for `q < r`, a choice, as data, of `q` below or
`r` above; together with a rational below and a rational above. -/
structure DecidedCut extends Cut where
  lo : SFrac
  hi : SFrac
  lo_lower : lower lo
  hi_upper : upper hi
  locate : (q r : SFrac) → lt q r → PSum (lower q) (upper r)

namespace DecidedCut

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

variable (c : DecidedCut)

theorem lower_of_le {q r : SFrac} (h : le q r) (hr : c.lower r) : c.lower q :=
  match lt_or_le q r with
  | Or.inl hlt => (c.lower_rounded q).2 ⟨r, hlt, hr⟩
  | Or.inr hle => c.lower_congr (le_antisymm hle h) hr

theorem upper_of_le {q r : SFrac} (h : le q r) (hq : c.upper q) : c.upper r :=
  match lt_or_le q r with
  | Or.inl hlt => (c.upper_rounded r).2 ⟨q, hlt, hq⟩
  | Or.inr hle => c.upper_congr (le_antisymm h hle) hq

theorem lt_of_lower_upper {l u : SFrac} (hl : c.lower l) (hu : c.upper u) : lt l u :=
  match lt_or_le l u with
  | Or.inl h => h
  | Or.inr h => absurd hu (fun hu => c.disjoint u (c.lower_of_le h hl) hu)

/-- A bracket: a rational below and a rational above. -/
structure Bracket where
  l : SFrac
  u : SFrac
  hl : c.lower l
  hu : c.upper u

variable {c}

/-- The length of a bracket. -/
def Bracket.len (b : Bracket c) : SFrac := add b.u (neg b.l)

/-- One quarter. -/
def quarter : SFrac := dyadic 2

theorem quarter_nonneg : le zero quarter := dyadic_nonneg 2

theorem two_quarters_lt_one : lt (add quarter quarter) one := fun h =>
  -- `h` says `16 ≤ 8`
  Nat.not_succ_le_self 8 (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 9 ≤ 16) h)

theorem len_pos (b : Bracket c) : lt zero b.len := sub_pos_of_lt (c.lt_of_lower_upper b.hl b.hu)

/-- A quarter of the bracket's length. -/
def Bracket.delta (b : Bracket c) : SFrac := mul b.len quarter

theorem delta_nonneg (b : Bracket c) : le zero b.delta :=
  mul_nonneg (le_of_lt (len_pos b)) quarter_nonneg

/-- The points a quarter in from each end are in order. -/
theorem Bracket.inner_lt (b : Bracket c) : lt (add b.l b.delta) (add b.u (neg b.delta)) :=
  -- (u − δ) − (l + δ) = L − 2δ = L · (1 − 2/4) > 0
  have h2 : lt (mul b.len (add quarter quarter)) (mul b.len one) :=
    mul_lt_mul_of_pos_left (len_pos b) two_quarters_lt_one
  have e1 : add (add b.u (neg b.delta)) (neg (add b.l b.delta)) ≈q
      add (mul b.len one) (neg (mul b.len (add quarter quarter))) :=
    Ring.eqv_of_check cring (Ring.env cring [b.l, b.u, quarter])
      ((Ring.v 1 - (Ring.v 1 - Ring.v 0) * Ring.v 2) -
        (Ring.v 0 + (Ring.v 1 - Ring.v 0) * Ring.v 2))
      ((Ring.v 1 - Ring.v 0) * 1 - (Ring.v 1 - Ring.v 0) * (Ring.v 2 + Ring.v 2)) rfl
  have hpos : lt zero (add (add b.u (neg b.delta)) (neg (add b.l b.delta))) :=
    lt_congr (eqv_refl _) (eqv_symm e1) (sub_pos_of_lt h2)
  lt_congr (zero_add _) (sub_add_cancel _ _) (add_lt_add_right (add b.l b.delta) hpos)

/-- Narrow a bracket according to a decision about its inner points. -/
def Bracket.stepOf (b : Bracket c) :
    PSum (c.lower (add b.l b.delta)) (c.upper (add b.u (neg b.delta))) → Bracket c
  | PSum.inl h => ⟨add b.l b.delta, b.u, h, b.hu⟩
  | PSum.inr h => ⟨b.l, add b.u (neg b.delta), b.hl, h⟩

/-- Narrowing: ask about the points a quarter in from each end, and keep the part allowed. -/
def Bracket.step (b : Bracket c) : Bracket c :=
  b.stepOf (c.locate _ _ b.inner_lt)

/-- Each step multiplies the length by `3/4`. -/
theorem Bracket.stepOf_len (b : Bracket c) :
    ∀ x, (b.stepOf x).len ≈q mul b.len (add one (neg quarter))
  | PSum.inl _ => Ring.eqv_of_check cring (Ring.env cring [b.l, b.u, quarter])
      (Ring.v 1 - (Ring.v 0 + (Ring.v 1 - Ring.v 0) * Ring.v 2))
      ((Ring.v 1 - Ring.v 0) * (1 - Ring.v 2)) rfl
  | PSum.inr _ => Ring.eqv_of_check cring (Ring.env cring [b.l, b.u, quarter])
      ((Ring.v 1 - (Ring.v 1 - Ring.v 0) * Ring.v 2) - Ring.v 0)
      ((Ring.v 1 - Ring.v 0) * (1 - Ring.v 2)) rfl

theorem Bracket.stepOf_l (b : Bracket c) : ∀ x, le b.l (b.stepOf x).l
  | PSum.inl _ => le_add_of_nonneg _ (delta_nonneg b)
  | PSum.inr _ => le_refl _

theorem Bracket.stepOf_u (b : Bracket c) : ∀ x, le (b.stepOf x).u b.u
  | PSum.inl _ => le_refl _
  | PSum.inr _ => le_congr (eqv_refl _) (add_zero _)
      (add_le_add_left _ (neg_nonpos (delta_nonneg b)))

variable (c)

/-- The initial bracket. -/
def start : Bracket c := ⟨c.lo, c.hi, c.lo_lower, c.hi_upper⟩

/-- The bracket after `k` steps. -/
def iter : Nat → Bracket c
  | 0 => start c
  | k + 1 => (iter k).step

variable {c}

theorem iter_l_mono {a b : Nat} (h : a ≤ b) : le (iter c a).l (iter c b).l := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (Bracket.stepOf_l _ _)

theorem iter_u_anti {a b : Nat} (h : a ≤ b) : le (iter c b).u (iter c a).u := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (Bracket.stepOf_u _ _) ih

theorem len_nonneg (b : Bracket c) : le zero b.len := le_of_lt (len_pos b)

/-- Three steps at least halve the length: `(3/4)³ ≤ 1/2`. -/
theorem iter_len_three (k : Nat) :
    le (iter c (k + 3)).len (mul (iter c k).len (dyadic 1)) := by
  let R := add one (neg quarter)
  have hR : le (mul (mul R R) R) (dyadic 1) := Nat.le_of_ble_eq_true rfl
  have hR0 : le zero R := Nat.le_of_ble_eq_true rfl
  have e : (iter c (k + 3)).len ≈q mul (iter c k).len (mul (mul R R) R) :=
    eqv_trans (Bracket.stepOf_len _ _) (eqv_trans (mul_congr (Bracket.stepOf_len _ _) (eqv_refl _))
      (eqv_trans (mul_congr (mul_congr (Bracket.stepOf_len _ _) (eqv_refl _)) (eqv_refl _))
        (Ring.eqv_of_check cring (Ring.env cring [(iter c k).len, R])
          ((Ring.v 0 * Ring.v 1) * Ring.v 1 * Ring.v 1)
          (Ring.v 0 * ((Ring.v 1 * Ring.v 1) * Ring.v 1))
          rfl)))
  exact le_congr (eqv_symm e) (eqv_refl _)
    (mul_le_mul_nonneg (le_refl _) hR (len_nonneg _) (dyadic_nonneg 1))

/-- After `3k` steps the length is at most the initial length over `2ᵏ`. -/
theorem iter_len_le : ∀ k, le (iter c (3 * k)).len (mul (start c).len (dyadic k))
  | 0 => le_congr (eqv_refl _) (eqv_symm (eqv_trans (mul_congr (eqv_refl _) (rfl : dyadic 0 ≈q one))
      (mul_one _))) (le_refl _)
  | k + 1 => le_trans (iter_len_three (3 * k))
      (le_congr (eqv_refl _) (eqv_trans (mul_assoc _ _ _)
          (mul_congr (eqv_refl _) (Real.dyadic_mul_dyadic k 1)))
        (mul_le_mul_nonneg (iter_len_le k) (le_refl _) (len_nonneg _) (dyadic_nonneg 1)))

theorem ofNat_le {a b : Nat} (h : a ≤ b) : le (ofNat a) (ofNat b) := by
  show a * 1 + 0 * 1 ≤ b * 1 + 0 * 1
  rw [Nat.mul_one a, Nat.mul_one b, Nat.mul_one 0, Nat.add_zero, Nat.add_zero]
  exact h

variable (c)

/-- A computed bound on the initial length: `len ≤ 2ᴹ`. -/
def lenBound : Nat := (start c).len.num false

/-- The step read at the `n`-th term. -/
def idx (n : Nat) : Nat := 3 * (n + lenBound c)

variable {c}

theorem len_idx_le (n : Nat) : le (iter c (idx c n)).len (dyadic n) :=
  le_trans (iter_len_le _) (le_trans (mul_le_mul_of_nonneg_right
    (le_trans (le_ofNat_num _) (ofNat_le (le_two_pow (lenBound c)))) (dyadic_nonneg _))
    (mul_dyadic_le (Nat.le_refl _) n))

theorem dist_l_le_len {a b : Nat} (h : a ≤ b) :
    le (dist (iter c a).l (iter c b).l) (iter c a).len :=
  abs_le (le_trans (le_congr (eqv_refl _) (add_neg _) (add_le_add_right _ (iter_l_mono h)))
      (len_nonneg _))
    (le_congr (eqv_symm (Ring.eqv_of_check cring (Ring.env cring [(iter c a).l, (iter c b).l])
        (-(Ring.v 0 - Ring.v 1)) (Ring.v 1 - Ring.v 0) rfl)) (eqv_refl _)
      (add_le_add_right _ (le_trans (le_of_lt (c.lt_of_lower_upper (iter c b).hl (iter c b).hu))
        (iter_u_anti h))))

theorem u_le_l_add (n : Nat) : le (iter c (idx c n)).u (add (iter c (idx c n)).l (dyadic n)) :=
  le_congr (sub_add_cancel _ _) (add_comm _ _) (add_le_add_right _ (len_idx_le n))

variable (c)

/-- The real given by a decided cut: the lower ends of the narrowing brackets. -/
def toReal : Real :=
  ⟨fun n => (iter c (idx c n)).l, fun m n =>
    (Nat.le_total (idx c m) (idx c n)).elim
      (fun h => le_trans (dist_l_le_len h) (le_trans (len_idx_le m)
        (le_add_of_nonneg _ (dyadic_nonneg n))))
      (fun h => le_congr (dist_comm _ _) (eqv_refl _) (le_trans (dist_l_le_len h)
        (le_trans (len_idx_le n) (le_congr (add_zero _) (add_comm _ _)
          (add_le_add_left _ (dyadic_nonneg m))))))⟩

variable {c}

/-- The rationals below the real are those below the cut. -/
theorem below_toReal_iff (q : SFrac) : Real.Below (toReal c) q ↔ c.lower q :=
  ⟨fun ⟨n, h⟩ => c.lower_of_le (le_trans (le_add_of_nonneg q (dyadic_nonneg n)) (le_of_lt h))
      (iter c (idx c n)).hl,
   fun hq =>
    let ⟨r, hqr, hr⟩ := (c.lower_rounded q).1 hq
    let ⟨j, hj⟩ := exists_room hqr
    let n := j + 1
    have hu : lt r (iter c (idx c n)).u := c.lt_of_lower_upper hr (iter c (idx c n)).hu
    ⟨n, lt_of_add_lt_add_right (dyadic n)
      (lt_of_lt_of_le (lt_congr (eqv_trans (add_congr (eqv_refl q)
          (eqv_symm (dyadic_add_dyadic j))) (eqv_symm (add_assoc _ _ _))) (eqv_refl _)
          (lt_of_lt_of_lt hj hu)) (u_le_l_add n))⟩⟩

/-- The rationals above the real are those above the cut. -/
theorem above_toReal_iff (q : SFrac) : Real.Above (toReal c) q ↔ c.upper q :=
  ⟨fun ⟨n, h⟩ => c.upper_of_le (le_trans (u_le_l_add n) (le_of_lt h)) (iter c (idx c n)).hu,
   fun hq =>
    let ⟨r, hrq, hr⟩ := (c.upper_rounded q).1 hq
    let ⟨j, hj⟩ := exists_room hrq
    let n := j + 1
    have hl : lt (iter c (idx c n)).l r := c.lt_of_lower_upper (iter c (idx c n)).hl hr
    ⟨n, lt_of_lt_of_le (add_lt_add_right (dyadic n) hl)
      (le_trans (add_le_add_left r (dyadic_anti (Nat.le_succ j))) (le_of_lt hj))⟩⟩

/-- The round trip: the cut of the real given by a decided cut is that cut. -/
theorem toCut_toReal (q : SFrac) :
    ((Real.toCut (toReal c)).lower q ↔ c.lower q) ∧ ((Real.toCut (toReal c)).upper q ↔ c.upper q) :=
  ⟨below_toReal_iff q, above_toReal_iff q⟩

end DecidedCut

/-! ## Conversely, a real decides its cut -/

namespace Real

open SFrac

/-- The locatedness of the cut of a real, as a decision: for `q < r`, one comparison of
rationals at index `n = den (r − q) + 2` returns `q` below or `r` above. -/
def locate (x : Real) (q r : SFrac) (hqr : lt q r) : PSum (Below x q) (Above x r) :=
  let ε := SFrac.add r (SFrac.neg q)
  let n := ε.den + 2
  match decLe (x.seq n) (SFrac.add q (dyadic n)) with
  | isFalse h => PSum.inl ⟨n, h⟩
  | isTrue h => PSum.inr ⟨n, by
      -- xₙ + dₙ ≤ q + (dₙ + dₙ) = q + d_{N+1} < q + d_N ≤ q + ε = r
      have h1 : le (SFrac.add (x.seq n) (dyadic n))
          (SFrac.add q (dyadic (ε.den + 1))) :=
        le_trans (add_le_add_right _ h) (le_congr (SFrac.eqv_refl _)
          (SFrac.eqv_trans (SFrac.add_assoc _ _ _)
            (SFrac.add_congr (SFrac.eqv_refl _) (dyadic_add_dyadic (ε.den + 1)))) (le_refl _))
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (add_lt_add_left q (dyadic_succ_lt ε.den))
        (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, r])
          (Ring.v 0 + (Ring.v 1 - Ring.v 0)) (Ring.v 1) rfl)
          (add_le_add_left q (dyadic_le (sub_pos_of_lt hqr)))))⟩

/-- A rational below a real: `x₀ − 2`. -/
def lowerPt (x : Real) : SFrac := SFrac.add (x.seq 0) (SFrac.neg (SFrac.add (dyadic 0) (dyadic 0)))

/-- A rational above a real: `x₀ + 2`. -/
def upperPt (x : Real) : SFrac := SFrac.add (x.seq 0) (SFrac.add (dyadic 0) (dyadic 0))

theorem below_lowerPt (x : Real) : Below x (lowerPt x) :=
  let u := dyadic 0
  ⟨0, lt_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x.seq 0, u])
      ((Ring.v 0 - (Ring.v 1 + Ring.v 1)) + Ring.v 1) (Ring.v 0 - Ring.v 1) rfl))
    (sub_add_cancel (x.seq 0) u)
    (lt_add_of_pos (SFrac.add (x.seq 0) (SFrac.neg u)) (dyadic_pos 0))⟩

theorem above_upperPt (x : Real) : Above x (upperPt x) :=
  let u := dyadic 0
  ⟨0, add_lt_add_left (x.seq 0) (lt_add_of_pos u (dyadic_pos 0))⟩

end Real

namespace DecidedCut

/-- A cut that agrees with the cut of a real `x` is a decided cut: its locatedness is decided
through `x` (`Real.locate`). -/
def ofReal (c : Cut) (x : Real)
    (h : ∀ q, (c.lower q ↔ Real.Below x q) ∧ (c.upper q ↔ Real.Above x q)) : DecidedCut :=
  { c with
    lo := Real.lowerPt x
    hi := Real.upperPt x
    lo_lower := (h _).1.2 (Real.below_lowerPt x)
    hi_upper := (h _).2.2 (Real.above_upperPt x)
    locate := fun q r hqr =>
      match Real.locate x q r hqr with
      | PSum.inl hb => PSum.inl ((h q).1.2 hb)
      | PSum.inr ha => PSum.inr ((h r).2.2 ha) }

/-- The decided cut `ofReal c x h` has the cut `c`. -/
theorem ofReal_toCut (c : Cut) (x : Real)
    (h : ∀ q, (c.lower q ↔ Real.Below x q) ∧ (c.upper q ↔ Real.Above x q)) :
    (ofReal c x h).toCut = c := rfl

end DecidedCut

/-- Every real gives a decided cut, whose cut is the real's cut. -/
def Real.toDecidedCut (x : Real) : DecidedCut :=
  DecidedCut.ofReal (Real.toCut x) x fun _ => ⟨Iff.rfl, Iff.rfl⟩

/-- The cut of `Real.toDecidedCut x` is the cut of `x`. -/
theorem Real.toDecidedCut_toCut (x : Real) : (Real.toDecidedCut x).toCut = Real.toCut x := rfl

end NumberTheory
