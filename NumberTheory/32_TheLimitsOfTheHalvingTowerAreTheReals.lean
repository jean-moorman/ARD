import NumberTheory.«31_HalvingSelfRelationIsTheDyadicTower»

/-!
# 32 — The limits of the halving tower are the reals

A real number is a sequence of rationals that is *regular* along the halving tower:
`|xₘ − xₙ| ≤ 1/2ᵐ + 1/2ⁿ` (`Real`). Two reals are equal when, for every `k`, their terms are
eventually within `1/2ᵏ` (`Real.Eqv`); this is an equivalence (`Real.eqv_refl`, `Real.eqv_symm`,
`Real.eqv_trans`) and agrees with Bishop's form `|xₙ − yₙ| ≤ 2/2ⁿ` for all `n`
(`Real.eqv_of_close`, `Real.close_of_eqv`). The reals are a setoid, not a quotient.

* **The limits of the tower.** Every real is equal to a real whose `n`-th term lies on level
  `n + 2` of the tower (`Real.towerSeq`, `Real.towerSeq_eqv`, `Real.towerSeq_atLevel`): the
  nearest tower point is computed (`SFrac.nearDyad`), not chosen.
* **The rationals embed faithfully** as constant sequences (`Real.ofRat`, `Real.ofRat_eqv_iff`).
* **Addition and negation** respect equality and satisfy the laws of an abelian group
  (`Real.add_congr`, `Real.neg_congr`, `Real.add_comm`, `Real.add_assoc`, `Real.add_zero`,
  `Real.add_neg`).

No choice is used: every modulus is the fixed one of the tower. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

namespace SFrac

local infix:50 " ≈q " => Eqv

/-! ## Distance and the dyadic bounds -/

/-- The distance `|a − b|`. -/
def dist (a b : SFrac) : SFrac := abs (add a (neg b))

theorem dist_def (a b : SFrac) : dist a b = abs (add a (neg b)) := rfl

theorem dist_nonneg (a b : SFrac) : le zero (dist a b) := abs_nonneg _

theorem abs_zero : abs zero ≈q zero := abs_unique (le_refl zero) (Or.inl (eqv_refl _))

theorem dist_self (a : SFrac) : dist a a ≈q zero := eqv_trans (abs_congr (add_neg a)) abs_zero

theorem dist_comm (a b : SFrac) : dist a b ≈q dist b a :=
  eqv_trans (eqv_symm (abs_neg _)) (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
    (-(Ring.v 0 - Ring.v 1)) (Ring.v 1 - Ring.v 0) rfl))

theorem dist_congr {a a' b b' : SFrac} (ha : a ≈q a') (hb : b ≈q b') : dist a b ≈q dist a' b' :=
  abs_congr (add_congr ha (neg_congr hb))

/-- The triangle inequality for distances. -/
theorem dist_triangle (a b c : SFrac) : le (dist a c) (add (dist a b) (dist b c)) :=
  le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b, c])
    ((Ring.v 0 - Ring.v 1) + (Ring.v 1 - Ring.v 2)) (Ring.v 0 - Ring.v 2) rfl)) (eqv_refl _)
    (abs_add_le _ _)

theorem dist_add_add (a b c d : SFrac) :
    le (dist (add a b) (add c d)) (add (dist a c) (dist b d)) :=
  le_congr (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b, c, d])
    ((Ring.v 0 - Ring.v 2) + (Ring.v 1 - Ring.v 3)) ((Ring.v 0 + Ring.v 1) - (Ring.v 2 + Ring.v 3))
    rfl)) (eqv_refl _) (abs_add_le _ _)

theorem dist_neg (a b : SFrac) : dist (neg a) (neg b) ≈q dist a b :=
  eqv_trans (abs_congr (Ring.eqv_of_check cring (Ring.env cring [a, b])
    (-Ring.v 0 - -Ring.v 1) (-(Ring.v 0 - Ring.v 1)) rfl)) (abs_neg _)

theorem abs_eqv_zero {x : SFrac} (h : abs x ≈q zero) : x ≈q zero :=
  (abs_cases x).elim (fun hx => eqv_trans (eqv_symm hx) h)
    (fun hx => eqv_trans (eqv_symm (neg_neg x))
      (eqv_trans (neg_congr (eqv_trans (eqv_symm hx) h)) neg_zero))

theorem eqv_of_dist_eqv_zero {a b : SFrac} (h : dist a b ≈q zero) : a ≈q b :=
  eqv_trans (eqv_symm (sub_add_cancel a b))
    (eqv_trans (add_congr (abs_eqv_zero h) (eqv_refl b)) (zero_add b))

theorem dyadic_succ_lt (n : Nat) : lt (dyadic (n + 1)) (dyadic n) :=
  lt_congr (eqv_refl _) (dyadic_add_dyadic n) (lt_add_of_pos _ (dyadic_pos _))

theorem dyadic_anti {m n : Nat} (h : m ≤ n) : le (dyadic n) (dyadic m) := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (le_of_lt (dyadic_succ_lt _)) ih

/-- Four times `1/2ⁿ`. -/
def four (n : Nat) : SFrac := add (add (dyadic n) (dyadic n)) (add (dyadic n) (dyadic n))

theorem four_succ_succ (k : Nat) : four (k + 2) ≈q dyadic k :=
  eqv_trans (add_congr (dyadic_add_dyadic (k + 1)) (dyadic_add_dyadic (k + 1)))
    (dyadic_add_dyadic k)

theorem four_anti {m n : Nat} (h : m ≤ n) : le (four n) (four m) :=
  have d := dyadic_anti h
  add_le_add (add_le_add d d) (add_le_add d d)

theorem two_le_four (n : Nat) : le (add (dyadic n) (dyadic n)) (four n) :=
  le_add_of_nonneg _ (le_congr (add_zero zero) (eqv_refl _)
    (add_le_add (dyadic_nonneg n) (dyadic_nonneg n)))

/-- A nonnegative rational below every `1/2ᵏ` is zero. -/
theorem eqv_zero_of_le_dyadic {a : SFrac} (h0 : le zero a) (h : ∀ k, le a (dyadic k)) :
    a ≈q zero :=
  match lt_or_le zero a with
  | Or.inr h' => le_antisymm h' h0
  | Or.inl hpos => absurd (lt_of_le_of_lt (dyadic_le hpos)
      (lt_of_le_of_lt (h (a.den + 1)) (dyadic_succ_lt a.den))) (lt_irrefl _)

theorem sub_le_of_le_add {a b c : SFrac} (h : le a (add b c)) : le (add a (neg b)) c :=
  le_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [b, c])
    ((Ring.v 0 + Ring.v 1) - Ring.v 0) (Ring.v 1) rfl) (add_le_add_right (neg b) h)

/-- If `a ≤ b + 1/2ʲ` for every `j`, then `a ≤ b`. -/
theorem le_of_le_add_dyadic {a b : SFrac} (h : ∀ j, le a (add b (dyadic j))) : le a b :=
  match lt_or_le b a with
  | Or.inr h' => h'
  | Or.inl hlt =>
    let ε := add a (neg b)
    absurd (lt_of_le_of_lt (dyadic_le (sub_pos_of_lt hlt))
      (lt_of_le_of_lt (sub_le_of_le_add (h (ε.den + 1))) (dyadic_succ_lt ε.den))) (lt_irrefl _)

/-! ## The nearest point of a level, computed -/

/-- The quotient of `m · 2ⁿ` by `d`, computed. -/
def nearNat (m d : Nat) (hd : 0 < d) (n : Nat) : Nat := (divModAux d hd (m * 2 ^ n)).1.1

/-- The numerator of the nearest point of level `n` to `±m / d`. -/
def nearW (d : Nat) (hd : 0 < d) (n : Nat) : Bool × Nat → Weight
  | (false, m) => zofNat (nearNat m d hd n)
  | (true, m) => zneg (zofNat (nearNat m d hd n))

/-- The numerator of a point of level `n` within `1/2ⁿ` of `p`, computed. -/
def nearDyad (p : SFrac) (n : Nat) : Weight := nearW p.den p.den_pos n (sm p)

/-- `p` lies within `1/2ⁿ` of the computed point `nearDyad p n / 2ⁿ`. -/
theorem dist_nearDyad_le (p : SFrac) (n : Nat) :
    le (dist p (dyad (nearDyad p n) n)) (dyadic n) := by
  have e := eqv_signMag p
  show le (abs (add p (neg (dyad (nearW p.den p.den_pos n (sm p)) n)))) (dyadic n)
  generalize sm p = s at e ⊢
  obtain ⟨b, m⟩ := s
  have hb := le_dyadic_of_divMod p.den_pos (divModAux p.den p.den_pos (m * 2 ^ n)).2.1
    (divModAux p.den p.den_pos (m * 2 ^ n)).2.2
  cases b with
  | false => exact le_congr (abs_congr (add_congr (eqv_symm e) (eqv_refl _))) (eqv_refl _) hb
  | true =>
    refine le_congr ?_ (eqv_refl _) hb
    let a : SFrac := ⟨zofNat m, p.den, p.den_pos⟩
    let c : SFrac := dyad (zofNat (nearNat m p.den p.den_pos n)) n
    have ring : add (neg a) (neg (neg c)) ≈q neg (add a (neg c)) :=
      Ring.eqv_of_check cring (Ring.env cring [a, c]) (-Ring.v 0 - -Ring.v 1)
        (-(Ring.v 0 - Ring.v 1)) rfl
    exact eqv_trans (eqv_symm (abs_neg _))
      (abs_congr (eqv_trans (eqv_symm ring) (add_congr (eqv_symm e) (eqv_refl _))))

end SFrac

/-! ## The reals -/

open SFrac in
/-- A real number: a sequence of rationals regular along the halving tower,
`|xₘ − xₙ| ≤ 1/2ᵐ + 1/2ⁿ`. -/
structure Real where
  seq : Nat → SFrac
  reg : ∀ m n, le (dist (seq m) (seq n)) (add (dyadic m) (dyadic n))

namespace Real

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

/-- Equality of reals: for every `k`, the terms are eventually within `1/2ᵏ`. -/
def Eqv (x y : Real) : Prop := ∀ k, ∃ N, ∀ n, N ≤ n → le (dist (x.seq n) (y.seq n)) (dyadic k)

theorem eqv_def (x y : Real) :
    Eqv x y = ∀ k, ∃ N, ∀ n, N ≤ n → le (dist (x.seq n) (y.seq n)) (dyadic k) := rfl

theorem eqv_refl (x : Real) : Eqv x x := fun k =>
  ⟨0, fun _ _ => le_congr (eqv_symm (dist_self _)) (SFrac.eqv_refl _) (dyadic_nonneg k)⟩

theorem eqv_symm {x y : Real} (h : Eqv x y) : Eqv y x := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => le_congr (dist_comm _ _) (SFrac.eqv_refl _) (hN n hn)⟩

theorem eqv_trans {x y z : Real} (h₁ : Eqv x y) (h₂ : Eqv y z) : Eqv x z := fun k =>
  let ⟨N₁, hN₁⟩ := h₁ (k + 1)
  let ⟨N₂, hN₂⟩ := h₂ (k + 1)
  ⟨N₁ + N₂, fun n hn => le_trans (dist_triangle _ (y.seq n) _)
    (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic k)
      (add_le_add (hN₁ n (Nat.le_trans (Nat.le_add_right _ _) hn))
        (hN₂ n (Nat.le_trans (Nat.le_add_left _ _) hn))))⟩

/-- Terms equal at every index give equal reals. -/
theorem eqv_of_pointwise {x y : Real} (h : ∀ n, x.seq n ≈q y.seq n) : Eqv x y := fun k =>
  ⟨0, fun n _ => le_congr (SFrac.eqv_symm (SFrac.eqv_trans (dist_congr (h n) (SFrac.eqv_refl _))
    (dist_self _))) (SFrac.eqv_refl _) (dyadic_nonneg k)⟩

/-- Terms within `4/2ⁿ` at every index give equal reals. -/
theorem eqv_of_close4 {x y : Real} (h : ∀ n, le (dist (x.seq n) (y.seq n)) (four n)) :
    Eqv x y := fun k =>
  ⟨k + 2, fun n hn => le_trans (h n) (le_congr (SFrac.eqv_refl _) (four_succ_succ k)
    (four_anti hn))⟩

/-- Bishop's form implies equality: `|xₙ − yₙ| ≤ 2/2ⁿ` for all `n`. -/
theorem eqv_of_close {x y : Real}
    (h : ∀ n, le (dist (x.seq n) (y.seq n)) (add (dyadic n) (dyadic n))) : Eqv x y :=
  eqv_of_close4 fun n => le_trans (h n) (two_le_four n)

/-- Equality implies Bishop's form: `|xₙ − yₙ| ≤ 2/2ⁿ` for all `n`. -/
theorem close_of_eqv {x y : Real} (h : Eqv x y) (n : Nat) :
    le (dist (x.seq n) (y.seq n)) (add (dyadic n) (dyadic n)) :=
  le_of_le_add_dyadic fun j =>
    let ⟨N, hN⟩ := h (j + 2)
    let m := N + (j + 2)
    have hm : le (dyadic m) (dyadic (j + 2)) := dyadic_anti (Nat.le_add_left _ _)
    have h1 := x.reg n m
    have h2 := hN m (Nat.le_add_right _ _)
    have h3 := y.reg m n
    -- |xₙ − yₙ| ≤ (dₙ + dₘ) + d_{j+2} + (dₘ + dₙ) ≤ 2dₙ + 3d_{j+2} ≤ 2dₙ + dⱼ
    have tri : le (dist (x.seq n) (y.seq n))
        (add (add (dist (x.seq n) (x.seq m)) (dist (x.seq m) (y.seq m)))
          (dist (y.seq m) (y.seq n))) :=
      le_trans (dist_triangle _ (y.seq m) _)
        (add_le_add_right _ (dist_triangle _ (x.seq m) _))
    let D := dyadic n
    let E := dyadic (j + 2)
    have bound : le (add (add (add D (dyadic m)) E) (add (dyadic m) D))
        (add (add D D) (add (add E E) E)) :=
      le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [D, E])
          (((Ring.v 0 + Ring.v 1) + Ring.v 1) + (Ring.v 1 + Ring.v 0))
          ((Ring.v 0 + Ring.v 0) + ((Ring.v 1 + Ring.v 1) + Ring.v 1)) rfl)
        (add_le_add (add_le_add (add_le_add (le_refl D) hm) (le_refl E))
          (add_le_add hm (le_refl D)))
    have three : le (add (add E E) E) (dyadic j) :=
      le_trans (le_add_of_nonneg _ (dyadic_nonneg (j + 2)))
        (le_congr (Ring.eqv_of_check cring (Ring.env cring [E])
            ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0))
            (((Ring.v 0 + Ring.v 0) + Ring.v 0) + Ring.v 0)
            rfl) (four_succ_succ j) (le_refl (four (j + 2))))
    le_trans tri (le_trans (add_le_add (add_le_add h1 h2) h3)
      (le_trans bound (add_le_add_left _ three)))

/-! ## The rationals embed -/

/-- A rational as a constant sequence. -/
def ofRat (p : SFrac) : Real :=
  ⟨fun _ => p, fun m n => le_congr (SFrac.eqv_symm (SFrac.eqv_trans (dist_self p)
    (SFrac.eqv_refl _))) (SFrac.eqv_refl _) (le_congr (add_zero zero) (SFrac.eqv_refl _)
      (add_le_add (dyadic_nonneg m) (dyadic_nonneg n)))⟩

/-- The rationals embed faithfully. -/
theorem ofRat_eqv_iff (p q : SFrac) : Eqv (ofRat p) (ofRat q) ↔ p ≈q q :=
  ⟨fun h => eqv_of_dist_eqv_zero (eqv_zero_of_le_dyadic (dist_nonneg _ _) fun k =>
      let ⟨N, hN⟩ := h k
      hN N (Nat.le_refl _)),
   fun h => eqv_of_pointwise fun _ => h⟩

/-! ## The limits of the halving tower -/

/-- The tower sequence of a real: its `n`-th term is the computed point of level `n + 2` nearest
to `x_{n+2}`. -/
def towerSeq (x : Real) : Real :=
  ⟨fun n => dyad (nearDyad (x.seq (n + 2)) (n + 2)) (n + 2), fun m n => by
    let ym := dyad (nearDyad (x.seq (m + 2)) (m + 2)) (m + 2)
    let yn := dyad (nearDyad (x.seq (n + 2)) (n + 2)) (n + 2)
    have h1 : le (dist ym (x.seq (m + 2))) (dyadic (m + 2)) :=
      le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_nearDyad_le _ _)
    have h2 := x.reg (m + 2) (n + 2)
    have h3 : le (dist (x.seq (n + 2)) yn) (dyadic (n + 2)) := dist_nearDyad_le _ _
    have tri : le (dist ym yn)
        (add (dist ym (x.seq (m + 2))) (add (dist (x.seq (m + 2)) (x.seq (n + 2)))
          (dist (x.seq (n + 2)) yn))) :=
      le_trans (dist_triangle _ (x.seq (m + 2)) _) (add_le_add_left _ (dist_triangle _ _ _))
    let A := dyadic (m + 2)
    let B := dyadic (n + 2)
    have e : add A (add (add A B) B) ≈q add (add A A) (add B B) :=
      Ring.eqv_of_check cring (Ring.env cring [A, B])
        (Ring.v 0 + ((Ring.v 0 + Ring.v 1) + Ring.v 1))
        ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 1)) rfl
    exact le_trans tri (le_trans (add_le_add h1 (add_le_add h2 h3))
      (le_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _)
        (add_le_add (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (m + 1))) (SFrac.eqv_refl _)
            (le_of_lt (dyadic_succ_lt m)))
          (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (n + 1))) (SFrac.eqv_refl _)
            (le_of_lt (dyadic_succ_lt n))))))⟩

/-- Every term of the tower sequence lies on the tower, at level `n + 2`. -/
theorem towerSeq_atLevel (x : Real) (n : Nat) : AtLevel (n + 2) ((towerSeq x).seq n) :=
  atLevel_dyad _ _

/-- Every real is the limit of its tower sequence. -/
theorem towerSeq_eqv (x : Real) : Eqv (towerSeq x) x :=
  eqv_of_close4 fun n =>
    have h1 : le (dist ((towerSeq x).seq n) (x.seq (n + 2))) (dyadic (n + 2)) :=
      le_congr (dist_comm _ _) (SFrac.eqv_refl _) (dist_nearDyad_le _ _)
    have h2 := x.reg (n + 2) n
    let D := dyadic n
    have a2 : le (dyadic (n + 2)) D := dyadic_anti (Nat.le_add_right n 2)
    have three_le_four : le (add D (add D D)) (four n) :=
      le_trans (le_add_of_nonneg _ (dyadic_nonneg n))
        (le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [D])
          ((Ring.v 0 + (Ring.v 0 + Ring.v 0)) + Ring.v 0)
          ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) rfl) (le_refl _))
    le_trans (dist_triangle _ (x.seq (n + 2)) _)
      (le_trans (add_le_add h1 h2)
        (le_trans (add_le_add a2 (add_le_add a2 (le_refl D))) three_le_four))

/-! ## Addition and negation -/

/-- The sum of two reals: `(x + y)ₙ = x_{n+1} + y_{n+1}`. -/
def add (x y : Real) : Real :=
  ⟨fun n => SFrac.add (x.seq (n + 1)) (y.seq (n + 1)), fun m n =>
    le_trans (dist_add_add _ _ _ _)
      (le_trans (add_le_add (x.reg (m + 1) (n + 1)) (y.reg (m + 1) (n + 1)))
        (le_congr (SFrac.eqv_refl _)
          (SFrac.eqv_trans (Ring.eqv_of_check cring
              (Ring.env cring [dyadic (m + 1), dyadic (n + 1)])
              ((Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 1))
              ((Ring.v 0 + Ring.v 0) + (Ring.v 1 + Ring.v 1)) rfl)
            (SFrac.add_congr (dyadic_add_dyadic m) (dyadic_add_dyadic n)))
          (le_refl _)))⟩

/-- The negative of a real. -/
def neg (x : Real) : Real :=
  ⟨fun n => SFrac.neg (x.seq n), fun m n =>
    le_congr (SFrac.eqv_symm (dist_neg _ _)) (SFrac.eqv_refl _) (x.reg m n)⟩

/-- Zero. -/
def zero : Real := ofRat SFrac.zero

theorem add_congr {x x' y y' : Real} (hx : Eqv x x') (hy : Eqv y y') :
    Eqv (add x y) (add x' y') := fun k =>
  let ⟨N₁, h₁⟩ := hx (k + 1)
  let ⟨N₂, h₂⟩ := hy (k + 1)
  ⟨N₁ + N₂, fun n hn => le_trans (dist_add_add _ _ _ _)
    (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic k)
      (add_le_add (h₁ (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn)))
        (h₂ (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn)))))⟩

theorem neg_congr {x y : Real} (h : Eqv x y) : Eqv (neg x) (neg y) := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => le_congr (SFrac.eqv_symm (dist_neg _ _)) (SFrac.eqv_refl _) (hN n hn)⟩

theorem add_comm (x y : Real) : Eqv (add x y) (add y x) :=
  eqv_of_pointwise fun _ => SFrac.add_comm _ _

theorem add_neg (x : Real) : Eqv (add x (neg x)) zero :=
  eqv_of_pointwise fun _ => SFrac.add_neg _

theorem add_zero (x : Real) : Eqv (add x zero) x :=
  eqv_of_close4 fun n =>
    le_trans (le_congr (dist_congr (SFrac.eqv_symm (SFrac.add_zero _)) (SFrac.eqv_refl _))
      (SFrac.eqv_refl _) (x.reg (n + 1) n))
      (le_trans (add_le_add (dyadic_anti (Nat.le_succ n)) (le_refl _)) (two_le_four n))

theorem add_assoc (x y z : Real) : Eqv (add (add x y) z) (add x (add y z)) :=
  eqv_of_close4 fun n =>
    have e : SFrac.add (SFrac.add (SFrac.add (x.seq (n + 2)) (y.seq (n + 2))) (z.seq (n + 1)))
        (SFrac.neg (SFrac.add (x.seq (n + 1)) (SFrac.add (y.seq (n + 2)) (z.seq (n + 2))))) ≈q
        SFrac.add (SFrac.add (x.seq (n + 2)) (SFrac.neg (x.seq (n + 1))))
          (SFrac.add (z.seq (n + 1)) (SFrac.neg (z.seq (n + 2)))) :=
      Ring.eqv_of_check cring
        (Ring.env cring [x.seq (n + 2), y.seq (n + 2), z.seq (n + 1), x.seq (n + 1), z.seq (n + 2)])
        (((Ring.v 0 + Ring.v 1) + Ring.v 2) - (Ring.v 3 + (Ring.v 1 + Ring.v 4)))
        ((Ring.v 0 - Ring.v 3) + (Ring.v 2 - Ring.v 4)) rfl
    have a1 : le (dyadic (n + 1)) (dyadic n) := dyadic_anti (Nat.le_succ n)
    have a2 : le (dyadic (n + 2)) (dyadic n) := dyadic_anti (Nat.le_add_right n 2)
    le_trans (le_congr (abs_congr (SFrac.eqv_symm e)) (SFrac.eqv_refl _) (abs_add_le _ _))
      (add_le_add (le_trans (x.reg (n + 2) (n + 1)) (add_le_add a2 a1))
        (le_trans (z.reg (n + 1) (n + 2)) (add_le_add a1 a2)))

end Real

end NumberTheory
