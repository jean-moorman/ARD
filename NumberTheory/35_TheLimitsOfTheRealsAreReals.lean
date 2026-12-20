import NumberTheory.«34_TheRealsAreDistinguishedByApartness»

/-!
# 35 — The limits of the reals are reals

Completeness, with the fixed modulus of the halving tower and no choice.

* **Distance between reals** in Bishop's form: `|x − y| ≤ ε` means `|xₖ − yₖ| ≤ ε + 2/2ᵏ` for
  every `k` (`Real.DistLe`). Any constant slack already suffices (`Real.distLe_of_slack`); equality
  is distance `0` (`Real.distLe_zero_iff`), and distances respect equality (`Real.distLe_congr`).
* **A regular sequence of reals**, `|Xₘ − Xₙ| ≤ 1/2ᵐ + 1/2ⁿ` (`Real.IsRegSeq`), has a limit: the
  diagonal `(lim X)ₙ = (X_{n+2})_{n+2}` (`Real.lim`), with `|Xₙ − lim X| ≤ 1/2ⁿ`
  (`Real.tendsto_lim`). Limits are unique up to equality (`Real.tendsto_unique`) and respect
  equality of sequences (`Real.lim_congr`).
* **Every real is the limit of its own terms**, as constant reals (`Real.tendsto_ofRat_seq`): the
  reals are the limits of the rationals, and the limits of the reals add nothing new.

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

namespace Real

open SFrac

local infix:50 " ≈q " => SFrac.Eqv

/-! ## Distance between reals -/

/-- `|x − y| ≤ ε`: `|xₖ − yₖ| ≤ ε + 2/2ᵏ` for every `k`. -/
def DistLe (x y : Real) (ε : SFrac) : Prop :=
  ∀ k, le (dist (x.seq k) (y.seq k)) (SFrac.add ε (SFrac.add (dyadic k) (dyadic k)))

theorem distLe_def (x y : Real) (ε : SFrac) :
    DistLe x y ε =
      ∀ k, le (dist (x.seq k) (y.seq k)) (SFrac.add ε (SFrac.add (dyadic k) (dyadic k))) := rfl

theorem four_eqv_mul (k : Nat) : four k ≈q SFrac.mul (ofNat 4) (dyadic k) :=
  SFrac.eqv_symm (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_symm (eval_numeral
      (Ring.env SFrac.cring [dyadic k]) 4)) (SFrac.eqv_refl _))
    (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dyadic k]) (4 * Ring.v 0)
      ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) rfl))

/-- Any constant slack suffices: if `|xₖ − yₖ| ≤ ε + C/2ᵏ` for every `k`, then `|x − y| ≤ ε`. -/
theorem distLe_of_slack {x y : Real} {ε : SFrac} (C : Nat)
    (h : ∀ k, le (dist (x.seq k) (y.seq k)) (SFrac.add ε (SFrac.mul (ofNat C) (dyadic k)))) :
    DistLe x y ε := fun k =>
  le_of_le_add_dyadic fun j => by
    let m := (j + 2) + C + k
    have hm1 : (j + 1) + C ≤ m := Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) C)
      (Nat.le_add_right _ _)
    have hm2 : (j + 1) + 1 ≤ m := Nat.le_trans (Nat.le_add_right _ C) (Nat.le_add_right _ _)
    have hC : le (SFrac.mul (ofNat C) (dyadic m)) (dyadic (j + 1)) :=
      le_trans (mul_le_mul_nonneg (le_refl _) (dyadic_anti hm1) (ofNat_nonneg _)
        (dyadic_nonneg _)) (mul_dyadic_le (le_two_pow C) (j + 1))
    have h2 : le (SFrac.add (dyadic m) (dyadic m)) (dyadic (j + 1)) := dyadic_add_le_of_le hm2
    have tri : le (dist (x.seq k) (y.seq k))
        (SFrac.add (SFrac.add (dist (x.seq k) (x.seq m)) (dist (x.seq m) (y.seq m)))
          (dist (y.seq m) (y.seq k))) :=
      le_trans (dist_triangle _ (y.seq m) _) (add_le_add_right _ (dist_triangle _ (x.seq m) _))
    let D := dyadic k
    let E := dyadic m
    let F := SFrac.mul (ofNat C) E
    have e : SFrac.add (SFrac.add (SFrac.add D E) (SFrac.add ε F)) (SFrac.add E D) ≈q
        SFrac.add (SFrac.add ε (SFrac.add D D)) (SFrac.add (SFrac.add E E) F) :=
      Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D, E, ε, F])
        (((Ring.v 0 + Ring.v 1) + (Ring.v 2 + Ring.v 3)) + (Ring.v 1 + Ring.v 0))
        ((Ring.v 2 + (Ring.v 0 + Ring.v 0)) + ((Ring.v 1 + Ring.v 1) + Ring.v 3)) rfl
    exact le_trans tri (le_trans (add_le_add (add_le_add (x.reg k m) (h m)) (y.reg m k))
      (le_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _) (add_le_add_left _
        (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j) (add_le_add h2 hC)))))

/-- Equality is distance `0`. -/
theorem distLe_zero_iff (x y : Real) : DistLe x y SFrac.zero ↔ Eqv x y :=
  ⟨fun h => eqv_of_close fun k => le_congr (SFrac.eqv_refl _) (zero_add _) (h k),
   fun h k => le_congr (SFrac.eqv_refl _) (SFrac.eqv_symm (zero_add _)) (close_of_eqv h k)⟩

/-- Distances respect equality. -/
theorem distLe_congr {x x' y y' : Real} {ε : SFrac} (hx : Eqv x x') (hy : Eqv y y')
    (h : DistLe x y ε) : DistLe x' y' ε :=
  distLe_of_slack 6 fun k =>
    let D := dyadic k
    have h1 : le (dist (x'.seq k) (x.seq k)) (SFrac.add D D) :=
      le_congr (dist_comm _ _) (SFrac.eqv_refl _) (close_of_eqv hx k)
    have h3 : le (dist (y.seq k) (y'.seq k)) (SFrac.add D D) := close_of_eqv hy k
    have six : SFrac.add (SFrac.add (SFrac.add D D) (SFrac.add ε (SFrac.add D D)))
        (SFrac.add D D) ≈q SFrac.add ε (SFrac.mul (ofNat 6) D) :=
      SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D, ε])
          (((Ring.v 0 + Ring.v 0) + (Ring.v 1 + (Ring.v 0 + Ring.v 0))) + (Ring.v 0 + Ring.v 0))
          (Ring.v 1 + 6 * Ring.v 0) rfl)
        (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.mul_congr (eval_numeral _ 6)
          (SFrac.eqv_refl _)))
    le_trans (dist_triangle _ (y.seq k) _)
      (le_trans (add_le_add_right _ (dist_triangle _ (x.seq k) _))
        (le_congr (SFrac.eqv_refl _) six (add_le_add (add_le_add h1 (h k)) h3)))

/-! ## Completeness -/

/-- A regular sequence of reals: `|Xₘ − Xₙ| ≤ 1/2ᵐ + 1/2ⁿ`. -/
def IsRegSeq (X : Nat → Real) : Prop :=
  ∀ m n, DistLe (X m) (X n) (SFrac.add (dyadic m) (dyadic n))

theorem isRegSeq_def (X : Nat → Real) :
    IsRegSeq X = ∀ m n, DistLe (X m) (X n) (SFrac.add (dyadic m) (dyadic n)) := rfl

/-- `X` tends to `x`: `|Xₙ − x| ≤ 1/2ⁿ` for every `n`. -/
def Tendsto (X : Nat → Real) (x : Real) : Prop := ∀ n, DistLe (X n) x (dyadic n)

theorem tendsto_def (X : Nat → Real) (x : Real) :
    Tendsto X x = ∀ n, DistLe (X n) x (dyadic n) := rfl

/-- The limit of a regular sequence of reals: the diagonal `(lim X)ₙ = (X_{n+2})_{n+2}`. -/
def lim (X : Nat → Real) (hX : IsRegSeq X) : Real :=
  ⟨fun n => (X (n + 2)).seq (n + 2), fun m n => by
    let A := dyadic (m + 2)
    let B := dyadic (n + 2)
    have h1 : le (dist ((X (m + 2)).seq (m + 2)) ((X (n + 2)).seq (m + 2)))
        (SFrac.add (SFrac.add A B) (SFrac.add A A)) := hX (m + 2) (n + 2) (m + 2)
    have h2 := (X (n + 2)).reg (m + 2) (n + 2)
    have e : SFrac.add (SFrac.add (SFrac.add A B) (SFrac.add A A)) (SFrac.add A B) ≈q
        SFrac.add (four (m + 2)) (SFrac.add B B) :=
      Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [A, B])
        (((Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 0)) + (Ring.v 0 + Ring.v 1))
        (((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) + (Ring.v 1 + Ring.v 1)) rfl
    exact le_trans (dist_triangle _ ((X (n + 2)).seq (m + 2)) _)
      (le_trans (add_le_add h1 h2) (le_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _)
        (add_le_add (le_congr (SFrac.eqv_refl _) (four_succ_succ m) (le_refl _))
          (le_congr (SFrac.eqv_symm (dyadic_add_dyadic (n + 1))) (SFrac.eqv_refl _)
            (le_of_lt (dyadic_succ_lt n))))))⟩

/-- A regular sequence of reals tends to its limit. -/
theorem tendsto_lim (X : Nat → Real) (hX : IsRegSeq X) : Tendsto X (lim X hX) := fun n =>
  distLe_of_slack 4 fun k =>
    let D := dyadic k
    let E := dyadic (k + 2)
    have h1 : le (dist ((X n).seq k) ((X (k + 2)).seq k))
        (SFrac.add (SFrac.add (dyadic n) E) (SFrac.add D D)) := hX n (k + 2) k
    have h2 : le (dist ((X (k + 2)).seq k) ((X (k + 2)).seq (k + 2))) (SFrac.add D E) :=
      (X (k + 2)).reg k (k + 2)
    have hE : le (SFrac.add E E) D := dyadic_add_le_of_le (Nat.le_succ _)
    have e : SFrac.add (SFrac.add (SFrac.add (dyadic n) E) (SFrac.add D D)) (SFrac.add D E) ≈q
        SFrac.add (dyadic n) (SFrac.add (SFrac.add (SFrac.add D D) D) (SFrac.add E E)) :=
      Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dyadic n, D, E])
        (((Ring.v 0 + Ring.v 2) + (Ring.v 1 + Ring.v 1)) + (Ring.v 1 + Ring.v 2))
        (Ring.v 0 + (((Ring.v 1 + Ring.v 1) + Ring.v 1) + (Ring.v 2 + Ring.v 2))) rfl
    le_trans (dist_triangle _ ((X (k + 2)).seq k) _)
      (le_trans (add_le_add h1 h2) (le_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _)
        (add_le_add_left _ (le_congr (SFrac.eqv_refl _)
          (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D])
            (((Ring.v 0 + Ring.v 0) + Ring.v 0) + Ring.v 0)
            ((Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) rfl) (four_eqv_mul k))
          (add_le_add_left _ hE)))))

/-- Limits are unique up to equality. -/
theorem tendsto_unique {X : Nat → Real} {x y : Real} (hx : Tendsto X x) (hy : Tendsto X y) :
    Eqv x y :=
  eqv_of_close4 fun k =>
    le_of_le_add_dyadic fun j =>
      let n := j + 1
      have h1 : le (dist (x.seq k) ((X n).seq k))
          (SFrac.add (dyadic n) (SFrac.add (dyadic k) (dyadic k))) :=
        le_congr (dist_comm _ _) (SFrac.eqv_refl _) (hx n k)
      have h2 := hy n k
      le_trans (dist_triangle _ ((X n).seq k) _) (le_trans (add_le_add h1 h2)
        (le_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring
            (Ring.env SFrac.cring [dyadic n, dyadic k])
            ((Ring.v 0 + (Ring.v 1 + Ring.v 1)) + (Ring.v 0 + (Ring.v 1 + Ring.v 1)))
            (((Ring.v 1 + Ring.v 1) + (Ring.v 1 + Ring.v 1)) + (Ring.v 0 + Ring.v 0)) rfl))
          (SFrac.eqv_refl _) (add_le_add_left _ (le_congr (SFrac.eqv_refl _)
            (dyadic_add_dyadic j) (le_refl _)))))

theorem tendsto_congr {X : Nat → Real} {x y : Real} (hxy : Eqv x y) (h : Tendsto X x) :
    Tendsto X y := fun n => distLe_congr (eqv_refl _) hxy (h n)

/-- Equal sequences have equal limits. -/
theorem lim_congr {X Y : Nat → Real} (hX : IsRegSeq X) (hY : IsRegSeq Y)
    (h : ∀ n, Eqv (X n) (Y n)) : Eqv (lim X hX) (lim Y hY) :=
  tendsto_unique (fun n => distLe_congr (h n) (eqv_refl _) (tendsto_lim X hX n)) (tendsto_lim Y hY)

/-- Every real is the limit of its own terms, as constant reals. -/
theorem tendsto_ofRat_seq (x : Real) : Tendsto (fun n => ofRat (x.seq n)) x := fun n k =>
  le_trans (x.reg n k) (add_le_add_left _ (le_add_of_nonneg _ (dyadic_nonneg k)))

end Real

end NumberTheory
