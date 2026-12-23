import Geometry.«45_TheMediatorIsAHopfFibration»

/-!
# 46 — Self-relation has three spatial axes and one parametric axis

(Title from the author's outline, 2026-12-21. "Three" counts the doublings and the generators they adjoin: level 3
has seven imaginary units, and `i, j, ℓ` are the adjoined ones.)

The reconciliation of the two readings of module 44 (the author's reading is closer to (B), with
(A) and (B) to be reconciled from first principles). No axioms.

* **One parametric axis, at every level.** The conjugation (the reversal) fixes exactly the real
  line (`Real.cd_conj_fixed_iff`) and negates exactly the elements of real part `0`
  (`Real.cd_conj_neg_iff`): every element is a real plus an element of the spatial part
  (`Real.cd_split`).
* **Three spatial axes at level 3.** The units `i = e₁`, `j = e₂`, `ℓ = e₄` of the octonions are
  mediators (they square to `−1`) and spatial (negated by the reversal), and pairwise
  anticommute (`Real.oct_three_axes`). (So do others, such as `e₃` with them, `Real.four_axes`; these three are the
  generators.)
  - in `ℍ`, the third axis is forced by the first two: whatever anticommutes with `i` and `j` is a real multiple of
    `k = ij` (`Quat.third_axis_forced`, `Real.oct_k_forced`); the third doubling adjoins `ℓ` *independently*: `ℓ` is not in the old
    ring (`Real.oct_ell_independent`);
  - every two of `i, j, ℓ` lie in an associative copy of `ℍ` (injective maps preserving `1`,
    sums and products: `Real.embIJ`, `Real.embIL`, `Real.embJL`;
    `Real.pairs_in_copies`, `Real.QuatEmbedding.assoc`),
    which is reading (A)'s `1 + 3` axes;
  - the three together are not associative, `(ij)ℓ = −i(jℓ)` (`Real.anti_assoc`), and independence is exactly what
    costs associativity: `(ij)m = i(jm)` iff `m` lies in the old ring (`Real.assoc_ij_iff`). This is reading (B).
  Packaged as `Real.three_axes_reconciled`.
* **Exactly three doublings keep the sum of squares multiplicative** (`Real.exactly_three`, `Real.nsqMul_iff`). Up to level
  3 there are no zero divisors, in the usual form (`Real.no_zero_div`); from level 4 on every level has them
  (`Real.zero_div_up`).
-/

namespace Geometry

open NumberTheory

namespace Quat

open NumberTheory.Quat in
/-- **The third axis of `ℍ` is forced**: whatever anticommutes with `i` and `j` is a real multiple of `k`. -/
theorem third_axis_forced (m : Quat) (hi : Eqv (mul m i) (neg (mul i m))) (hj : Eqv (mul m j) (neg (mul j m))) :
    Eqv m (Geometry.Quat.smul m.d k) := by
  let ρ := Geometry.Quat.env1 m
  have a := NumberTheory.Quat.eqv_of_check ρ (mulE (vq 0) (constE 0 1 0 0))
    ⟨-(Ring.v 1), Ring.v 0, Ring.v 3, -(Ring.v 2)⟩ rfl rfl rfl rfl
  have b := NumberTheory.Quat.eqv_of_check ρ (negE (mulE (constE 0 1 0 0) (vq 0)))
    ⟨Ring.v 1, -(Ring.v 0), Ring.v 3, -(Ring.v 2)⟩ rfl rfl rfl rfl
  have a' := NumberTheory.Quat.eqv_of_check ρ (mulE (vq 0) (constE 0 0 1 0))
    ⟨-(Ring.v 2), -(Ring.v 3), Ring.v 0, Ring.v 1⟩ rfl rfl rfl rfl
  have b' := NumberTheory.Quat.eqv_of_check ρ (negE (mulE (constE 0 0 1 0) (vq 0)))
    ⟨Ring.v 2, -(Ring.v 3), -(Ring.v 0), Ring.v 1⟩ rfl rfl rfl rfl
  have h := eqv_trans (eqv_symm a) (eqv_trans hi b)
  have h' := eqv_trans (eqv_symm a') (eqv_trans hj b')
  have z : ∀ {x : Real}, Real.Eqv (Real.neg x) x → Real.Eqv x Real.zero := fun {x} e =>
    Geometry.Quat.eqv_zero_of_add_self (Real.eqv_trans (Real.add_congr (Real.eqv_refl x) (Real.eqv_symm e)) (Real.add_neg x))
  have z0 : ∀ x : Real, Real.Eqv (Real.mul x Real.zero) Real.zero := Ring.CRing.mul_zero Real.cring
  have za : Real.Eqv m.a Real.zero := z (Real.eqv_symm h.2.1)
  exact ⟨Real.eqv_trans za (Real.eqv_symm (z0 _)), Real.eqv_trans (z h.1) (Real.eqv_symm (z0 _)),
    Real.eqv_trans (z h'.1) (Real.eqv_symm (z0 _)), Real.eqv_symm (Real.mul_one _)⟩

end Quat

namespace Real

open NumberTheory.Real

/-! ## One parametric axis -/

/-- A real at level `n`, on the axis of `1`. -/
def ofRealCD : (n : Nat) → Real → CD Real n
  | 0, r => r
  | n + 1, r => (ofRealCD n r, (cd n).zero)

/-- The real part (the coordinate on the axis of `1`). -/
def re : (n : Nat) → CD Real n → Real
  | 0, x => x
  | n + 1, x => re n x.1

/-- `x + x = 0` gives `x = 0`, at every level. -/
theorem cd_eqv_zero_of_add_self : (n : Nat) → {x : CD Real n} →
    (cd n).eqv ((cd n).add x x) (cd n).zero → (cd n).eqv x (cd n).zero
  | 0, _, h => Quat.eqv_zero_of_add_self h
  | n + 1, _, h => ⟨cd_eqv_zero_of_add_self n h.1, cd_eqv_zero_of_add_self n h.2⟩

/-- `−x = x` exactly when `x = 0`. -/
theorem cd_neg_eqv_self_iff (n : Nat) (x : CD Real n) :
    (cd n).eqv ((cd n).neg x) x ↔ (cd n).eqv x (cd n).zero :=
  ⟨fun h => cd_eqv_zero_of_add_self n
      ((cd n).trans ((cd n).add_congr ((cd n).refl x) ((cd n).symm h)) ((cd n).add_neg x)),
   fun h => (cd n).trans ((cd n).neg_congr h) ((cd n).trans (cd n).neg_zero ((cd n).symm h))⟩

/-- The reversal fixes exactly the parametric (real) axis. -/
theorem cd_conj_fixed_iff : (n : Nat) → (x : CD Real n) →
    ((cd n).eqv ((cd n).conj x) x ↔ (cd n).eqv x (ofRealCD n (re n x)))
  | 0, x => ⟨fun _ => eqv_refl x, fun _ => eqv_refl x⟩
  | n + 1, x =>
    ⟨fun h => ⟨(cd_conj_fixed_iff n x.1).1 h.1, (cd_neg_eqv_self_iff n x.2).1 h.2⟩,
     fun h => ⟨(cd_conj_fixed_iff n x.1).2 h.1, (cd_neg_eqv_self_iff n x.2).2 h.2⟩⟩

/-- The reversal negates exactly the elements of real part `0`: the spatial part. -/
theorem cd_conj_neg_iff : (n : Nat) → (x : CD Real n) →
    ((cd n).eqv ((cd n).conj x) ((cd n).neg x) ↔ Eqv (re n x) zero)
  | 0, x => ⟨fun h => Quat.eqv_zero_of_add_self
        (eqv_trans (add_congr h (eqv_refl x)) (eqv_trans (add_comm _ _) (add_neg x))),
      fun h => eqv_trans h (eqv_trans (eqv_symm (Ring.CRing.neg_zero Real.cring))
        (neg_congr (eqv_symm h)))⟩
  | n + 1, x =>
    ⟨fun h => (cd_conj_neg_iff n x.1).1 h.1,
     fun h => ⟨(cd_conj_neg_iff n x.1).2 h, (cd n).refl _⟩⟩

/-! ## Three spatial axes at level 3 -/

/-- A product of units at level 3, checked by the normalizer. -/
theorem unit_mul_eqv (a b : Nat) (Z : CD Ring.Expr 3)
    (h : checkCD 3 ((exprOps.iter 3).mul (unitE 3 a) (unitE 3 b)) Z = true) :
    (cd 3).eqv ((cd 3).mul (unit 3 a) (unit 3 b)) (evalCD (fun _ => zero) 3 Z) := by
  have h' := eqv_of_checkCD (fun _ => zero) 3 _ _ h
  rw [evalCD_mul] at h'
  exact h'

/-- The unit `a` squares to `−1`. -/
theorem unit_mul_self (a : Nat)
    (h : checkCD 3 ((exprOps.iter 3).mul (unitE 3 a) (unitE 3 a))
      ((exprOps.iter 3).neg (exprOps.iter 3).one) = true) :
    (cd 3).eqv ((cd 3).mul (unit 3 a) (unit 3 a)) ((cd 3).neg (cd 3).one) := by
  have h' := unit_mul_eqv a a _ h
  rw [evalCD_neg, evalCD_one] at h'
  exact h'

/-- The units `a` and `b` anticommute. -/
theorem unit_anticomm (a b : Nat)
    (h : checkCD 3 ((exprOps.iter 3).mul (unitE 3 a) (unitE 3 b))
      ((exprOps.iter 3).neg ((exprOps.iter 3).mul (unitE 3 b) (unitE 3 a))) = true) :
    (cd 3).eqv ((cd 3).mul (unit 3 a) (unit 3 b)) ((cd 3).neg ((cd 3).mul (unit 3 b) (unit 3 a))) := by
  have h' := unit_mul_eqv a b _ h
  rw [evalCD_neg, evalCD_mul] at h'
  exact h'

/-- The unit `a` (for `a ≠ 0`) is spatial: negated by the reversal. -/
theorem unit_conj (a : Nat)
    (h : checkCD 3 ((exprOps.iter 3).conj (unitE 3 a)) ((exprOps.iter 3).neg (unitE 3 a)) = true) :
    (cd 3).eqv ((cd 3).conj (unit 3 a)) ((cd 3).neg (unit 3 a)) := by
  have h' := eqv_of_checkCD (fun _ => zero) 3 _ _ h
  rw [evalCD_conj, evalCD_neg] at h'
  exact h'

/-- `i = e₁`, `j = e₂`, `ℓ = e₄` are mediators, spatial, and pairwise anticommuting. -/
theorem oct_three_axes :
    ((cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 1)) ((cd 3).neg (cd 3).one) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 2) (unit 3 2)) ((cd 3).neg (cd 3).one) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 4) (unit 3 4)) ((cd 3).neg (cd 3).one)) ∧
    ((cd 3).eqv ((cd 3).conj (unit 3 1)) ((cd 3).neg (unit 3 1)) ∧
      (cd 3).eqv ((cd 3).conj (unit 3 2)) ((cd 3).neg (unit 3 2)) ∧
      (cd 3).eqv ((cd 3).conj (unit 3 4)) ((cd 3).neg (unit 3 4))) ∧
    ((cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 2)) ((cd 3).neg ((cd 3).mul (unit 3 2) (unit 3 1))) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 4)) ((cd 3).neg ((cd 3).mul (unit 3 4) (unit 3 1))) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 2) (unit 3 4)) ((cd 3).neg ((cd 3).mul (unit 3 4) (unit 3 2)))) :=
  ⟨⟨unit_mul_self 1 rfl, unit_mul_self 2 rfl, unit_mul_self 4 rfl⟩,
   ⟨unit_conj 1 rfl, unit_conj 2 rfl, unit_conj 4 rfl⟩,
   ⟨unit_anticomm 1 2 rfl, unit_anticomm 1 4 rfl, unit_anticomm 2 4 rfl⟩⟩

/-- In `ℍ` the third axis is forced: `ij = k = e₃`, and `i, j, k` lie in the old ring (level 2,
the first coordinate). -/
theorem oct_k_forced :
    (cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 3) ∧
    (cd 2).IsInl (unit 3 1) ∧ (cd 2).IsInl (unit 3 2) ∧ (cd 2).IsInl (unit 3 3) :=
  ⟨unit_mul_eqv 1 2 (unitE 3 3) rfl, (cd 2).refl _, (cd 2).refl _, (cd 2).refl _⟩

/-- The third doubling adjoins `ℓ = e₄` independently: it is not in the old ring. -/
theorem oct_ell_independent : ¬ (cd 2).IsInl (unit 3 4) :=
  (cd 2).not_isInl_ell (cd_one_not_eqv_zero 2)

/-! ## Every two of `i, j, ℓ` span an associative copy of the quaternions -/

/-- `1, i, j, k ↦ e₀, e₁, e₂, e₃` (the old ring). -/
def embIJ (q : Quat) : CD Real 3 := (((q.a, q.b), (q.c, q.d)), ((zero, zero), (zero, zero)))
/-- `1, i, j, k ↦ e₀, e₁, e₄, e₅` (`i` and `ℓ`). -/
def embIL (q : Quat) : CD Real 3 := (((q.a, q.b), (zero, zero)), ((q.c, q.d), (zero, zero)))
/-- `1, i, j, k ↦ e₀, e₂, e₄, e₆` (`j` and `ℓ`). -/
def embJL (q : Quat) : CD Real 3 := (((q.a, zero), (q.b, zero)), ((q.c, zero), (q.d, zero)))

def embIJE (X : Quad Ring.Expr) : CD Ring.Expr 3 :=
  (((X.a, X.b), (X.c, X.d)), ((Ring.Expr.zero, Ring.Expr.zero), (Ring.Expr.zero, Ring.Expr.zero)))
def embILE (X : Quad Ring.Expr) : CD Ring.Expr 3 :=
  (((X.a, X.b), (Ring.Expr.zero, Ring.Expr.zero)), ((X.c, X.d), (Ring.Expr.zero, Ring.Expr.zero)))
def embJLE (X : Quad Ring.Expr) : CD Ring.Expr 3 :=
  (((X.a, Ring.Expr.zero), (X.b, Ring.Expr.zero)), ((X.c, Ring.Expr.zero), (X.d, Ring.Expr.zero)))

theorem evalCD_embIJE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    evalCD ρ 3 (embIJE X) = embIJ (NumberTheory.Quat.evalQ ρ X) := rfl
theorem evalCD_embILE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    evalCD ρ 3 (embILE X) = embIL (NumberTheory.Quat.evalQ ρ X) := rfl
theorem evalCD_embJLE (ρ : Nat → Real) (X : Quad Ring.Expr) :
    evalCD ρ 3 (embJLE X) = embJL (NumberTheory.Quat.evalQ ρ X) := rfl

theorem embIJ_mul (x y : Quat) :
    (cd 3).eqv (embIJ (NumberTheory.Quat.mul x y)) ((cd 3).mul (embIJ x) (embIJ y)) := by
  have h := eqv_of_checkCD (Quat.env2 x y) 3
    (embIJE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 4)))
    ((exprOps.iter 3).mul (embIJE (NumberTheory.Quat.vq 0)) (embIJE (NumberTheory.Quat.vq 4))) rfl
  rw [evalCD_mul, evalCD_embIJE, evalCD_embIJE, evalCD_embIJE, Quat.evalQ_mulE,
    Quat.evalQ_env2_0, Quat.evalQ_env2_4] at h
  exact h

theorem embIL_mul (x y : Quat) :
    (cd 3).eqv (embIL (NumberTheory.Quat.mul x y)) ((cd 3).mul (embIL x) (embIL y)) := by
  have h := eqv_of_checkCD (Quat.env2 x y) 3
    (embILE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 4)))
    ((exprOps.iter 3).mul (embILE (NumberTheory.Quat.vq 0)) (embILE (NumberTheory.Quat.vq 4))) rfl
  rw [evalCD_mul, evalCD_embILE, evalCD_embILE, evalCD_embILE, Quat.evalQ_mulE,
    Quat.evalQ_env2_0, Quat.evalQ_env2_4] at h
  exact h

theorem embJL_mul (x y : Quat) :
    (cd 3).eqv (embJL (NumberTheory.Quat.mul x y)) ((cd 3).mul (embJL x) (embJL y)) := by
  have h := eqv_of_checkCD (Quat.env2 x y) 3
    (embJLE (NumberTheory.Quat.mulE (NumberTheory.Quat.vq 0) (NumberTheory.Quat.vq 4)))
    ((exprOps.iter 3).mul (embJLE (NumberTheory.Quat.vq 0)) (embJLE (NumberTheory.Quat.vq 4))) rfl
  rw [evalCD_mul, evalCD_embJLE, evalCD_embJLE, evalCD_embJLE, Quat.evalQ_mulE,
    Quat.evalQ_env2_0, Quat.evalQ_env2_4] at h
  exact h

/-- A map from the quaternions to level 3 that respects equality, is injective, and preserves
`1`, sums and products. -/
structure QuatEmbedding (f : Quat → CD Real 3) : Prop where
  congr : ∀ {x y}, NumberTheory.Quat.Eqv x y → (cd 3).eqv (f x) (f y)
  inj : ∀ {x y}, (cd 3).eqv (f x) (f y) → NumberTheory.Quat.Eqv x y
  map_one : (cd 3).eqv (f NumberTheory.Quat.one) (cd 3).one
  map_add : ∀ x y, (cd 3).eqv (f (NumberTheory.Quat.add x y)) ((cd 3).add (f x) (f y))
  map_mul : ∀ x y, (cd 3).eqv (f (NumberTheory.Quat.mul x y)) ((cd 3).mul (f x) (f y))

theorem embIJ_embedding : QuatEmbedding embIJ where
  congr h := ⟨⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, (cd 2).refl _⟩
  inj h := ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2⟩
  map_one := (cd 3).refl _
  map_add _ _ := ⟨(cd 2).refl _, (cd 2).symm ((cd 2).add_zero _)⟩
  map_mul := embIJ_mul

theorem embIL_embedding : QuatEmbedding embIL where
  congr h := ⟨⟨⟨h.1, h.2.1⟩, (cd 1).refl _⟩, ⟨⟨h.2.2.1, h.2.2.2⟩, (cd 1).refl _⟩⟩
  inj h := ⟨h.1.1.1, h.1.1.2, h.2.1.1, h.2.1.2⟩
  map_one := (cd 3).refl _
  map_add _ _ := ⟨⟨(cd 1).refl _, (cd 1).symm ((cd 1).add_zero _)⟩,
    ⟨(cd 1).refl _, (cd 1).symm ((cd 1).add_zero _)⟩⟩
  map_mul := embIL_mul

theorem embJL_embedding : QuatEmbedding embJL where
  congr h := ⟨⟨⟨h.1, eqv_refl _⟩, ⟨h.2.1, eqv_refl _⟩⟩, ⟨⟨h.2.2.1, eqv_refl _⟩, ⟨h.2.2.2, eqv_refl _⟩⟩⟩
  inj h := ⟨h.1.1.1, h.1.2.1, h.2.1.1, h.2.2.1⟩
  map_one := (cd 3).refl _
  map_add _ _ := ⟨⟨⟨eqv_refl _, eqv_symm (add_zero _)⟩, ⟨eqv_refl _, eqv_symm (add_zero _)⟩⟩,
    ⟨⟨eqv_refl _, eqv_symm (add_zero _)⟩, ⟨eqv_refl _, eqv_symm (add_zero _)⟩⟩⟩
  map_mul := embJL_mul

/-- On the image of such a map the product is associative. -/
theorem QuatEmbedding.assoc {f : Quat → CD Real 3} (hf : QuatEmbedding f) (x y z : Quat) :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul (f x) (f y)) (f z))
      ((cd 3).mul (f x) ((cd 3).mul (f y) (f z))) :=
  (cd 3).trans ((cd 3).mul_congr ((cd 3).symm (hf.map_mul x y)) ((cd 3).refl _))
    ((cd 3).trans ((cd 3).symm (hf.map_mul _ z))
      ((cd 3).trans (hf.congr (NumberTheory.Quat.mul_assoc x y z))
        ((cd 3).trans (hf.map_mul x _)
          ((cd 3).mul_congr ((cd 3).refl _) (hf.map_mul y z)))))

/-- The images of `i` and `j` under the three maps: each pair of `i, j, ℓ`, and its product. -/
theorem emb_units :
    ((cd 3).eqv (embIJ NumberTheory.Quat.i) (unit 3 1) ∧ (cd 3).eqv (embIJ NumberTheory.Quat.j) (unit 3 2) ∧
      (cd 3).eqv (embIJ NumberTheory.Quat.k) (unit 3 3)) ∧
    ((cd 3).eqv (embIL NumberTheory.Quat.i) (unit 3 1) ∧ (cd 3).eqv (embIL NumberTheory.Quat.j) (unit 3 4) ∧
      (cd 3).eqv (embIL NumberTheory.Quat.k) (unit 3 5)) ∧
    ((cd 3).eqv (embJL NumberTheory.Quat.i) (unit 3 2) ∧ (cd 3).eqv (embJL NumberTheory.Quat.j) (unit 3 4) ∧
      (cd 3).eqv (embJL NumberTheory.Quat.k) (unit 3 6)) :=
  ⟨⟨(cd 3).refl _, (cd 3).refl _, (cd 3).refl _⟩, ⟨(cd 3).refl _, (cd 3).refl _, (cd 3).refl _⟩,
   ⟨(cd 3).refl _, (cd 3).refl _, (cd 3).refl _⟩⟩

/-! ### Independence of the third axis is non-associativity -/

open Ring in
/-- `(ij)m = i(jm)` exactly when `m` lies in the old ring `ℍ`: independence of the third axis is non-associativity. -/
theorem assoc_ij_iff (m : CD Real 3) :
    (cd 3).eqv ((cd 3).mul ((cd 3).mul (unit 3 1) (unit 3 2)) m)
      ((cd 3).mul (unit 3 1) ((cd 3).mul (unit 3 2) m)) ↔ (cd 2).IsInl m := by
  let ρ := Ring.env Real.cring [m.1.1.1, m.1.1.2, m.1.2.1, m.1.2.2, m.2.1.1, m.2.1.2, m.2.2.1, m.2.2.2]
  have L := eqv_of_checkCD ρ 3
    ((exprOps.iter 3).mul ((exprOps.iter 3).mul (unitE 3 1) (unitE 3 2)) (varsE 3 0))
    (((-(v 3), -(v 2)), (v 1, v 0)), ((-(v 7), v 6), (-(v 5), v 4))) rfl
  have R := eqv_of_checkCD ρ 3
    ((exprOps.iter 3).mul (unitE 3 1) ((exprOps.iter 3).mul (unitE 3 2) (varsE 3 0)))
    (((-(v 3), -(v 2)), (v 1, v 0)), ((v 7, -(v 6)), (v 5, -(v 4)))) rfl
  rw [evalCD_mul, evalCD_mul] at L R
  have z : ∀ {x : Real}, Real.Eqv (Real.neg x) x → Real.Eqv x Real.zero := fun {x} e =>
    Quat.eqv_zero_of_add_self (Real.eqv_trans (Real.add_congr (Real.eqv_refl x) (Real.eqv_symm e)) (Real.add_neg x))
  have nz : ∀ {x : Real}, Real.Eqv x Real.zero → Real.Eqv (Real.neg x) x := fun e =>
    Real.eqv_trans (Real.neg_congr e) (Real.eqv_trans (Ring.CRing.neg_zero Real.cring) (Real.eqv_symm e))
  constructor
  · intro h
    have t := (cd 3).trans ((cd 3).symm L) ((cd 3).trans h R)
    exact ⟨⟨z (Real.eqv_symm t.2.2.2), z t.2.2.1⟩, ⟨z (Real.eqv_symm t.2.1.2), z t.2.1.1⟩⟩
  · intro h
    refine (cd 3).trans L ((cd 3).trans ?_ ((cd 3).symm R))
    exact ⟨(cd 2).refl _, ⟨⟨nz h.2.2, Real.eqv_symm (nz h.2.1)⟩, ⟨nz h.1.2, Real.eqv_symm (nz h.1.1)⟩⟩⟩

/-- **Every two of `i, j, ℓ` lie in the image of an embedding of `ℍ`.** -/
theorem pairs_in_copies :
    (∃ f, QuatEmbedding f ∧ (∃ q, (cd 3).eqv (f q) (unit 3 1)) ∧ ∃ q, (cd 3).eqv (f q) (unit 3 2)) ∧
    (∃ f, QuatEmbedding f ∧ (∃ q, (cd 3).eqv (f q) (unit 3 1)) ∧ ∃ q, (cd 3).eqv (f q) (unit 3 4)) ∧
    (∃ f, QuatEmbedding f ∧ (∃ q, (cd 3).eqv (f q) (unit 3 2)) ∧ ∃ q, (cd 3).eqv (f q) (unit 3 4)) :=
  ⟨⟨_, embIJ_embedding, ⟨_, emb_units.1.1⟩, ⟨_, emb_units.1.2.1⟩⟩,
   ⟨_, embIL_embedding, ⟨_, emb_units.2.1.1⟩, ⟨_, emb_units.2.1.2.1⟩⟩,
   ⟨_, embJL_embedding, ⟨_, emb_units.2.2.1⟩, ⟨_, emb_units.2.2.2.1⟩⟩⟩
/-- `(ij)ℓ = −i(jℓ)`. -/
theorem anti_assoc : (cd 3).eqv ((cd 3).mul ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 4))
    ((cd 3).neg ((cd 3).mul (unit 3 1) ((cd 3).mul (unit 3 2) (unit 3 4)))) :=
  let ⟨a, b, _⟩ := oct_assoc_counterexample
  (cd 3).trans a ((cd 3).trans ((cd 3).symm ((cd 3).neg_neg _)) ((cd 3).neg_congr ((cd 3).symm b)))

/-- **The two readings reconciled.** At level 3 the units `i, j, ℓ` are three mediators,
spatial, pairwise anticommuting; in the quaternions the third axis is forced (`ij = k` in the old
ring), while the third doubling adjoins `ℓ` independently (not in the old ring); every two of
`i, j, ℓ` lie in an associative copy of the quaternions; and the three together are not
associative. -/
theorem three_axes_reconciled :
    -- mediators, spatial, pairwise anticommuting
    ((cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 1)) ((cd 3).neg (cd 3).one) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 2) (unit 3 2)) ((cd 3).neg (cd 3).one) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 4) (unit 3 4)) ((cd 3).neg (cd 3).one)) ∧
    ((cd 3).eqv ((cd 3).conj (unit 3 1)) ((cd 3).neg (unit 3 1)) ∧
      (cd 3).eqv ((cd 3).conj (unit 3 2)) ((cd 3).neg (unit 3 2)) ∧
      (cd 3).eqv ((cd 3).conj (unit 3 4)) ((cd 3).neg (unit 3 4))) ∧
    ((cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 2)) ((cd 3).neg ((cd 3).mul (unit 3 2) (unit 3 1))) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 4)) ((cd 3).neg ((cd 3).mul (unit 3 4) (unit 3 1))) ∧
      (cd 3).eqv ((cd 3).mul (unit 3 2) (unit 3 4)) ((cd 3).neg ((cd 3).mul (unit 3 4) (unit 3 2)))) ∧
    -- the third axis of `ℍ` is forced, the third generator of `𝕆` is independent
    ((cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 3) ∧ (cd 2).IsInl (unit 3 3) ∧
      ¬ (cd 2).IsInl (unit 3 4)) ∧
    -- every pair lies in an associative copy of `ℍ`
    ((∃ f, QuatEmbedding f ∧ (∃ q, (cd 3).eqv (f q) (unit 3 1)) ∧ ∃ q, (cd 3).eqv (f q) (unit 3 2)) ∧
      (∃ f, QuatEmbedding f ∧ (∃ q, (cd 3).eqv (f q) (unit 3 1)) ∧ ∃ q, (cd 3).eqv (f q) (unit 3 4)) ∧
      (∃ f, QuatEmbedding f ∧ (∃ q, (cd 3).eqv (f q) (unit 3 2)) ∧ ∃ q, (cd 3).eqv (f q) (unit 3 4))) ∧
    -- the triple is not associative: `(ij)ℓ = −i(jℓ)`, and the two sides differ
    (cd 3).eqv ((cd 3).mul ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 4))
      ((cd 3).neg ((cd 3).mul (unit 3 1) ((cd 3).mul (unit 3 2) (unit 3 4)))) ∧
    ¬ (cd 3).eqv ((cd 3).mul ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 4))
      ((cd 3).mul (unit 3 1) ((cd 3).mul (unit 3 2) (unit 3 4))) :=
  let ⟨h1, h2, h3⟩ := oct_assoc_counterexample
  ⟨oct_three_axes.1, oct_three_axes.2.1, oct_three_axes.2.2,
   ⟨oct_k_forced.1, oct_k_forced.2.2.2, oct_ell_independent⟩,
   pairs_in_copies, anti_assoc,
   fun h => h3 ((cd 3).trans ((cd 3).symm h1) ((cd 3).trans h h2))⟩


/-- `e₃` has all the properties of `oct_three_axes` together with the three generators, so those properties alone do not
single out three. -/
theorem four_axes :
    (cd 3).eqv ((cd 3).mul (unit 3 3) (unit 3 3)) ((cd 3).neg (cd 3).one) ∧
    (cd 3).eqv ((cd 3).conj (unit 3 3)) ((cd 3).neg (unit 3 3)) ∧
    (cd 3).eqv ((cd 3).mul (unit 3 1) (unit 3 3)) ((cd 3).neg ((cd 3).mul (unit 3 3) (unit 3 1))) ∧
    (cd 3).eqv ((cd 3).mul (unit 3 2) (unit 3 3)) ((cd 3).neg ((cd 3).mul (unit 3 3) (unit 3 2))) ∧
    (cd 3).eqv ((cd 3).mul (unit 3 4) (unit 3 3)) ((cd 3).neg ((cd 3).mul (unit 3 3) (unit 3 4))) :=
  ⟨unit_mul_self 3 rfl, unit_conj 3 rfl, unit_anticomm 1 3 rfl, unit_anticomm 2 3 rfl, unit_anticomm 4 3 rfl⟩

/-- The conjugation and the sum of squares of module 45 are the tower's at level 2. -/
theorem toQuat_conj (x : CD Real 2) : toQuat ((cd 2).conj x) = Quat.conj (toQuat x) := rfl

theorem nsq_toQuat (x : CD Real 2) : Real.Eqv (nsq 2 x) (Quat.nsq (toQuat x)) :=
  Real.eqv_symm (Real.add_assoc _ _ _)

/-- The spatial part. -/
def im : (n : Nat) → CD Real n → CD Real n
  | 0, _ => zero
  | n+1, x => (im n x.1, x.2)

/-- **Every element is a real plus a spatial element.** -/
theorem cd_split : (n : Nat) → (x : CD Real n) →
    (cd n).eqv x ((cd n).add (ofRealCD n (re n x)) (im n x)) ∧ Eqv (re n (im n x)) zero
  | 0, x => ⟨eqv_symm (add_zero x), eqv_refl _⟩
  | n+1, x => ⟨⟨(cd_split n x.1).1, (cd n).symm ((cd n).zero_add _)⟩, (cd_split n x.1).2⟩

/-- `i ℓ` at level 2. -/
def il : CD Real 2 := ((Real.zero, Real.zero), (Real.zero, Real.one))

/-- `ℓ` is not the only new root of `−1` outside the old ring: at level 2, `iℓ` is another. -/
theorem not_one_unit :
    (cd 2).eqv ((cd 2).mul il il) ((cd 2).neg (cd 2).one) ∧
    (cd 2).eqv ((cd 2).conj il) ((cd 2).neg il) ∧ ¬ (cd 1).IsInl il ∧
    ¬ (cd 2).eqv il (cd 1).ell ∧ ¬ (cd 2).eqv il ((cd 2).neg (cd 1).ell) := by
  have h := eqv_of_checkCD (fun _ => Real.zero) 2
    ((exprOps.iter 2).mul (unitE 2 3) (unitE 2 3)) ((exprOps.iter 2).neg (exprOps.iter 2).one) rfl
  have h2 := eqv_of_checkCD (fun _ => Real.zero) 2
    ((exprOps.iter 2).conj (unitE 2 3)) ((exprOps.iter 2).neg (unitE 2 3)) rfl
  rw [evalCD_mul, evalCD_neg, evalCD_one] at h
  rw [evalCD_conj, evalCD_neg] at h2
  exact ⟨h, h2, fun h => Real.zero_ne_one (Real.eqv_symm h.2),
    fun h => Real.zero_ne_one (Real.eqv_symm h.2.2),
    fun h => Real.zero_ne_one (Real.eqv_symm (Real.eqv_trans h.2.2 (Ring.CRing.neg_zero Real.cring)))⟩

/-! ## Exactly three: the floor and the cap -/

/-- The sum of squares is multiplicative at level `n`. -/
def NsqMul (n : Nat) : Prop :=
  ∀ x y : CD Real n, Eqv (nsq n ((cd n).mul x y)) (mul (nsq n x) (nsq n y))

theorem nsqMul_def (n : Nat) :
    NsqMul n = ∀ x y : CD Real n, Eqv (nsq n ((cd n).mul x y)) (mul (nsq n x) (nsq n y)) := rfl

/-- The old level sits in the new with the same sum of squares. -/
theorem nsq_inl (n : Nat) (a : CD Real n) : Eqv (nsq (n + 1) ((cd n).inl a)) (nsq n a) :=
  eqv_trans (add_congr (eqv_refl _) (nsq_zero n)) (add_zero _)

/-- If the sum of squares is multiplicative at a level, it is at the level below. -/
theorem nsqMul_of_succ {n : Nat} (h : NsqMul (n + 1)) : NsqMul n := fun a b =>
  eqv_trans (eqv_symm (nsq_inl n _))
    (eqv_trans (nsq_congr (n + 1) ((cd n).double.symm ((cd n).inl_mul a b)))
      (eqv_trans (h _ _) (mul_congr (nsq_inl n a) (nsq_inl n b))))

theorem nsqMul_down : (d n : Nat) → NsqMul (n + d) → NsqMul n
  | 0, _, h => h
  | d + 1, n, h => nsqMul_down d n (nsqMul_of_succ h)

/-- **The cap**: the sum of squares is multiplicative exactly at levels `0, 1, 2, 3`. -/
theorem nsqMul_iff (n : Nat) : NsqMul n ↔ n ≤ 3 := by
  constructor
  · intro h
    cases Nat.lt_or_ge n 4 with
    | inl hn => exact Nat.le_of_lt_succ hn
    | inr hn =>
      obtain ⟨d, hd⟩ := Nat.le.dest hn
      rw [← hd] at h
      exact absurd (nsqMul_down d 4 h) sed_not_nsq_mul
  · intro hn
    obtain ⟨d, hd⟩ := Nat.le.dest hn
    have h3 : NsqMul (n + d) := by rw [hd]; exact oct_nsq_mul
    exact nsqMul_down d n h3

/-- **Exactly three doublings.** At the floor (the reals) the ambient negation `−1` has no square root;
each doubling above it adjoins a new unit outside the old level whose square is that negation;
and the sum of squares stays multiplicative exactly for the first three doublings. -/
theorem exactly_three :
    (∀ x : Real, ¬ (cd 0).eqv ((cd 0).mul x x) ((cd 0).neg (cd 0).one)) ∧
    (∀ n, (cd (n + 1)).eqv ((cd (n + 1)).mul (cd n).ell (cd n).ell) ((cd (n + 1)).neg (cd (n + 1)).one) ∧
      ¬ (cd n).IsInl (cd n).ell) ∧
    (∀ n, NsqMul n ↔ n ≤ 3) :=
  ⟨cd_zero_no_sqrt_neg_one,
   fun n => ⟨cd_ell_mul_ell n, (cd n).not_isInl_ell (cd_one_not_eqv_zero n)⟩,
   nsqMul_iff⟩

/-! ## Zero divisors: none up to level 3, some at every level from 4 -/

theorem nsq_nonneg : (n : Nat) → (x : CD Real n) → Real.NonNeg (nsq n x)
  | 0, x => Real.nonNeg_mul_self x
  | n+1, x => Real.nonNeg_add (nsq_nonneg n x.1) (nsq_nonneg n x.2)

/-- If the sum of squares is not positive, the element is `0`. -/
theorem not_pos_nsq : (n : Nat) → (x : CD Real n) → ¬ Real.Pos (nsq n x) → (cd n).eqv x (cd n).zero
  | 0, x, h => Real.eqv_of_not_apart fun ha => h (Real.pos_mul_self_of_apart_zero ha)
  | n+1, x, h => ⟨not_pos_nsq n x.1 fun p => h (Real.pos_add_nonneg p (nsq_nonneg n x.2)),
      not_pos_nsq n x.2 fun p => h (Real.pos_congr (Real.add_comm _ _) (Real.pos_add_nonneg p (nsq_nonneg n x.1)))⟩

/-- **No zero divisors up to level 3**: if `x y = 0` and `x` is not `0`, then `y = 0`. -/
theorem no_zero_div {n} (hn : n ≤ 3) {x y : CD Real n} (h : (cd n).eqv ((cd n).mul x y) (cd n).zero)
    (hx : ¬ (cd n).eqv x (cd n).zero) : (cd n).eqv y (cd n).zero :=
  not_pos_nsq n y fun py => hx (not_pos_nsq n x fun px =>
    Real.not_pos_zero (Real.pos_congr (Real.eqv_trans (Real.eqv_symm ((nsqMul_iff n).2 hn x y))
      (Real.eqv_trans (nsq_congr n h) (nsq_zero n))) (Real.pos_mul px py)))

/-- **Every level from 4 on has zero divisors.** -/
theorem zero_div_up : (d : Nat) → ∃ x y : CD Real (4+d),
    (cd (4+d)).eqv ((cd (4+d)).mul x y) (cd (4+d)).zero ∧ Real.Pos (nsq (4+d) x) ∧ Real.Pos (nsq (4+d) y)
  | 0 => ⟨_, _, sed_zero_divisor⟩
  | d+1 => let ⟨x, y, h, px, py⟩ := zero_div_up d
    ⟨(cd (4+d)).inl x, (cd (4+d)).inl y,
      (cd (4+d)).double.trans ((cd (4+d)).inl_mul x y) ⟨h, (cd (4+d)).refl _⟩,
      Real.pos_congr (Real.eqv_symm (nsq_inl _ x)) px, Real.pos_congr (Real.eqv_symm (nsq_inl _ y)) py⟩

/-! ### Square roots of `−1` and mediators of negation -/

/-- In the octonions multiplying by a square root of `−1` twice is negation, by left alternativity. -/
theorem oct_root_mediates {m : CD Real 3} (h : (cd 3).eqv ((cd 3).mul m m) ((cd 3).neg (cd 3).one)) (y : CD Real 3) :
    (cd 3).eqv ((cd 3).mul m ((cd 3).mul m y)) ((cd 3).neg y) :=
  (cd 3).trans ((cd 3).symm (oct_left_alt m y)) ((cd 3).trans ((cd 3).mul_congr h ((cd 3).refl y))
    ((cd 3).trans ((cd 3).neg_mul_left _ _) ((cd 3).neg_congr ((cd 3).one_mul y))))

/-- `r (e₁ + e₁₀)` as an expression. -/
def rootE : CD Ring.Expr 4 := smulE 4 (Ring.v 0) ((exprOps.iter 4).add (unitE 4 1) (unitE 4 10))
/-- `e₄ − e₁₅` as an expression. -/
def sedYE : CD Ring.Expr 4 := (exprOps.iter 4).add (unitE 4 4) ((exprOps.iter 4).neg (unitE 4 15))
/-- **At level 4 a square root of `−1` need not mediate negation**: some `m` has `m² = −1` but not `m (m y) = −y` for all `y`. -/
theorem sed_root_not_mediator : ∃ m y : CD Real 4, (cd 4).eqv ((cd 4).mul m m) ((cd 4).neg (cd 4).one) ∧
    ¬ (cd 4).eqv ((cd 4).mul m ((cd 4).mul m y)) ((cd 4).neg y) := by
  obtain ⟨r, hr⟩ := Quat.exists_inv_sqrt (pos_add pos_one pos_one)
  let ρ := Ring.env Real.cring [r]
  have a := eqv_of_checkCD ρ 4 ((exprOps.iter 4).mul rootE rootE)
    (smulE 4 (Ring.Expr.mul (Ring.Expr.mul (Ring.v 0) (Ring.v 0)) (Ring.Expr.add .one .one)) ((exprOps.iter 4).neg (exprOps.iter 4).one)) rfl
  have b := eqv_of_checkCD ρ 4 ((exprOps.iter 4).mul rootE ((exprOps.iter 4).mul rootE sedYE)) (exprOps.iter 4).zero rfl
  rw [evalCD_mul] at a
  rw [evalCD_mul, evalCD_mul, evalCD_zero] at b
  refine ⟨evalCD ρ 4 rootE, evalCD ρ 4 sedYE, (cd 4).trans a ?_, fun h => ?_⟩
  · have s : (cd 4).eqv (smul 4 (mul (mul r r) (add one one)) ((cd 4).neg (cd 4).one)) (smul 4 one ((cd 4).neg (cd 4).one)) :=
      smul_congr 4 hr ((cd 4).refl _)
    exact (cd 4).trans s (one_smul 4 _)
  · have t := ((cd 4).trans ((cd 4).symm b) h).1.2.1.1
    have e := Ring.eqv_of_check Real.cring ρ (Ring.Expr.neg sedYE.1.2.1.1) (Ring.Expr.neg .one) rfl
    have q := eqv_trans t e
    exact one_not_eqv_neg_one (eqv_trans (eqv_trans (eqv_symm (Ring.CRing.neg_neg Real.cring one)) (eqv_trans (neg_congr (eqv_symm q)) (Ring.CRing.neg_zero Real.cring))) q)

/-! ### The three pairs are parts of the lattice of doublings (43) -/

/-- choices of two doublings among the first three -/
def choiceIJ : Nat → Bool | 0 => true | 1 => true | _ + 2 => false
def choiceIL : Nat → Bool | 0 => true | 1 => false | 2 => true | _ + 3 => false
def choiceJL : Nat → Bool | 0 => false | 1 => true | 2 => true | _ + 3 => false

/-- **The three explicit maps reach exactly the three parts that make two of the three doublings.** -/
theorem embIJ_part (y : CD Real 3) : star.Part choiceIJ 3 y ↔ ∃ q, (cd 3).eqv (embIJ q) y :=
  ⟨fun p => ⟨⟨y.1.1.1, y.1.1.2, y.1.2.1, y.1.2.2⟩, (cd 2).refl _, (cd 2).symm (p.2.2 rfl)⟩,
   fun ⟨_, e⟩ => (star.part_isSub choiceIJ 3).congr e
    ⟨⟨⟨trivial, trivial, fun h => Bool.noConfusion h⟩, ⟨trivial, trivial, fun h => Bool.noConfusion h⟩, fun h => Bool.noConfusion h⟩,
     (star.part_isSub choiceIJ 2).zero, fun _ => (cd 2).refl _⟩⟩

theorem embIL_part (y : CD Real 3) : star.Part choiceIL 3 y ↔ ∃ q, (cd 3).eqv (embIL q) y :=
  ⟨fun p => ⟨⟨y.1.1.1, y.1.1.2, y.2.1.1, y.2.1.2⟩, ⟨(cd 1).refl _, (cd 1).symm (p.1.2.2 rfl)⟩, ⟨(cd 1).refl _, (cd 1).symm (p.2.1.2.2 rfl)⟩⟩,
   fun ⟨_, e⟩ => (star.part_isSub choiceIL 3).congr e
    ⟨⟨⟨trivial, trivial, fun h => Bool.noConfusion h⟩, (star.part_isSub choiceIL 1).zero, fun _ => (cd 1).refl _⟩,
     ⟨⟨trivial, trivial, fun h => Bool.noConfusion h⟩, (star.part_isSub choiceIL 1).zero, fun _ => (cd 1).refl _⟩, fun h => Bool.noConfusion h⟩⟩

theorem embJL_part (y : CD Real 3) : star.Part choiceJL 3 y ↔ ∃ q, (cd 3).eqv (embJL q) y :=
  ⟨fun p => ⟨⟨y.1.1.1, y.1.2.1, y.2.1.1, y.2.2.1⟩,
      ⟨⟨eqv_refl _, eqv_symm (p.1.1.2.2 rfl)⟩, ⟨eqv_refl _, eqv_symm (p.1.2.1.2.2 rfl)⟩⟩,
      ⟨⟨eqv_refl _, eqv_symm (p.2.1.1.2.2 rfl)⟩, ⟨eqv_refl _, eqv_symm (p.2.1.2.1.2.2 rfl)⟩⟩⟩,
   fun ⟨_, e⟩ => (star.part_isSub choiceJL 3).congr e
    ⟨⟨⟨trivial, trivial, fun _ => eqv_refl _⟩, ⟨trivial, trivial, fun _ => eqv_refl _⟩, fun h => Bool.noConfusion h⟩,
     ⟨⟨trivial, trivial, fun _ => eqv_refl _⟩, ⟨trivial, trivial, fun _ => eqv_refl _⟩, fun h => Bool.noConfusion h⟩, fun h => Bool.noConfusion h⟩⟩

/-- The units of the first three doublings are `i = e₁`, `j = e₂`, `ℓ = e₄`. -/
theorem gen_units : (cd 3).eqv (star.gen 0 3) (unit 3 1) ∧ (cd 3).eqv (star.gen 1 3) (unit 3 2) ∧ (cd 3).eqv (star.gen 2 3) (unit 3 4) :=
  ⟨(cd 3).refl _, (cd 3).refl _, (cd 3).refl _⟩

/-- The explicit maps also preserve conjugation -/
theorem emb_conj (q : Quat) : (cd 3).eqv (embIJ (Geometry.Quat.conj q)) ((cd 3).conj (embIJ q)) ∧
    (cd 3).eqv (embIL (Geometry.Quat.conj q)) ((cd 3).conj (embIL q)) ∧ (cd 3).eqv (embJL (Geometry.Quat.conj q)) ((cd 3).conj (embJL q)) :=
  have z : Eqv zero (neg zero) := eqv_symm (star.neg_zero)
  have r := fun x : Real => eqv_refl x
  ⟨⟨⟨⟨r _, r _⟩, r _, r _⟩, ⟨z, z⟩, z, z⟩, ⟨⟨⟨r _, r _⟩, z, z⟩, ⟨r _, r _⟩, z, z⟩, ⟨⟨⟨r _, z⟩, r _, z⟩, ⟨r _, z⟩, r _, z⟩⟩

end Real

end Geometry
