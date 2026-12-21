import Geometry.«45_TheMediatorIsAHopfFibration»

/-!
# 46 — Self-relation has three spatial axes and one parametric axis

(Title from the author's outline, 2026-12-21. The statement "exactly three" is not yet made; see
`CLAIMS.md`.)

The reconciliation of the two readings of module 44 (the author's reading is closer to (B), with
(A) and (B) to be reconciled from first principles). No axioms.

* **One parametric axis, at every level.** The conjugation (the reversal) fixes exactly the real
  line (`Real.cd_conj_fixed_iff`) and negates exactly the elements of real part `0`
  (`Real.cd_conj_neg_iff`): every level splits into one parametric axis and the spatial part.
* **Three spatial axes at level 3.** The units `i = e₁`, `j = e₂`, `ℓ = e₄` of the octonions are
  mediators (they square to `−1`) and spatial (negated by the reversal), and pairwise
  anticommute (`Real.oct_three_axes`). They differ in one respect only:
  - in `ℍ`, the third axis is forced by the first two: `ij = k = e₃` lies in the old ring
    (`Real.oct_k_forced`); the third doubling adjoins `ℓ` *independently*: `ℓ` is not in the old
    ring (`Real.oct_ell_independent`);
  - every two of `i, j, ℓ` lie in an associative copy of `ℍ` (injective maps preserving `1`,
    sums and products: `Real.embIJ`, `Real.embIL`, `Real.embJL`; `Real.assoc_on_embIJ`, …),
    which is reading (A)'s `1 + 3` axes;
  - the three together are not associative, `(ij)ℓ = −i(jℓ)` (module 44): independence of the
    third axis costs associativity, which is reading (B).
  Packaged as `Real.three_axes_reconciled`.
-/

namespace Geometry

open NumberTheory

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
    (QuatEmbedding embIJ ∧ QuatEmbedding embIL ∧ QuatEmbedding embJL) ∧
    -- the triple is not associative
    ¬ (cd 3).eqv ((cd 3).mul ((cd 3).mul (unit 3 1) (unit 3 2)) (unit 3 4))
      ((cd 3).mul (unit 3 1) ((cd 3).mul (unit 3 2) (unit 3 4))) :=
  let ⟨h1, h2, h3⟩ := oct_assoc_counterexample
  ⟨oct_three_axes.1, oct_three_axes.2.1, oct_three_axes.2.2,
   ⟨oct_k_forced.1, oct_k_forced.2.2.2, oct_ell_independent⟩,
   ⟨embIJ_embedding, embIL_embedding, embJL_embedding⟩,
   fun h => h3 ((cd 3).trans ((cd 3).symm h1) ((cd 3).trans h h2))⟩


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

/-- **Exactly three.** At the floor (the reals) the ambient negation `−1` has no square root;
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

end Real

end Geometry
