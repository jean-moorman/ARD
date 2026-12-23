import Geometry.«09_TheAmbientIsLocallyAndGloballyExtendedToPoints»
import Geometry.«50_TheWholeTurnsAreTheOnlyReturns»

/-!
# 51 — Gluing the carries of self-relation is a line

(Title from the author's outline. Reading approved by the author 2026-12-22: the line recovers the
classical definition, Mathlib's `line[ℝ, p, q] = affineSpan ℝ {p, q}`.)

Over the reals (module 33), up to relations. No axioms.

* **Real vector spaces** (`RVec`, Mathlib's `Module ℝ V` up to relations) and **affine
  subspaces** (`IsAffineSubspace`, Mathlib's `AffineSubspace`: closed under
  `c (p₁ −ᵥ p₂) +ᵥ p₃`).
* **The line through `p` and `q`** is `{t (q −ᵥ p) +ᵥ p}` (`line`): it contains `p` and `q`
  (`line_left`, `line_right`), is an affine subspace (`line_isAffine`), and lies in every
  affine subspace containing `p` and `q` (`line_minimal`). So it **is the affine span of
  `{p, q}`** (`line_iff_span`). (If `q` is `p`, it is that one point, `line_degenerate`.)
* **Gluing the carries**: the line is the least affine subspace containing every carry of `p`
  (`line_iff_carries`). It is closed under carrying by its step `q −ᵥ p`, forward and
  backward (`line_carry_forward`, `line_carry_back`); the forward carries of `p` are the points
  `n (q −ᵥ p) +ᵥ p` (`carryPt_eqv`), and every integer multiple lies on the line
  (`line_intR`).
* **The real line itself**: `ℝ` is a real vector space and an affine space over itself, and the
  line through `0` and `1` is all of it (`Real.line_zero_one`).
-/

namespace Geometry

open NumberTheory

universe u v

namespace AddGrp

variable {V : Type u} (G : AddGrp V)

/-- `x = x + x` only for `x = 0`. -/
theorem eqv_zero_of_eqv_add_self {x : V} (h : G.eqv x (G.add x x)) : G.eqv x G.zero :=
  G.symm (G.trans (G.symm (G.neg_add x)) (G.trans (G.add_congr (G.refl _) h)
    (G.trans (G.symm (G.add_assoc _ _ _)) (G.trans (G.add_congr (G.neg_add x) (G.refl x)) (G.zero_add x)))))

/-- An additive inverse is the negation. -/
theorem neg_unique {a b : V} (h : G.eqv (G.add a b) G.zero) : G.eqv b (G.neg a) :=
  G.trans (G.symm (G.zero_add b)) (G.trans (G.add_congr (G.symm (G.neg_add a)) (G.refl b))
    (G.trans (G.add_assoc _ _ _) (G.trans (G.add_congr (G.refl _) h) (G.add_zero _))))

end AddGrp

/-- **A real vector space** up to a relation: a commutative group with a scalar action of the
reals (Mathlib's `Module ℝ V`). -/
structure RVec {V : Type u} (G : AddGrp V) where
  smul : Real → V → V
  add_comm : ∀ v w, G.eqv (G.add v w) (G.add w v)
  smul_congr : ∀ {a b v w}, Real.Eqv a b → G.eqv v w → G.eqv (smul a v) (smul b w)
  one_smul : ∀ v, G.eqv (smul Real.one v) v
  mul_smul : ∀ a b v, G.eqv (smul (Real.mul a b) v) (smul a (smul b v))
  smul_add : ∀ a v w, G.eqv (smul a (G.add v w)) (G.add (smul a v) (smul a w))
  add_smul : ∀ a b v, G.eqv (smul (Real.add a b) v) (G.add (smul a v) (smul b v))

namespace RVec

variable {V : Type u} {G : AddGrp V} (M : RVec G)

theorem zero_smul (v : V) : G.eqv (M.smul Real.zero v) G.zero :=
  G.eqv_zero_of_eqv_add_self (G.trans (M.smul_congr (Real.eqv_symm (Real.add_zero Real.zero)) (G.refl v))
    (M.add_smul _ _ v))

theorem neg_smul (a : Real) (v : V) : G.eqv (M.smul (Real.neg a) v) (G.neg (M.smul a v)) :=
  G.neg_unique (G.trans (G.symm (M.add_smul _ _ v))
    (G.trans (M.smul_congr (Real.add_neg a) (G.refl v)) (M.zero_smul v)))

theorem sub_smul (a b : Real) (v : V) :
    G.eqv (M.smul (Real.add a (Real.neg b)) v) (G.add (M.smul a v) (G.neg (M.smul b v))) :=
  G.trans (M.add_smul _ _ v) (G.add_congr (G.refl _) (M.neg_smul b v))

variable {P : Type v} (T : Torsor G P)

/-- `(a +ᵥ p) −ᵥ (b +ᵥ p) = a − b`. -/
theorem vsub_vadd_vadd (a b : V) (p : P) :
    G.eqv (T.vsub (T.vadd a p) (T.vadd b p)) (G.add a (G.neg b)) :=
  G.symm ((T.vadd_eqv_iff _ _ _).1 (T.ptrans (T.psymm (T.add_vadd _ _ p))
    (T.vadd_congr (G.trans (G.add_assoc _ _ _) (G.trans (G.add_congr (G.refl a) (G.neg_add b))
      (G.add_zero a))) (T.prefl p))))

/-- **The line through `p` and `q`**: the points `t (q −ᵥ p) +ᵥ p`. -/
def line (p q : P) (x : P) : Prop := ∃ t : Real, T.peqv x (T.vadd (M.smul t (T.vsub q p)) p)

theorem line_def (p q x : P) :
    M.line T p q x = ∃ t : Real, T.peqv x (T.vadd (M.smul t (T.vsub q p)) p) := rfl

/-- **An affine subspace**: respects equality and is closed under `c (p₁ −ᵥ p₂) +ᵥ p₃`
(Mathlib's `AffineSubspace`). -/
structure IsAffineSubspace (S : P → Prop) : Prop where
  congr : ∀ {x y}, T.peqv x y → S x → S y
  mem : ∀ (c : Real) {p₁ p₂ p₃}, S p₁ → S p₂ → S p₃ → S (T.vadd (M.smul c (T.vsub p₁ p₂)) p₃)

theorem line_left (p q : P) : M.line T p q p :=
  ⟨Real.zero, T.psymm (T.ptrans (T.vadd_congr (M.zero_smul _) (T.prefl p)) (T.zero_vadd p))⟩

theorem line_right (p q : P) : M.line T p q q :=
  ⟨Real.one, T.psymm (T.ptrans (T.vadd_congr (M.one_smul _) (T.prefl p)) (T.vsub_vadd q p))⟩

/-- **The line is an affine subspace.** -/
theorem line_isAffine (p q : P) : M.IsAffineSubspace T (M.line T p q) where
  congr h := fun ⟨t, ht⟩ => ⟨t, T.ptrans (T.psymm h) ht⟩
  mem c := by
    intro x₁ x₂ x₃ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ ⟨t₃, h₃⟩
    let u := T.vsub q p
    refine ⟨Real.add (Real.mul c (Real.add t₁ (Real.neg t₂))) t₃, ?_⟩
    -- `x₁ −ᵥ x₂ = (t₁ − t₂) u`
    have hd : G.eqv (T.vsub x₁ x₂) (M.smul (Real.add t₁ (Real.neg t₂)) u) :=
      G.trans (T.vsub_congr h₁ h₂) (G.trans (RVec.vsub_vadd_vadd T _ _ p) (G.symm (M.sub_smul _ _ u)))
    exact T.ptrans (T.vadd_congr (M.smul_congr (Real.eqv_refl c) hd) h₃)
      (T.ptrans (T.psymm (T.add_vadd _ _ p)) (T.vadd_congr
        (G.trans (G.add_congr (G.symm (M.mul_smul _ _ u)) (G.refl _)) (G.symm (M.add_smul _ _ u)))
        (T.prefl p)))

/-- **The line lies in every affine subspace containing `p` and `q`.** -/
theorem line_minimal {S : P → Prop} (hS : M.IsAffineSubspace T S) {p q : P} (hp : S p) (hq : S q)
    {x : P} (hx : M.line T p q x) : S x :=
  let ⟨t, ht⟩ := hx
  hS.congr (T.psymm ht) (hS.mem t hq hp hp)

/-- **The line is the affine span of `{p, q}`**: a point is on it exactly when it lies in every
affine subspace containing `p` and `q` (Mathlib's `line[ℝ, p, q]`). -/
theorem line_iff_span (p q x : P) :
    M.line T p q x ↔ ∀ S, M.IsAffineSubspace T S → S p → S q → S x :=
  ⟨fun hx _ hS hp hq => M.line_minimal T hS hp hq hx,
   fun h => h _ (M.line_isAffine T p q) (M.line_left T p q) (M.line_right T p q)⟩

/-- **Carrying forward** by the step `q −ᵥ p` stays on the line. -/
theorem line_carry_forward {p q x : P} (hx : M.line T p q x) : M.line T p q (T.vadd (T.vsub q p) x) :=
  (M.line_isAffine T p q).congr (T.vadd_congr (M.one_smul _) (T.prefl x))
    ((M.line_isAffine T p q).mem Real.one (M.line_right T p q) (M.line_left T p q) hx)

/-- **Carrying backward** by the step `p −ᵥ q` stays on the line. -/
theorem line_carry_back {p q x : P} (hx : M.line T p q x) : M.line T p q (T.vadd (T.vsub p q) x) :=
  (M.line_isAffine T p q).congr (T.vadd_congr (M.one_smul _) (T.prefl x))
    ((M.line_isAffine T p q).mem Real.one (M.line_left T p q) (M.line_right T p q) hx)

/-- The forward carries of `p` by the step `q −ᵥ p`. -/
def carryPt (p q : P) : Nat → P
  | 0 => p
  | n + 1 => T.vadd (T.vsub q p) (carryPt p q n)

/-- The `n`-th carry is the point `n (q −ᵥ p) +ᵥ p`. -/
theorem carryPt_eqv (p q : P) : (n : Nat) →
    T.peqv (carryPt T p q n) (T.vadd (M.smul (Real.natR n) (T.vsub q p)) p)
  | 0 => T.psymm (T.ptrans (T.vadd_congr (G.trans (M.smul_congr Real.natR_zero (G.refl _)) (M.zero_smul _))
      (T.prefl p)) (T.zero_vadd p))
  | n + 1 =>
    T.ptrans (T.vadd_congr (G.refl _) (carryPt_eqv p q n))
      (T.ptrans (T.psymm (T.add_vadd _ _ p)) (T.vadd_congr
        (G.trans (G.add_congr (G.symm (M.one_smul _)) (G.refl _))
          (G.trans (G.symm (M.add_smul _ _ _)) (M.smul_congr
            (Real.eqv_trans (Real.add_comm _ _) (Real.eqv_symm (Real.natR_succ n))) (G.refl _))))
        (T.prefl p)))

theorem carryPt_line (p q : P) (n : Nat) : M.line T p q (carryPt T p q n) := ⟨_, carryPt_eqv M T p q n⟩

/-- Every integer multiple of the step lies on the line. -/
theorem line_intR (p q : P) (k : Distinction.Weight) :
    M.line T p q (T.vadd (M.smul (Circle.intR k) (T.vsub q p)) p) := ⟨_, T.prefl _⟩

/-- **Gluing the carries is the line**: the line is the least affine subspace containing every carry of `p`. -/
theorem line_iff_carries (p q x : P) :
    M.line T p q x ↔ ∀ S, M.IsAffineSubspace T S → (∀ n, S (carryPt T p q n)) → S x :=
  ⟨fun hx _ hS h => M.line_minimal T hS (h 0) (hS.congr (T.vsub_vadd q p) (h 1)) hx,
   fun h => h _ (M.line_isAffine T p q) (M.carryPt_line T p q)⟩

/-- When `q` is `p`, the line is the single point `p`. -/
theorem line_degenerate (p x : P)
    (h : M.line T p p x) : T.peqv x p :=
  M.line_minimal T (S := fun y => T.peqv y p)
    ⟨fun e h => T.ptrans (T.psymm e) h, fun c {a b d} ha hb hd =>
      T.ptrans (T.vadd_congr (G.trans (M.smul_congr (Real.eqv_refl c)
        (G.trans (T.vsub_congr ha hb) (G.trans (T.vsub_congr (T.psymm (T.zero_vadd p)) (T.prefl p)) (T.vadd_vsub _ _))))
        (G.eqv_zero_of_eqv_add_self (G.trans (M.smul_congr (Real.eqv_refl c) (G.symm (G.zero_add G.zero))) (M.smul_add c _ _)))) hd) (T.zero_vadd p)⟩
    (T.prefl p) (T.prefl p) h

end RVec

/-! ## The real line -/

namespace Real

open NumberTheory.Real

/-- The reals under addition. -/
def addGrp : AddGrp Real where
  eqv := Eqv
  zero := zero
  add := add
  neg := neg
  refl := eqv_refl
  symm := eqv_symm
  trans := eqv_trans
  add_congr := add_congr
  neg_congr := neg_congr
  add_assoc := add_assoc
  zero_add a := eqv_trans (add_comm _ _) (add_zero a)
  add_zero := add_zero
  neg_add a := eqv_trans (add_comm _ _) (add_neg a)
  add_neg := add_neg

/-- The reals as a real vector space. -/
def rvec : RVec addGrp where
  smul := mul
  add_comm := add_comm
  smul_congr := mul_congr
  one_smul a := eqv_trans (mul_comm _ _) (mul_one a)
  mul_smul := mul_assoc
  smul_add := mul_add
  add_smul a b v := eqv_trans (mul_comm _ _) (eqv_trans (mul_add v a b) (add_congr (mul_comm _ _) (mul_comm _ _)))

/-- **The line through `0` and `1` is the whole real line.** -/
theorem line_zero_one (x : Real) : rvec.line addGrp.selfTorsor zero one x :=
  ⟨x, Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (Ring.v 0) (Ring.v 0 * (1 + -0) + 0) rfl⟩

end Real

end Geometry
