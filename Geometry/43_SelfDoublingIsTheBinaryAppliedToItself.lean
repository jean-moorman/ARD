import NumberTheory

/-!
# 43 — Self-doubling is the binary applied to itself

(Title approved by the author 2026-12-21.)

The Cayley–Dickson doubling, for rings with a conjugation up to a relation, with no associativity
or commutativity assumed, and what each doubling of the reals loses. No axioms.

* **Rings with conjugation** (`StarRing`): a ring up to a relation, not necessarily associative
  or commutative, with `1` and an involution `conj` reversing products. The operations alone are
  `Ops`, so that the doubling is one function on operations (`Ops.double`) and the laws are proved
  for it once (`StarRing.double`).
* **The double** of `A` is `A × A` with `(a, b)(c, d) = (ac − d̄b, da + bc̄)` and
  `(a, b)* = (a*, −b)`. It is again a ring with conjugation (`StarRing.double`). `A` sits in it as
  the first coordinate (`inl`), and one new unit `ℓ = (0, 1)` is adjoined: every element is
  `a + bℓ` (`double_split`), `ℓ² = −1` (`ell_mul_ell`), `ℓ* = −ℓ` (`conj_ell`) and
  `ℓ a = a* ℓ` (`ell_mul_inl`): `ℓ` acts on `A` by its conjugation. The first coordinate is closed
  under all operations and does not contain `ℓ` (`IsInl`, `not_isInl_ell`).
* **What a doubling keeps and loses**, for every ring with conjugation:
  the double is commutative iff `A` is commutative with trivial conjugation
  (`double_comm_iff`); the double is associative iff `A` is associative and commutative
  (`double_assoc_iff`).
* **The lattice of doublings** (`StarRing.Part`): a choice of which doublings to make picks out a part of each level, a copy of the
  level that counts its choices (`part_copy`). Parts are ordered as choices (`part_le_iff`), meet in the shared choices
  (`part_and_iff`) and generate the joined ones (`part_le_or`, `part_or_least`). When `1 ≠ 0` there are exactly `2ⁿ` parts at level `n`
  (`part_count`), with complements (`part_compl`). Skipping later doublings changes nothing (`part_up`).
* **The doubling tower of the reals** (`CD`, `Real.cd n`, the reals with trivial conjugation
  doubled `n` times): level 0 has no square root of `−1` (`Real.no_sqrt_neg_one`, module 38) and
  every level above it has one (`Real.cd_ell_mul_ell`); level 1 is commutative and associative
  but its conjugation is not trivial (`Real.cd_one_comm`, `Real.cd_one_assoc`,
  `Real.cd_not_conjTriv`); level 2 is associative and not commutative (`Real.cd_two_assoc`,
  `Real.cd_not_comm`); no level from 3 on is associative (`Real.cd_not_assoc`). Each loss is
  permanent: no level above 1 is commutative, none above 2 associative.
-/

namespace Geometry

open NumberTheory

universe u

/-- The operations of a ring with conjugation, with no laws. -/
structure Ops (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  conj : α → α

namespace Ops

variable {α : Type u}

/-- The Cayley–Dickson double on pairs: `(a, b) + (c, d) = (a + c, b + d)`,
`(a, b)(c, d) = (ac − d̄b, da + bc̄)`, `−(a, b) = (−a, −b)`, `(a, b)* = (a*, −b)`,
`1 = (1, 0)`. -/
def double (O : Ops α) : Ops (α × α) where
  zero := (O.zero, O.zero)
  one := (O.one, O.zero)
  add x y := (O.add x.1 y.1, O.add x.2 y.2)
  mul x y := (O.add (O.mul x.1 y.1) (O.neg (O.mul (O.conj y.2) x.2)),
              O.add (O.mul y.2 x.1) (O.mul x.2 (O.conj y.1)))
  neg x := (O.neg x.1, O.neg x.2)
  conj x := (O.conj x.1, O.neg x.2)

theorem double_mul (O : Ops α) (x y : α × α) :
    O.double.mul x y = (O.add (O.mul x.1 y.1) (O.neg (O.mul (O.conj y.2) x.2)),
      O.add (O.mul y.2 x.1) (O.mul x.2 (O.conj y.1))) := rfl

theorem double_conj (O : Ops α) (x : α × α) : O.double.conj x = (O.conj x.1, O.neg x.2) := rfl

end Ops

/-- `α` doubled `n` times: `CD α 0 = α`, `CD α (n + 1) = CD α n × CD α n`. -/
def CD (α : Type u) : Nat → Type u
  | 0 => α
  | n + 1 => CD α n × CD α n

/-- The operations of `α` doubled `n` times. -/
def Ops.iter {α : Type u} (O : Ops α) : (n : Nat) → Ops (CD α n)
  | 0 => O
  | n + 1 => (O.iter n).double

/-- A ring with conjugation up to a relation: an additive group, a product with `1` distributing
over sums on both sides (neither associative nor commutative), and an involution `conj` that
respects sums and `1` and reverses products. -/
structure StarRing (R : Type u) extends Ops R where
  eqv : R → R → Prop
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c
  add_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (add a b) (add a' b')
  mul_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (mul a b) (mul a' b')
  neg_congr : ∀ {a a'}, eqv a a' → eqv (neg a) (neg a')
  conj_congr : ∀ {a a'}, eqv a a' → eqv (conj a) (conj a')
  add_assoc : ∀ a b c, eqv (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, eqv (add a b) (add b a)
  add_zero : ∀ a, eqv (add a zero) a
  add_neg : ∀ a, eqv (add a (neg a)) zero
  mul_one : ∀ a, eqv (mul a one) a
  one_mul : ∀ a, eqv (mul one a) a
  mul_add : ∀ a b c, eqv (mul a (add b c)) (add (mul a b) (mul a c))
  add_mul : ∀ a b c, eqv (mul (add a b) c) (add (mul a c) (mul b c))
  conj_conj : ∀ a, eqv (conj (conj a)) a
  conj_add : ∀ a b, eqv (conj (add a b)) (add (conj a) (conj b))
  conj_mul : ∀ a b, eqv (conj (mul a b)) (mul (conj b) (conj a))
  conj_one : eqv (conj one) one

namespace StarRing

variable {R : Type u} (K : StarRing R)

/-- The product is commutative. -/
def Comm : Prop := ∀ a b, K.eqv (K.mul a b) (K.mul b a)

/-- The product is associative. -/
def Assoc : Prop := ∀ a b c, K.eqv (K.mul (K.mul a b) c) (K.mul a (K.mul b c))

/-- The conjugation is the identity. -/
def ConjTriv : Prop := ∀ a, K.eqv (K.conj a) a

theorem comm_def : K.Comm = ∀ a b, K.eqv (K.mul a b) (K.mul b a) := rfl
theorem assoc_def : K.Assoc = ∀ a b c, K.eqv (K.mul (K.mul a b) c) (K.mul a (K.mul b c)) := rfl
theorem conjTriv_def : K.ConjTriv = ∀ a, K.eqv (K.conj a) a := rfl

/-! ### Consequences of the laws -/

theorem zero_add (a : R) : K.eqv (K.add K.zero a) a := K.trans (K.add_comm _ _) (K.add_zero a)

theorem add_left_comm (a b c : R) :
    K.eqv (K.add a (K.add b c)) (K.add b (K.add a c)) :=
  K.trans (K.symm (K.add_assoc a b c))
    (K.trans (K.add_congr (K.add_comm a b) (K.refl c)) (K.add_assoc b a c))

theorem add_add_add_comm (a b c d : R) :
    K.eqv (K.add (K.add a b) (K.add c d)) (K.add (K.add a c) (K.add b d)) :=
  K.trans (K.add_assoc a b _)
    (K.trans (K.add_congr (K.refl a) (K.add_left_comm b c d)) (K.symm (K.add_assoc a c _)))

/-- `x = x + x` only for `x = 0`. -/
theorem eqv_zero_of_eqv_add_self {x : R} (h : K.eqv x (K.add x x)) : K.eqv x K.zero :=
  K.symm (K.trans (K.symm (K.add_neg x))
    (K.trans (K.add_congr h (K.refl _))
      (K.trans (K.add_assoc x x (K.neg x))
        (K.trans (K.add_congr (K.refl x) (K.add_neg x)) (K.add_zero x)))))

theorem mul_zero (a : R) : K.eqv (K.mul a K.zero) K.zero :=
  K.eqv_zero_of_eqv_add_self
    (K.trans (K.mul_congr (K.refl a) (K.symm (K.add_zero K.zero))) (K.mul_add a _ _))

theorem zero_mul (a : R) : K.eqv (K.mul K.zero a) K.zero :=
  K.eqv_zero_of_eqv_add_self
    (K.trans (K.mul_congr (K.symm (K.add_zero K.zero)) (K.refl a)) (K.add_mul _ _ a))

/-- An additive inverse is the negation. -/
theorem neg_unique {a b : R} (h : K.eqv (K.add a b) K.zero) : K.eqv b (K.neg a) :=
  K.trans (K.symm (K.add_zero b))
    (K.trans (K.add_congr (K.refl b) (K.symm (K.add_neg a)))
      (K.trans (K.symm (K.add_assoc b a (K.neg a)))
        (K.trans (K.add_congr (K.trans (K.add_comm b a) h) (K.refl _)) (K.zero_add _))))

theorem neg_neg (a : R) : K.eqv (K.neg (K.neg a)) a :=
  K.symm (K.neg_unique (K.trans (K.add_comm _ _) (K.add_neg a)))

theorem neg_zero : K.eqv (K.neg K.zero) K.zero :=
  K.symm (K.neg_unique (K.add_zero K.zero))

theorem neg_add (a b : R) : K.eqv (K.neg (K.add a b)) (K.add (K.neg a) (K.neg b)) :=
  K.symm (K.neg_unique
    (K.trans (K.add_add_add_comm a b (K.neg a) (K.neg b))
      (K.trans (K.add_congr (K.add_neg a) (K.add_neg b)) (K.add_zero K.zero))))

theorem neg_mul_left (a b : R) : K.eqv (K.mul (K.neg a) b) (K.neg (K.mul a b)) :=
  K.neg_unique (K.trans (K.symm (K.add_mul a (K.neg a) b))
    (K.trans (K.mul_congr (K.add_neg a) (K.refl b)) (K.zero_mul b)))

theorem neg_mul_right (a b : R) : K.eqv (K.mul a (K.neg b)) (K.neg (K.mul a b)) :=
  K.neg_unique (K.trans (K.symm (K.mul_add a b (K.neg b)))
    (K.trans (K.mul_congr (K.refl a) (K.add_neg b)) (K.mul_zero a)))

theorem neg_mul_neg (a b : R) : K.eqv (K.mul (K.neg a) (K.neg b)) (K.mul a b) :=
  K.trans (K.neg_mul_left a _)
    (K.trans (K.neg_congr (K.neg_mul_right a b)) (K.neg_neg _))

theorem conj_zero : K.eqv (K.conj K.zero) K.zero :=
  K.eqv_zero_of_eqv_add_self
    (K.trans (K.conj_congr (K.symm (K.add_zero K.zero))) (K.conj_add _ _))

theorem conj_neg (a : R) : K.eqv (K.conj (K.neg a)) (K.neg (K.conj a)) :=
  K.neg_unique (K.trans (K.symm (K.conj_add a (K.neg a)))
    (K.trans (K.conj_congr (K.add_neg a)) K.conj_zero))

/-- `a + (−0) = a`. -/
theorem add_neg_zero (a : R) : K.eqv (K.add a (K.neg K.zero)) a :=
  K.trans (K.add_congr (K.refl a) K.neg_zero) (K.add_zero a)

/-! ### The double is a ring with conjugation -/

/-- The Cayley–Dickson double of a ring with conjugation, with componentwise equality. -/
def double : StarRing (R × R) where
  toOps := K.toOps.double
  eqv x y := K.eqv x.1 y.1 ∧ K.eqv x.2 y.2
  refl _ := ⟨K.refl _, K.refl _⟩
  symm h := ⟨K.symm h.1, K.symm h.2⟩
  trans h₁ h₂ := ⟨K.trans h₁.1 h₂.1, K.trans h₁.2 h₂.2⟩
  add_congr hx hy := ⟨K.add_congr hx.1 hy.1, K.add_congr hx.2 hy.2⟩
  mul_congr hx hy :=
    ⟨K.add_congr (K.mul_congr hx.1 hy.1) (K.neg_congr (K.mul_congr (K.conj_congr hy.2) hx.2)),
     K.add_congr (K.mul_congr hy.2 hx.1) (K.mul_congr hx.2 (K.conj_congr hy.1))⟩
  neg_congr hx := ⟨K.neg_congr hx.1, K.neg_congr hx.2⟩
  conj_congr hx := ⟨K.conj_congr hx.1, K.neg_congr hx.2⟩
  add_assoc _ _ _ := ⟨K.add_assoc _ _ _, K.add_assoc _ _ _⟩
  add_comm _ _ := ⟨K.add_comm _ _, K.add_comm _ _⟩
  add_zero _ := ⟨K.add_zero _, K.add_zero _⟩
  add_neg _ := ⟨K.add_neg _, K.add_neg _⟩
  mul_one x :=
    ⟨K.trans (K.add_congr (K.mul_one x.1)
        (K.trans (K.neg_congr (K.trans (K.mul_congr K.conj_zero (K.refl _)) (K.zero_mul _)))
          K.neg_zero)) (K.add_zero _),
     K.trans (K.add_congr (K.zero_mul _)
        (K.trans (K.mul_congr (K.refl _) K.conj_one) (K.mul_one _))) (K.zero_add _)⟩
  one_mul y :=
    ⟨K.trans (K.add_congr (K.one_mul y.1)
        (K.trans (K.neg_congr (K.mul_zero _)) K.neg_zero)) (K.add_zero _),
     K.trans (K.add_congr (K.mul_one _) (K.zero_mul _)) (K.add_zero _)⟩
  mul_add _ _ _ :=
    ⟨K.trans (K.add_congr (K.mul_add _ _ _)
        (K.trans (K.neg_congr (K.trans (K.mul_congr (K.conj_add _ _) (K.refl _))
          (K.add_mul _ _ _))) (K.neg_add _ _)))
        (K.add_add_add_comm _ _ _ _),
     K.trans (K.add_congr (K.add_mul _ _ _)
        (K.trans (K.mul_congr (K.refl _) (K.conj_add _ _)) (K.mul_add _ _ _)))
        (K.add_add_add_comm _ _ _ _)⟩
  add_mul _ _ _ :=
    ⟨K.trans (K.add_congr (K.add_mul _ _ _)
        (K.trans (K.neg_congr (K.mul_add _ _ _)) (K.neg_add _ _)))
        (K.add_add_add_comm _ _ _ _),
     K.trans (K.add_congr (K.mul_add _ _ _) (K.add_mul _ _ _))
        (K.add_add_add_comm _ _ _ _)⟩
  conj_conj _ := ⟨K.conj_conj _, K.neg_neg _⟩
  conj_add _ _ := ⟨K.conj_add _ _, K.neg_add _ _⟩
  conj_mul _ _ :=
    -- first: (x₁y₁ − ȳ₂x₂)* = ȳ₁x̄₁ − x̄₂y₂ = ȳ₁x̄₁ − (−x₂)*(−y₂)
    ⟨K.trans (K.conj_add _ _)
      (K.add_congr (K.conj_mul _ _)
        (K.trans (K.conj_neg _)
          (K.neg_congr (K.trans (K.conj_mul _ _)
            (K.trans (K.mul_congr (K.refl _) (K.conj_conj _))
              (K.symm (K.trans (K.mul_congr (K.conj_neg _) (K.refl _))
                (K.neg_mul_neg _ _)))))))),
    -- second: −(y₂x₁ + x₂ȳ₁) = (−x₂)ȳ₁ + (−y₂)x̄̄₁
     K.trans (K.neg_add _ _)
      (K.trans (K.add_comm _ _)
        (K.add_congr (K.symm (K.neg_mul_left _ _))
          (K.symm (K.trans (K.neg_mul_left _ _)
            (K.neg_congr (K.mul_congr (K.refl _) (K.conj_conj _)))))))⟩
  conj_one := ⟨K.conj_one, K.neg_zero⟩

theorem double_eqv (x y : R × R) : K.double.eqv x y = (K.eqv x.1 y.1 ∧ K.eqv x.2 y.2) := rfl
theorem double_toOps : K.double.toOps = K.toOps.double := rfl

/-! ### The old ring and the new unit -/

/-- `a ↦ (a, 0)`: the first coordinate. -/
def inl (a : R) : R × R := (a, K.zero)

/-- The new unit `ℓ = (0, 1)`. -/
def ell : R × R := (K.zero, K.one)

/-- The old ring's equality is respected by its copy (and reflected, `eqv_of_inl_eqv`). -/
theorem inl_congr {a b : R} (h : K.eqv a b) : K.double.eqv (K.inl a) (K.inl b) := ⟨h, K.refl _⟩

/-- `(a, 0)(b, 0) = (ab, 0)`. -/
theorem inl_mul (a b : R) : K.double.eqv (K.double.mul (K.inl a) (K.inl b)) (K.inl (K.mul a b)) :=
  ⟨K.trans (K.add_congr (K.refl _)
      (K.trans (K.neg_congr (K.mul_zero _)) K.neg_zero)) (K.add_zero _),
   K.trans (K.add_congr (K.zero_mul _) (K.zero_mul _)) (K.add_zero _)⟩

theorem inl_add (a b : R) : K.double.eqv (K.double.add (K.inl a) (K.inl b)) (K.inl (K.add a b)) :=
  ⟨K.refl _, K.add_zero _⟩

theorem inl_neg (a : R) : K.double.eqv (K.double.neg (K.inl a)) (K.inl (K.neg a)) :=
  ⟨K.refl _, K.neg_zero⟩

theorem inl_conj (a : R) : K.double.eqv (K.double.conj (K.inl a)) (K.inl (K.conj a)) :=
  ⟨K.refl _, K.neg_zero⟩

theorem inl_one : K.inl K.one = K.double.one := rfl
theorem inl_zero : K.inl K.zero = K.double.zero := rfl

/-- The first coordinate is faithful. -/
theorem eqv_of_inl_eqv {a b : R} (h : K.double.eqv (K.inl a) (K.inl b)) : K.eqv a b := h.1

/-- `(a, 0) ℓ = (0, a)`. -/
theorem inl_mul_ell (a : R) : K.double.eqv (K.double.mul (K.inl a) K.ell) (K.zero, a) :=
  ⟨K.trans (K.add_congr (K.mul_zero _)
      (K.trans (K.neg_congr (K.mul_zero _)) K.neg_zero)) (K.add_zero _),
   K.trans (K.add_congr (K.one_mul _) (K.zero_mul _)) (K.add_zero _)⟩

/-- Every element of the double is `a + bℓ`. -/
theorem double_split (a b : R) :
    K.double.eqv (a, b) (K.double.add (K.inl a) (K.double.mul (K.inl b) K.ell)) :=
  K.double.symm (K.double.trans
    (K.double.add_congr (K.double.refl (K.inl a)) (K.inl_mul_ell b))
    ⟨K.add_zero a, K.zero_add b⟩)

/-- `ℓ² = −1`. -/
theorem ell_mul_ell : K.double.eqv (K.double.mul K.ell K.ell) (K.double.neg K.double.one) :=
  ⟨K.trans (K.add_congr (K.mul_zero _)
      (K.neg_congr (K.trans (K.mul_congr K.conj_one (K.refl _)) (K.mul_one _))))
      (K.zero_add _),
   K.trans (K.add_congr (K.mul_zero _)
      (K.trans (K.mul_congr (K.refl _) K.conj_zero) (K.mul_zero _)))
      (K.trans (K.add_zero _) (K.symm K.neg_zero))⟩

/-- `ℓ* = −ℓ`. -/
theorem conj_ell : K.double.eqv (K.double.conj K.ell) (K.double.neg K.ell) :=
  ⟨K.trans K.conj_zero (K.symm K.neg_zero), K.refl _⟩

/-- `ℓ a = a* ℓ`: the new unit acts on the old ring by its conjugation. -/
theorem ell_mul_inl (a : R) :
    K.double.eqv (K.double.mul K.ell (K.inl a)) (K.double.mul (K.inl (K.conj a)) K.ell) :=
  K.double.trans
    ⟨K.trans (K.add_congr (K.zero_mul _)
        (K.trans (K.neg_congr (K.trans (K.mul_congr K.conj_zero (K.refl _)) (K.zero_mul _)))
          K.neg_zero)) (K.add_zero _),
     K.trans (K.add_congr (K.mul_zero _) (K.one_mul _)) (K.zero_add _)⟩
    (K.double.symm (K.inl_mul_ell (K.conj a)))

/-- An element lies in the first coordinate. -/
def IsInl (x : R × R) : Prop := K.eqv x.2 K.zero

theorem isInl_def (x : R × R) : K.IsInl x = K.eqv x.2 K.zero := rfl

theorem isInl_inl (a : R) : K.IsInl (K.inl a) := K.refl _

theorem isInl_add {x y : R × R} (hx : K.IsInl x) (hy : K.IsInl y) :
    K.IsInl (K.double.add x y) :=
  K.trans (K.add_congr hx hy) (K.add_zero _)

theorem isInl_neg {x : R × R} (hx : K.IsInl x) : K.IsInl (K.double.neg x) :=
  K.trans (K.neg_congr hx) K.neg_zero

theorem isInl_conj {x : R × R} (hx : K.IsInl x) : K.IsInl (K.double.conj x) :=
  K.trans (K.neg_congr hx) K.neg_zero

theorem isInl_mul {x y : R × R} (hx : K.IsInl x) (hy : K.IsInl y) :
    K.IsInl (K.double.mul x y) :=
  K.trans (K.add_congr (K.trans (K.mul_congr hy (K.refl _)) (K.zero_mul _))
    (K.trans (K.mul_congr hx (K.refl _)) (K.zero_mul _))) (K.add_zero _)

/-- The new unit is not in the old ring (unless `1 = 0`). -/
theorem not_isInl_ell (h : ¬ K.eqv K.one K.zero) : ¬ K.IsInl K.ell := h

/-! ### What the double keeps and loses -/

/-- `(a, 0)(0, b) = (0, ba)`. -/
theorem inl_mul_snd (a b : R) :
    K.double.eqv (K.double.mul (K.inl a) (K.zero, b)) (K.zero, K.mul b a) :=
  ⟨K.trans (K.add_congr (K.mul_zero _)
      (K.trans (K.neg_congr (K.mul_zero _)) K.neg_zero)) (K.add_zero _),
   K.trans (K.add_congr (K.refl _) (K.zero_mul _)) (K.add_zero _)⟩

/-- `ℓ (a, 0) = (0, a*)`. -/
theorem ell_mul_inl' (a : R) : K.double.eqv (K.double.mul K.ell (K.inl a)) (K.zero, K.conj a) :=
  K.double.trans (K.ell_mul_inl a) (K.inl_mul_ell (K.conj a))

/-- The new unit commutes with exactly the old elements that conjugation fixes. -/
theorem ell_comm_iff (a : R) :
    K.double.eqv (K.double.mul K.ell (K.inl a)) (K.double.mul (K.inl a) K.ell) ↔ K.eqv (K.conj a) a :=
  ⟨fun h => (K.double.trans (K.double.symm (K.ell_mul_inl' a)) (K.double.trans h (K.inl_mul_ell a))).2,
   fun h => K.double.trans (K.ell_mul_inl' a)
     (K.double.trans (show K.double.eqv (K.zero, K.conj a) (K.zero, a) from ⟨K.refl _, h⟩) (K.double.symm (K.inl_mul_ell a)))⟩

/-- It anticommutes with exactly the old elements that conjugation negates. -/
theorem ell_anti_iff (a : R) :
    K.double.eqv (K.double.mul K.ell (K.inl a)) (K.double.neg (K.double.mul (K.inl a) K.ell)) ↔ K.eqv (K.conj a) (K.neg a) :=
  ⟨fun h => (K.double.trans (K.double.symm (K.ell_mul_inl' a)) (K.double.trans h (K.double.neg_congr (K.inl_mul_ell a)))).2,
   fun h => K.double.trans (K.ell_mul_inl' a)
     (K.double.trans ⟨K.symm K.neg_zero, h⟩ (K.double.symm (K.double.neg_congr (K.inl_mul_ell a))))⟩

/-- The double is commutative iff the ring is commutative with trivial conjugation. -/
theorem double_comm_iff : K.double.Comm ↔ K.Comm ∧ K.ConjTriv := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · exact K.trans (K.symm (K.inl_mul a b).1) (K.trans (h (K.inl a) (K.inl b)).1 (K.inl_mul b a).1)
    · exact K.trans (K.symm (K.ell_mul_inl' a).2)
        (K.trans (K.symm (h (K.inl a) K.ell).2) (K.inl_mul_ell a).2)
  · intro ⟨hc, ht⟩ x y
    exact ⟨K.add_congr (hc _ _) (K.neg_congr (K.trans (K.mul_congr (ht _) (K.refl _))
        (K.trans (hc _ _) (K.mul_congr (K.symm (ht _)) (K.refl _))))),
      K.trans (K.add_congr (K.refl _) (K.mul_congr (K.refl _) (ht _)))
        (K.trans (K.add_comm _ _)
          (K.add_congr (K.refl _) (K.mul_congr (K.refl _) (K.symm (ht _)))))⟩

/-- A commutative associative ring with conjugation, as a commutative ring for the normalizer. -/
def toCRing (ha : K.Assoc) (hc : K.Comm) : Ring.CRing R where
  eqv := K.eqv
  zero := K.zero
  one := K.one
  add := K.add
  mul := K.mul
  neg := K.neg
  refl := K.refl
  symm := K.symm
  trans := K.trans
  add_congr := K.add_congr
  mul_congr := K.mul_congr
  neg_congr := K.neg_congr
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  add_zero := K.add_zero
  add_neg := K.add_neg
  mul_assoc := ha
  mul_comm := hc
  mul_one := K.mul_one
  mul_add := K.mul_add

/-- `(fc + d ē)* = c̄ f̄ + e d̄`. -/
theorem conj_v (c d e f : R) :
    K.eqv (K.conj (K.add (K.mul f c) (K.mul d (K.conj e))))
      (K.add (K.mul (K.conj c) (K.conj f)) (K.mul e (K.conj d))) :=
  K.trans (K.conj_add _ _) (K.add_congr (K.conj_mul _ _)
    (K.trans (K.conj_mul _ _) (K.mul_congr (K.conj_conj _) (K.refl _))))

/-- `(ce − f̄ d)* = ē c̄ − d̄ f`. -/
theorem conj_u (c d e f : R) :
    K.eqv (K.conj (K.add (K.mul c e) (K.neg (K.mul (K.conj f) d))))
      (K.add (K.mul (K.conj e) (K.conj c)) (K.neg (K.mul (K.conj d) f))) :=
  K.trans (K.conj_add _ _) (K.add_congr (K.conj_mul _ _)
    (K.trans (K.conj_neg _) (K.neg_congr (K.trans (K.conj_mul _ _)
      (K.mul_congr (K.refl _) (K.conj_conj _))))))

/-- The double is associative iff the ring is associative and commutative. -/
theorem double_assoc_iff : K.double.Assoc ↔ K.Assoc ∧ K.Comm := by
  constructor
  · intro h
    refine ⟨fun a b c => ?_, fun a b => ?_⟩
    · have h1 : K.double.eqv (K.double.mul (K.double.mul (K.inl a) (K.inl b)) (K.inl c))
          (K.inl (K.mul (K.mul a b) c)) :=
        K.double.trans (K.double.mul_congr (K.inl_mul a b) (K.double.refl _)) (K.inl_mul _ c)
      have h2 : K.double.eqv (K.double.mul (K.inl a) (K.double.mul (K.inl b) (K.inl c)))
          (K.inl (K.mul a (K.mul b c))) :=
        K.double.trans (K.double.mul_congr (K.double.refl _) (K.inl_mul b c)) (K.inl_mul a _)
      exact (K.double.trans (K.double.symm h1) (K.double.trans (h _ _ _) h2)).1
    · have h1 : K.double.eqv (K.double.mul (K.double.mul (K.inl a) (K.inl b)) K.ell)
          (K.zero, K.mul a b) :=
        K.double.trans (K.double.mul_congr (K.inl_mul a b) (K.double.refl _)) (K.inl_mul_ell _)
      have h2 : K.double.eqv (K.double.mul (K.inl a) (K.double.mul (K.inl b) K.ell))
          (K.zero, K.mul b a) :=
        K.double.trans (K.double.mul_congr (K.double.refl _) (K.inl_mul_ell b))
          (K.inl_mul_snd a b)
      exact (K.double.trans (K.double.symm h1) (K.double.trans (h _ _ _) h2)).2
  · intro ⟨ha, hc⟩ x y z
    let L := K.toCRing ha hc
    let ρ := Ring.env L [x.1, x.2, y.1, y.2, z.1, z.2, K.conj y.1, K.conj y.2, K.conj z.1,
      K.conj z.2]
    open Ring in
    exact
      ⟨K.trans
        (Ring.eqv_of_check L ρ
          ((v 0 * v 2 + -(v 7 * v 1)) * v 4 + -(v 9 * (v 3 * v 0 + v 1 * v 6)))
          (v 0 * (v 2 * v 4 + -(v 9 * v 3)) + -((v 6 * v 9 + v 4 * v 7) * v 1)) rfl)
        (K.add_congr (K.refl _)
          (K.neg_congr (K.mul_congr (K.symm (K.conj_v _ _ _ _)) (K.refl _)))),
       K.trans
        (Ring.eqv_of_check L ρ
          (v 5 * (v 0 * v 2 + -(v 7 * v 1)) + (v 3 * v 0 + v 1 * v 6) * v 8)
          ((v 5 * v 2 + v 3 * v 8) * v 0 + v 1 * (v 8 * v 6 + -(v 7 * v 5))) rfl)
        (K.add_congr (K.refl _) (K.mul_congr (K.refl _) (K.symm (K.conj_u _ _ _ _))))⟩

/-! ### The doubling tower -/

/-- A ring with conjugation doubled `n` times. -/
def iter : (n : Nat) → StarRing (CD R n)
  | 0 => K
  | n + 1 => (iter n).double

theorem iter_zero : K.iter 0 = K := rfl
theorem iter_succ (n : Nat) : K.iter (n + 1) = (K.iter n).double := rfl

/-! ### The lattice of doublings

Each doubling can be made or skipped. A choice `S : Nat → Bool` of doublings picks out a part of every level. These parts are
copies of levels, ordered as the choices are (when `1 ≠ 0`); what two parts share is the part of the shared choices, and what they generate is
the part of the joined choices. -/

/-- `P` is a part of `L` closed under all the operations. -/
structure IsSub {R : Type u} (L : StarRing R) (P : R → Prop) : Prop where
  congr : ∀ {x y}, L.eqv x y → P x → P y
  zero : P L.zero
  one : P L.one
  add : ∀ {x y}, P x → P y → P (L.add x y)
  mul : ∀ {x y}, P x → P y → P (L.mul x y)
  neg : ∀ {x}, P x → P (L.neg x)
  conj : ∀ {x}, P x → P (L.conj x)

/-- **The part of level `n` made by the doublings chosen in `S`**: where `S k` is false, the second coordinate of the `k`-th
doubling is `0`. -/
def Part (S : Nat → Bool) : (n : Nat) → CD R n → Prop
  | 0, _ => True
  | n + 1, x => Part S n x.1 ∧ Part S n x.2 ∧ (S n = false → (K.iter n).eqv x.2 (K.iter n).zero)

theorem part_succ (S : Nat → Bool) (n : Nat) (x : CD R (n + 1)) :
    K.Part S (n + 1) x = (K.Part S n x.1 ∧ K.Part S n x.2 ∧ (S n = false → (K.iter n).eqv x.2 (K.iter n).zero)) := rfl

/-- Each part is closed under all the operations. -/
theorem part_isSub (S : Nat → Bool) : (n : Nat) → (K.iter n).IsSub (K.Part S n)
  | 0 => ⟨fun _ _ => trivial, trivial, trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | n + 1 =>
    let L := K.iter n
    have h := part_isSub S n
    { congr := fun e p => ⟨h.congr e.1 p.1, h.congr e.2 p.2.1, fun s => L.trans (L.symm e.2) (p.2.2 s)⟩
      zero := ⟨h.zero, h.zero, fun _ => L.refl _⟩
      one := ⟨h.one, h.zero, fun _ => L.refl _⟩
      add := fun p q => ⟨h.add p.1 q.1, h.add p.2.1 q.2.1, fun s => L.isInl_add (p.2.2 s) (q.2.2 s)⟩
      mul := fun p q => ⟨h.add (h.mul p.1 q.1) (h.neg (h.mul (h.conj q.2.1) p.2.1)),
        h.add (h.mul q.2.1 p.1) (h.mul p.2.1 (h.conj q.1)), fun s => L.isInl_mul (p.2.2 s) (q.2.2 s)⟩
      neg := fun p => ⟨h.neg p.1, h.neg p.2.1, fun s => L.isInl_neg (p.2.2 s)⟩
      conj := fun p => ⟨h.conj p.1, h.neg p.2.1, fun s => L.isInl_conj (x := _) (p.2.2 s)⟩ }

/-- The unit adjoined by doubling `k`, seen at level `n` (meant for `k < n`). -/
def gen (k : Nat) : (n : Nat) → CD R n
  | 0 => K.one
  | n + 1 => if k = n then (K.iter n).ell else (K.iter n).inl (gen k n)

/-- **The unit of doubling `k` lies in the part of `S` exactly when `S` chooses `k`.** -/
theorem gen_mem_iff (h1 : ∀ n, ¬ (K.iter n).eqv (K.iter n).one (K.iter n).zero) (S : Nat → Bool) (k : Nat) :
    (n : Nat) → k < n → (K.Part S n (K.gen k n) ↔ S k = true)
  | n + 1, hk => by
    have hz := (K.part_isSub S n).zero
    cases Nat.decEq k n with
    | isTrue e =>
      subst e
      have g : K.gen k (k + 1) = (K.iter k).ell := ite_eq_left rfl
      rw [g]
      constructor
      · intro h
        cases hs : S k with
        | true => rfl
        | false => exact absurd (h.2.2 hs) (h1 k)
      · intro h
        exact ⟨hz, (K.part_isSub S k).one, fun s => Bool.noConfusion (h.symm.trans s)⟩
    | isFalse e =>
      have g : K.gen k (n + 1) = (K.iter n).inl (K.gen k n) := ite_eq_right e
      rw [g]
      have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) e
      exact ⟨fun h => (gen_mem_iff h1 S k n hk').1 h.1, fun h => ⟨(gen_mem_iff h1 S k n hk').2 h, hz, fun _ => (K.iter n).refl _⟩⟩

/-- **Order**: one part lies in another exactly when its choices are among the other's. -/
theorem part_le_iff (h1 : ∀ n, ¬ (K.iter n).eqv (K.iter n).one (K.iter n).zero) (S T : Nat → Bool) (n : Nat) :
    (∀ x, K.Part S n x → K.Part T n x) ↔ ∀ k, k < n → S k = true → T k = true := by
  constructor
  · intro h k hk s
    exact (K.gen_mem_iff h1 T k n hk).1 (h _ ((K.gen_mem_iff h1 S k n hk).2 s))
  · intro h
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih =>
      have ih := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
      intro x p
      refine ⟨ih _ p.1, ih _ p.2.1, fun t => p.2.2 ?_⟩
      cases s : S n with
      | false => rfl
      | true => exact Bool.noConfusion ((h n (Nat.lt_succ_self n) s).symm.trans t)

/-- **Meet**: what two parts share is the part of the choices they share. -/
theorem part_and_iff (S T : Nat → Bool) : (n : Nat) → (x : CD R n) →
    (K.Part (fun k => S k && T k) n x ↔ K.Part S n x ∧ K.Part T n x)
  | 0, _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | n + 1, x => by
    have a := part_and_iff S T n x.1
    have b := part_and_iff S T n x.2
    constructor
    · intro p
      exact ⟨⟨(a.1 p.1).1, (b.1 p.2.1).1, fun s => p.2.2 (by show (S n && T n) = false; rw [s]; rfl)⟩,
        ⟨(a.1 p.1).2, (b.1 p.2.1).2, fun s => p.2.2 (by show (S n && T n) = false; rw [s]; cases S n <;> rfl)⟩⟩
    · intro ⟨p, q⟩
      refine ⟨a.2 ⟨p.1, q.1⟩, b.2 ⟨p.2.1, q.2.1⟩, fun s => ?_⟩
      have s : (S n && T n) = false := s
      cases hs : S n with
      | false => exact p.2.2 hs
      | true => exact q.2.2 (by rw [hs] at s; exact s)


/-- **Join**: whatever is closed under the operations and contains two parts contains the part of their joined choices. -/
theorem part_or_least (S T : Nat → Bool) : (n : Nat) → {P : CD R n → Prop} → (K.iter n).IsSub P →
    (∀ x, K.Part S n x → P x) → (∀ x, K.Part T n x → P x) → ∀ x, K.Part (fun k => S k || T k) n x → P x
  | 0, _, _, hS, _, x, _ => hS x trivial
  | n + 1, P, hP, hS, hT, x, p => by
    let L := K.iter n
    have hz : ∀ U : Nat → Bool, K.Part U n L.zero := fun U => (K.part_isSub U n).zero
    -- pull `P` back along the copy of level `n`
    have hQ : L.IsSub (fun a => P (L.inl a)) :=
      { congr := fun e q => hP.congr (L.inl_congr e) q
        zero := hP.zero, one := hP.one
        add := fun a b => hP.congr (L.inl_add _ _) (hP.add a b)
        mul := fun a b => hP.congr (L.inl_mul _ _) (hP.mul a b)
        neg := fun a => hP.congr (L.inl_neg _) (hP.neg a)
        conj := fun a => hP.congr (L.inl_conj _) (hP.conj a) }
    have ih := part_or_least S T n hQ (fun a q => hS _ ⟨q, hz S, fun _ => L.refl _⟩) (fun a q => hT _ ⟨q, hz T, fun _ => L.refl _⟩)
    have ha := ih x.1 p.1
    have hb := ih x.2 p.2.1
    have one : ∀ U : Nat → Bool, U n = true → K.Part U (n + 1) L.ell := fun U s =>
      ⟨hz U, (K.part_isSub U n).one, fun f => Bool.noConfusion (s.symm.trans f)⟩
    have fin : P L.ell → P x := fun hl => hP.congr (L.double.symm (L.double_split x.1 x.2)) (hP.add ha (hP.mul hb hl))
    cases s : S n with
    | true => exact fin (hS _ (one S s))
    | false =>
      cases t : T n with
      | true => exact fin (hT _ (one T t))
      | false => exact hP.congr (L.double.symm (⟨L.refl _, p.2.2 (by show (S n || T n) = false; rw [s, t]; rfl)⟩ : L.double.eqv x (L.inl x.1))) ha

/-- How many of the first `n` doublings `S` chooses. -/
def chosen (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (S n) (chosen S n + 1) (chosen S n)

/-- Level `m` sits in level `n` as the part `P`: by a map that respects and reflects equality, preserves all the operations and
reaches exactly `P`. -/
def Copy (m n : Nat) (P : CD R n → Prop) : Prop := ∃ f : CD R m → CD R n,
  (∀ x y, (K.iter m).eqv x y ↔ (K.iter n).eqv (f x) (f y)) ∧
  (K.iter n).eqv (f (K.iter m).one) (K.iter n).one ∧
  (∀ x y, (K.iter n).eqv (f ((K.iter m).add x y)) ((K.iter n).add (f x) (f y))) ∧
  (∀ x y, (K.iter n).eqv (f ((K.iter m).mul x y)) ((K.iter n).mul (f x) (f y))) ∧
  (∀ x, (K.iter n).eqv (f ((K.iter m).neg x)) ((K.iter n).neg (f x))) ∧
  (∀ x, (K.iter n).eqv (f ((K.iter m).conj x)) ((K.iter n).conj (f x))) ∧
  ∀ y, P y ↔ ∃ x, (K.iter n).eqv (f x) y

/-- **Each part is a copy of the level that counts its choices.** -/
theorem part_copy (S : Nat → Bool) : (n : Nat) → K.Copy (chosen S n) n (K.Part S n)
  | 0 => ⟨fun x => x, fun _ _ => Iff.rfl, K.refl _, fun _ _ => K.refl _, fun _ _ => K.refl _, fun _ => K.refl _, fun _ => K.refl _,
      fun y => ⟨fun _ => ⟨y, K.refl _⟩, fun _ => trivial⟩⟩
  | n + 1 => by
    obtain ⟨f, fe, f1, fa, fm, fn, fc, fP⟩ := part_copy S n
    let L := K.iter n
    let M := K.iter (chosen S n)
    have f0 : L.eqv (f M.zero) L.zero :=
      L.eqv_zero_of_eqv_add_self (L.trans ((fe _ _).1 (M.symm (M.add_zero M.zero))) (fa _ _))
    cases s : S n with
    | true =>
      have e : chosen S (n + 1) = chosen S n + 1 := by show cond (S n) _ _ = _; rw [s]; rfl
      rw [e]
      refine ⟨fun x => (f x.1, f x.2), fun x y => ⟨fun h => ⟨(fe _ _).1 h.1, (fe _ _).1 h.2⟩, fun h => ⟨(fe _ _).2 h.1, (fe _ _).2 h.2⟩⟩,
        ⟨f1, f0⟩, fun x y => ⟨fa _ _, fa _ _⟩, fun x y => ⟨?_, ?_⟩, fun x => ⟨fn _, fn _⟩, fun x => ⟨fc _, fn _⟩, fun y => ⟨?_, ?_⟩⟩
      · exact L.trans (fa _ _) (L.add_congr (fm _ _) (L.trans (fn _) (L.neg_congr (L.trans (fm _ _) (L.mul_congr (fc _) (L.refl _))))))
      · exact L.trans (fa _ _) (L.add_congr (fm _ _) (L.trans (fm _ _) (L.mul_congr (L.refl _) (fc _))))
      · intro p
        obtain ⟨a, ha⟩ := (fP y.1).1 p.1
        obtain ⟨b, hb⟩ := (fP y.2).1 p.2.1
        exact ⟨(a, b), ha, hb⟩
      · intro ⟨x, hx⟩
        exact ⟨(fP _).2 ⟨x.1, hx.1⟩, (fP _).2 ⟨x.2, hx.2⟩, fun h => Bool.noConfusion (s.symm.trans h)⟩
    | false =>
      have e : chosen S (n + 1) = chosen S n := by show cond (S n) _ _ = _; rw [s]; rfl
      rw [e]
      refine ⟨fun x => L.inl (f x), fun x y => ⟨fun h => L.inl_congr ((fe _ _).1 h), fun h => (fe _ _).2 h.1⟩,
        ⟨f1, L.refl _⟩, fun x y => L.double.trans (L.inl_congr (fa _ _)) (L.double.symm (L.inl_add _ _)),
        fun x y => L.double.trans (L.inl_congr (fm _ _)) (L.double.symm (L.inl_mul _ _)),
        fun x => L.double.trans (L.inl_congr (fn _)) (L.double.symm (L.inl_neg _)),
        fun x => L.double.trans (L.inl_congr (fc _)) (L.double.symm (L.inl_conj _)), fun y => ⟨?_, ?_⟩⟩
      · intro p
        obtain ⟨a, ha⟩ := (fP y.1).1 p.1
        exact ⟨a, ha, L.symm (p.2.2 s)⟩
      · intro ⟨x, hx⟩
        exact ⟨(fP _).2 ⟨x, hx.1⟩, (K.part_isSub S n).congr hx.2 (K.part_isSub S n).zero, fun _ => L.symm hx.2⟩

/-- A choice that skips doubling `n` gives at level `n + 1` the copy of what it gives at level `n` (`part_up`: any number of steps). -/
theorem part_stable (S : Nat → Bool) (n : Nat) (h : S n = false) (x : CD R (n + 1)) :
    K.Part S (n + 1) x ↔ ∃ a, K.Part S n a ∧ (K.iter (n + 1)).eqv ((K.iter n).inl a) x :=
  ⟨fun p => ⟨x.1, p.1, (K.iter n).refl _, (K.iter n).symm (p.2.2 h)⟩,
   fun ⟨_, pa, e⟩ => (K.part_isSub S (n + 1)).congr e ⟨pa, (K.part_isSub S n).zero, fun _ => (K.iter n).refl _⟩⟩

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

/-- `1 ≠ 0` at the bottom gives it at every level. -/
theorem iter_one_ne (h : ¬ K.eqv K.one K.zero) : (n : Nat) → ¬ (K.iter n).eqv (K.iter n).one (K.iter n).zero
  | 0 => h
  | n + 1 => fun e => iter_one_ne h n e.1

/-- More choices give a larger part. -/
theorem part_mono {S T : Nat → Bool} : (n : Nat) → (∀ k, k < n → S k = true → T k = true) → ∀ x, K.Part S n x → K.Part T n x
  | 0, _, _, _ => trivial
  | n + 1, h, x, p => by
    have ih := part_mono (S := S) (T := T) n fun k hk => h k (Nat.lt_succ_of_lt hk)
    refine ⟨ih _ p.1, ih _ p.2.1, fun t => p.2.2 ?_⟩
    cases s : S n with
    | false => rfl
    | true => exact Bool.noConfusion ((h n (Nat.lt_succ_self n) s).symm.trans t)

/-- The part of the joined choices contains both parts. -/
theorem part_le_or (S T : Nat → Bool) (n : Nat) (x : CD R n) :
    (K.Part S n x → K.Part (fun k => S k || T k) n x) ∧ (K.Part T n x → K.Part (fun k => S k || T k) n x) :=
  ⟨K.part_mono n (fun k _ s => by show (S k || T k) = true; rw [s]; rfl) x,
   K.part_mono n (fun k _ s => by show (S k || T k) = true; rw [s]; cases S k <;> rfl) x⟩

/-- Top: all doublings made is the whole level. -/
theorem part_all : (n : Nat) → (x : CD R n) → K.Part (fun _ => true) n x
  | 0, _ => trivial
  | n + 1, x => ⟨part_all n x.1, part_all n x.2, fun h => Bool.noConfusion h⟩

/-- `a` of level `n` carried up `m` levels. -/
def up {n : Nat} (a : CD R n) : (m : Nat) → CD R (n + m)
  | 0 => a
  | m + 1 => (K.iter (n + m)).inl (up a m)

/-- A choice that skips doublings n .. n+m-1 gives at level n+m exactly the carried copy of its part of level n. -/
theorem part_up (S : Nat → Bool) (n : Nat) : (m : Nat) → (∀ k, k < m → S (n + k) = false) → (x : CD R (n + m)) →
    (K.Part S (n + m) x ↔ ∃ a, K.Part S n a ∧ (K.iter (n + m)).eqv (K.up a m) x)
  | 0, _, x => ⟨fun p => ⟨x, p, (K.iter n).refl _⟩, fun ⟨_, p, e⟩ => (K.part_isSub S n).congr e p⟩
  | m + 1, h, x => by
    have ih := part_up S n m fun k hk => h k (Nat.lt_succ_of_lt hk)
    refine (K.part_stable S (n + m) (h m (Nat.lt_succ_self m)) x).trans ⟨fun ⟨b, pb, e⟩ => ?_, fun ⟨a, pa, e⟩ => ?_⟩
    · obtain ⟨a, pa, e'⟩ := (ih b).1 pb
      exact ⟨a, pa, (K.iter (n + m + 1)).trans ((K.iter (n + m)).inl_congr e') e⟩
    · exact ⟨K.up a m, (ih _).2 ⟨a, pa, (K.iter (n + m)).refl _⟩, e⟩

/-- Bottom: no doubling made is exactly the carried starting ring. -/
theorem part_none (m : Nat) (x : CD R (0 + m)) :
    K.Part (fun _ => false) (0 + m) x ↔ ∃ a : CD R 0, (K.iter (0 + m)).eqv (K.up a m) x :=
  (K.part_up _ 0 m (fun _ _ => rfl) x).trans ⟨fun ⟨a, _, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨a, trivial, e⟩⟩

/-- The binary number of the first `n` answers. -/
def code (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (S n) (code S n + 2 ^ n) (code S n)


theorem code_lt (S : Nat → Bool) : (n : Nat) → code S n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := code_lt S n
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := (Nat.pow_succ 2 n).trans (Nat.mul_two _)
    rw [e]
    show cond (S n) _ _ < _
    cases S n with
    | true => exact Nat.add_lt_add_right ih _
    | false => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem code_onto : (n m : Nat) → m < 2 ^ n → ∃ S : Nat → Bool, code S n = m
  | 0, m, h => ⟨fun _ => false, (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le _)).symm⟩
  | n + 1, m, h => by
    have e : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := (Nat.pow_succ 2 n).trans (Nat.mul_two _)
    rw [e] at h
    have c : ∀ (S : Nat → Bool) (b : Bool) (j : Nat), j ≤ n → code (fun k => @ite _ (k = n) (Nat.decEq k n) b (S k)) j = code S j := by
      intro S b j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        have g : (@ite _ (j = n) (Nat.decEq j n) b (S j)) = S j := ite_eq_right (Nat.ne_of_lt hj)
        show cond (@ite _ (j = n) (Nat.decEq j n) b (S j)) _ _ = cond (S j) _ _
        rw [g, ih (Nat.le_of_lt hj)]
    have g : ∀ (S : Nat → Bool) (b : Bool), (@ite _ (n = n) (Nat.decEq n n) b (S n)) = b := fun S b => ite_eq_left rfl
    cases Nat.lt_or_ge m (2 ^ n) with
    | inl l =>
      obtain ⟨S, hS⟩ := code_onto n m l
      refine ⟨fun k => @ite _ (k = n) (Nat.decEq k n) false (S k), ?_⟩
      show cond (@ite _ (n = n) (Nat.decEq n n) false (S n)) _ _ = _
      rw [g, c S false n (Nat.le_refl _)]; exact hS
    | inr l =>
      obtain ⟨q, hq⟩ := Nat.le.dest l
      have hq' : q < 2 ^ n := Nat.lt_of_add_lt_add_left (n := 2 ^ n) (by rw [hq]; exact h)
      obtain ⟨S, hS⟩ := code_onto n q hq'
      refine ⟨fun k => @ite _ (k = n) (Nat.decEq k n) true (S k), ?_⟩
      show cond (@ite _ (n = n) (Nat.decEq n n) true (S n)) _ _ = _
      rw [g, c S true n (Nat.le_refl _)]
      show code S n + 2 ^ n = m
      rw [hS, Nat.add_comm]; exact hq

theorem code_congr {S T : Nat → Bool} : (n : Nat) → (∀ k, k < n → S k = T k) → code S n = code T n
  | 0, _ => rfl
  | n + 1, h => by
    show cond (S n) _ _ = cond (T n) _ _
    rw [h n (Nat.lt_succ_self n), code_congr n fun k hk => h k (Nat.lt_succ_of_lt hk)]

theorem code_inj {S T : Nat → Bool} : (n : Nat) → code S n = code T n → ∀ k, k < n → S k = T k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    have a := code_lt S n
    have b := code_lt T n
    have h : cond (S n) (code S n + 2 ^ n) (code S n) = cond (T n) (code T n + 2 ^ n) (code T n) := h
    have key : S n = T n ∧ code S n = code T n := by
      cases s : S n <;> cases t : T n <;> rw [s, t] at h
      · exact ⟨rfl, h⟩
      · have h : code S n = code T n + 2 ^ n := h
        exact absurd (h ▸ a) (Nat.not_lt_of_ge (Nat.le_add_left _ _))
      · have h : code S n + 2 ^ n = code T n := h
        exact absurd (h.symm ▸ b) (Nat.not_lt_of_ge (Nat.le_add_left _ _))
      · exact ⟨rfl, nat_add_right_cancel h⟩
    cases Nat.lt_or_ge k n with
    | inl l => exact code_inj n key.2 k l
    | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) g]; exact key.1

/-- **Exactly `2^n` parts**: numbered by `code · n`, onto the numbers below `2^n`, equal numbers iff equal parts. -/
theorem part_count (h1 : ¬ K.eqv K.one K.zero) (n : Nat) :
    (∀ S, code S n < 2 ^ n) ∧ (∀ m, m < 2 ^ n → ∃ S, code S n = m) ∧
    ∀ S T, code S n = code T n ↔ ∀ x, K.Part S n x ↔ K.Part T n x := by
  refine ⟨fun S => code_lt S n, code_onto n, fun S T => ⟨fun h x => ?_, fun h => ?_⟩⟩
  · have a := code_inj n h
    exact ⟨K.part_mono n (fun k hk s => (a k hk).symm.trans s) x, K.part_mono n (fun k hk s => (a k hk).trans s) x⟩
  · have a := (K.part_le_iff (K.iter_one_ne h1) S T n).1 fun x => (h x).1
    have b := (K.part_le_iff (K.iter_one_ne h1) T S n).1 fun x => (h x).2
    refine code_congr n fun k hk => ?_
    cases s : S k with
    | true => exact (a k hk s).symm
    | false => cases t : T k with
      | false => rfl
      | true => exact s.symm.trans (b k hk t)

/-- **Complements**: the parts of a choice and of the opposite one share only the copy of the starting ring and generate everything. -/
theorem part_compl (S : Nat → Bool) (n : Nat) :
    (∀ x, K.Part S n x ∧ K.Part (fun k => !S k) n x ↔ K.Part (fun _ => false) n x) ∧
    ∀ {P : CD R n → Prop}, (K.iter n).IsSub P → (∀ x, K.Part S n x → P x) → (∀ x, K.Part (fun k => !S k) n x → P x) → ∀ x, P x :=
  ⟨fun x => ⟨fun p => K.part_mono n (fun k _ s => by revert s; show (S k && !S k) = true → _; cases S k <;> exact fun e => Bool.noConfusion e) x
      ((K.part_and_iff S (fun k => !S k) n x).2 p),
     fun p => ⟨K.part_mono n (fun _ _ s => Bool.noConfusion s) x p, K.part_mono n (fun _ _ s => Bool.noConfusion s) x p⟩⟩,
   fun hP a b x => K.part_or_least S _ n hP a b x (K.part_mono n (fun k _ _ => by show (S k || !S k) = true; cases S k <;> rfl) x (K.part_all n x))⟩

end StarRing

/-! ## The doubling tower of the reals -/

namespace Real

open NumberTheory.Real

/-- The reals with the identity as conjugation. -/
def star : StarRing Real where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  conj x := x
  eqv := Eqv
  refl := eqv_refl
  symm := eqv_symm
  trans := eqv_trans
  add_congr := add_congr
  mul_congr := mul_congr
  neg_congr := neg_congr
  conj_congr h := h
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg
  mul_one := mul_one
  one_mul a := eqv_trans (mul_comm _ _) (mul_one a)
  mul_add := mul_add
  add_mul a b c := eqv_trans (mul_comm _ _)
    (eqv_trans (mul_add c a b) (add_congr (mul_comm _ _) (mul_comm _ _)))
  conj_conj a := eqv_refl a
  conj_add _ _ := eqv_refl _
  conj_mul := mul_comm
  conj_one := eqv_refl _

/-- The reals doubled `n` times: `ℝ, ℂ, ℍ, 𝕆, 𝕊, …` at `n = 0, 1, 2, 3, 4, …`. -/
def cd (n : Nat) : StarRing (CD Real n) := star.iter n

theorem cd_zero : cd 0 = star := rfl
theorem cd_succ (n : Nat) : cd (n + 1) = (cd n).double := rfl

theorem star_comm : star.Comm := mul_comm
theorem star_assoc : star.Assoc := mul_assoc
theorem star_conjTriv : star.ConjTriv := eqv_refl

/-- At level 0 no element squares to `−1` (module 38). -/
theorem cd_zero_no_sqrt_neg_one (x : Real) : ¬ (cd 0).eqv ((cd 0).mul x x) ((cd 0).neg (cd 0).one) :=
  no_sqrt_neg_one x

/-- At every level above 0 the new unit squares to `−1`. -/
theorem cd_ell_mul_ell (n : Nat) :
    (cd (n + 1)).eqv ((cd (n + 1)).mul (cd n).ell (cd n).ell) ((cd (n + 1)).neg (cd (n + 1)).one) :=
  (cd n).ell_mul_ell

/-- `1 ≠ −1` at every level. -/
theorem cd_one_not_eqv_neg_one : (n : Nat) → ¬ (cd n).eqv (cd n).one ((cd n).neg (cd n).one)
  | 0 => one_not_eqv_neg_one
  | n + 1 => fun h => cd_one_not_eqv_neg_one n h.1

/-- `1 ≠ 0` at every level. -/
theorem cd_one_not_eqv_zero : (n : Nat) → ¬ (cd n).eqv (cd n).one (cd n).zero
  | 0 => fun h => zero_ne_one (eqv_symm h)
  | n + 1 => fun h => cd_one_not_eqv_zero n h.1

/-- Level 1 is commutative. -/
theorem cd_one_comm : (cd 1).Comm := (star.double_comm_iff).2 ⟨star_comm, star_conjTriv⟩

/-- Level 1 is associative. -/
theorem cd_one_assoc : (cd 1).Assoc := (star.double_assoc_iff).2 ⟨star_assoc, star_comm⟩

/-- No level above 0 has trivial conjugation: `ℓ* = −ℓ ≠ ℓ`. -/
theorem cd_not_conjTriv (n : Nat) : ¬ (cd (n + 1)).ConjTriv := fun h =>
  -- `ℓ* = ℓ` gives `−1 = 1` in the second coordinate
  cd_one_not_eqv_neg_one n ((cd n).symm (h (cd n).ell).2)

/-- Level 2 is associative. -/
theorem cd_two_assoc : (cd 2).Assoc := ((cd 1).double_assoc_iff).2 ⟨cd_one_assoc, cd_one_comm⟩

/-- No level above 1 is commutative. -/
theorem cd_not_comm (n : Nat) : ¬ (cd (n + 2)).Comm := fun h =>
  cd_not_conjTriv n (((cd (n + 1)).double_comm_iff).1 h).2

/-- **The tower of the reals is a lattice of doublings**: at every level the parts are ordered as the choices, meet in the part of the
shared choices, generate the part of the joined ones, and are copies of the levels that count their choices. -/
theorem cd_lattice (n : Nat) (S T : Nat → Bool) :
    ((∀ x, star.Part S n x → star.Part T n x) ↔ ∀ k, k < n → S k = true → T k = true) ∧
    (∀ x, star.Part (fun k => S k && T k) n x ↔ star.Part S n x ∧ star.Part T n x) ∧
    ((cd n).IsSub (star.Part (fun k => S k || T k) n) ∧
      (∀ x, star.Part S n x ∨ star.Part T n x → star.Part (fun k => S k || T k) n x) ∧ ∀ P, (cd n).IsSub P → (∀ x, star.Part S n x → P x) →
      (∀ x, star.Part T n x → P x) → ∀ x, star.Part (fun k => S k || T k) n x → P x) ∧
    star.Copy (StarRing.chosen S n) n (star.Part S n) :=
  ⟨star.part_le_iff cd_one_not_eqv_zero S T n, star.part_and_iff S T n,
   ⟨star.part_isSub _ n, fun x h => h.elim (star.part_le_or S T n x).1 (star.part_le_or S T n x).2, fun _ hP hS hT => star.part_or_least S T n hP hS hT⟩, star.part_copy S n⟩

/-- No level above 2 is associative. -/
theorem cd_not_assoc (n : Nat) : ¬ (cd (n + 3)).Assoc := fun h =>
  cd_not_comm n (((cd (n + 2)).double_assoc_iff).1 h).2

end Real

end Geometry
