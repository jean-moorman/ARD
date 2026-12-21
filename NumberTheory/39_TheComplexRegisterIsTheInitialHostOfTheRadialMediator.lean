import NumberTheory.«38_TheRadialMediatorForcesTheComplexRegister»

/-!
# 39 — The complex register is the initial host of the radial mediator

`Ring.NCRing` is an associative ring with `1` up to a relation, not necessarily commutative; every
`Ring.CRing` is one (`Ring.CRing.toNCRing`). A ring map (`Ring.Hom`) respects the relations, sums,
products and `1`; it then also respects `0` and negation (`Ring.Hom.map_zero`,
`Ring.Hom.map_neg`). Fix such a ring `K` on `R` with a ring map `f` from the reals
(`Real.ring`).

* **Hosts.** A geometric mean of `f φ` and `f ψ` in `K` is exactly a square root of `−1`
  (`Cpx.mid_phi_psi_iff_mul_self`), since `φ ψ = −1` (module 38).
* **Existence.** For `m` with `m · m = −1` such that `m` commutes with every `f x`,
  `Cpx.lift K f m` sends `a + b i` to `f a + f b · m`; it is a ring map (`Cpx.liftHom`) extending
  `f` (`Cpx.lift_ofReal`) and sending `i` to `m` (`Cpx.lift_i`).
* **The commuting condition is necessary.** The complex register is commutative, so every ring
  map out of it that extends `f` and sends `i` to `m` makes `m` commute with every `f x`
  (`Cpx.commutes_of_hom`). Hence such a map exists exactly when `m` commutes with the reals
  (`Cpx.exists_hom_iff_commutes`). In a commutative `K` it always does.
* **Uniqueness.** Every point is `a + b i` (`Cpx.eqv_add_mul_i`), so every ring map
  `Cpx → R` extending `f` and sending `i` to `m` agrees with `Cpx.lift K f m` at every point, up to
  the relation of `K` (`Cpx.eqv_lift_of_extends`).
* **Injectivity.** When `K` is nontrivial (`¬ 1 ≈ 0`), `Cpx.lift K f m` reflects the relation
  (`Cpx.lift_injective`). If `f a + f b · m ≈ 0`, then `f (a² + b²) ≈ 0`; were `a` or `b` apart
  from `0`, `a² + b²` would be positive, hence invertible, and `1 ≈ 0` would follow. So neither is
  apart from `0`, and by tightness (module 34) both equal `0`. No decision on reals is used.
* **Initiality** (`Cpx.initial_host`): the three together; for commutative hosts,
  `Cpx.initial_host_of_comm`.
* **Every ring map from `Cpx` picks a mean** (`Cpx.Hom.mid_map_i`). When the means are exactly
  `j` and `−j`, there are exactly two ring maps over `f`, and in a nontrivial host they differ
  (`Cpx.hom_cases`, `Cpx.lift_neg_ne`). In the complex register itself the ring maps fixing the
  reals are exactly the identity and conjugation (`Cpx.hom_over_reals_cases`).
* **A noncommutative host: the quaternions** (`Quat`, Hamilton's product, `Quat.ring`). The
  reals are central (`Quat.ofReal_mul_comm`), `i j` and `j i` differ (`Quat.not_mul_comm_i_j`),
  and `i`, `j`, `k` are three pairwise different means of `φ` and `ψ`, each the image of `i` under
  an injective ring map from the complex register over the reals
  (`Quat.three_embeddings`): in a noncommutative host the mean is not two-fold.

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v

namespace Ring

/-- An associative ring with `1` up to a relation, not necessarily commutative. -/
structure NCRing (R : Type u) where
  eqv : R → R → Prop
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c
  add_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (add a b) (add a' b')
  mul_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (mul a b) (mul a' b')
  neg_congr : ∀ {a a'}, eqv a a' → eqv (neg a) (neg a')
  add_assoc : ∀ a b c, eqv (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, eqv (add a b) (add b a)
  add_zero : ∀ a, eqv (add a zero) a
  add_neg : ∀ a, eqv (add a (neg a)) zero
  mul_assoc : ∀ a b c, eqv (mul (mul a b) c) (mul a (mul b c))
  mul_one : ∀ a, eqv (mul a one) a
  one_mul : ∀ a, eqv (mul one a) a
  mul_add : ∀ a b c, eqv (mul a (add b c)) (add (mul a b) (mul a c))
  add_mul : ∀ a b c, eqv (mul (add a b) c) (add (mul a c) (mul b c))

/-- Every commutative ring up to a relation is a ring up to a relation. -/
def CRing.toNCRing {R : Type u} (K : CRing R) : NCRing R where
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
  mul_assoc := K.mul_assoc
  mul_one := K.mul_one
  one_mul := K.one_mul
  mul_add := K.mul_add
  add_mul := K.add_mul

namespace NCRing

variable {R : Type u} (K : NCRing R)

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

/-- If `a + b = 0` then `b = −a`. -/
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
  K.symm (K.neg_unique (K.trans (K.add_add_add_comm a b _ _)
    (K.trans (K.add_congr (K.add_neg a) (K.add_neg b)) (K.add_zero _))))

theorem mul_zero (a : R) : K.eqv (K.mul a K.zero) K.zero :=
  K.eqv_zero_of_eqv_add_self
    (K.trans (K.mul_congr (K.refl a) (K.symm (K.add_zero K.zero))) (K.mul_add a K.zero K.zero))

theorem zero_mul (a : R) : K.eqv (K.mul K.zero a) K.zero :=
  K.eqv_zero_of_eqv_add_self
    (K.trans (K.mul_congr (K.symm (K.add_zero K.zero)) (K.refl a)) (K.add_mul K.zero K.zero a))

theorem neg_mul_left (a b : R) : K.eqv (K.mul (K.neg a) b) (K.neg (K.mul a b)) :=
  K.neg_unique (K.trans (K.symm (K.add_mul a (K.neg a) b))
    (K.trans (K.mul_congr (K.add_neg a) (K.refl b)) (K.zero_mul b)))

theorem neg_mul_right (a b : R) : K.eqv (K.mul a (K.neg b)) (K.neg (K.mul a b)) :=
  K.neg_unique (K.trans (K.symm (K.mul_add a b (K.neg b)))
    (K.trans (K.mul_congr (K.refl a) (K.add_neg b)) (K.mul_zero a)))

theorem neg_mul_neg (a b : R) : K.eqv (K.mul (K.neg a) (K.neg b)) (K.mul a b) :=
  K.trans (K.neg_mul_left a _) (K.trans (K.neg_congr (K.neg_mul_right a b)) (K.neg_neg _))

/-- If `a − b = 0` then `a = b`. -/
theorem eqv_of_add_neg_eqv_zero {a b : R} (h : K.eqv (K.add a (K.neg b)) K.zero) : K.eqv a b :=
  K.trans (K.symm (K.neg_neg a))
    (K.trans (K.neg_congr (K.symm (K.neg_unique h))) (K.neg_neg b))

/-- If `m c = c m`, then `(b m) c = (b c) m`. -/
theorem mul_mul_swap {b c m : R} (hc : K.eqv (K.mul m c) (K.mul c m)) :
    K.eqv (K.mul (K.mul b m) c) (K.mul (K.mul b c) m) :=
  K.trans (K.mul_assoc b m c)
    (K.trans (K.mul_congr (K.refl b) hc) (K.symm (K.mul_assoc b c m)))

/-- If `m d = d m` and `m m = −1`, then `(b m)(d m) = −(b d)`. -/
theorem mul_mul_mul_sq {b d m : R} (hd : K.eqv (K.mul m d) (K.mul d m))
    (hm : K.eqv (K.mul m m) (K.neg K.one)) :
    K.eqv (K.mul (K.mul b m) (K.mul d m)) (K.neg (K.mul b d)) :=
  -- (b m)(d m) = b (m (d m)) = b ((m d) m) = b ((d m) m) = b (d (m m)) = b (d (−1)) = −(b d)
  K.trans (K.mul_assoc b m (K.mul d m))
    (K.trans (K.mul_congr (K.refl b)
        (K.trans (K.symm (K.mul_assoc m d m))
          (K.trans (K.mul_congr hd (K.refl m))
            (K.trans (K.mul_assoc d m m)
              (K.trans (K.mul_congr (K.refl d) hm)
                (K.trans (K.neg_mul_right d K.one) (K.neg_congr (K.mul_one d))))))))
      (K.neg_mul_right b d))

end NCRing

/-- A map between rings up to relations that respects the relations, sums, products and `1`. -/
structure Hom {R : Type u} {S : Type v} (K : NCRing R) (L : NCRing S) where
  toFun : R → S
  map_eqv : ∀ {a b : R}, K.eqv a b → L.eqv (toFun a) (toFun b)
  map_add : ∀ a b : R, L.eqv (toFun (K.add a b)) (L.add (toFun a) (toFun b))
  map_mul : ∀ a b : R, L.eqv (toFun (K.mul a b)) (L.mul (toFun a) (toFun b))
  map_one : L.eqv (toFun K.one) L.one

namespace Hom

variable {R : Type u} {S : Type v} {K : NCRing R} {L : NCRing S} (f : Hom K L)

/-- A ring map sends `0` to `0`. -/
theorem map_zero : L.eqv (f.toFun K.zero) L.zero :=
  L.eqv_zero_of_eqv_add_self
    (L.trans (f.map_eqv (K.symm (K.add_zero K.zero))) (f.map_add K.zero K.zero))

/-- A ring map sends negatives to negatives. -/
theorem map_neg (a : R) : L.eqv (f.toFun (K.neg a)) (L.neg (f.toFun a)) :=
  L.neg_unique (L.trans (L.symm (f.map_add a (K.neg a)))
    (L.trans (f.map_eqv (K.add_neg a)) f.map_zero))

end Hom

end Ring

namespace Real

/-- The reals as a ring up to equality. -/
def ring : Ring.NCRing Real := cring.toNCRing

/-- A real apart from `0` has a positive square. -/
theorem pos_mul_self_of_apart_zero {x : Real} (h : Apart x zero) : Pos (mul x x) :=
  h.elim
    (fun hlt =>
      have hp : Pos (neg x) := pos_congr (Ring.CRing.zero_add cring (neg x)) hlt
      pos_congr (Ring.CRing.neg_mul_neg cring x x) (pos_mul hp hp))
    (fun hgt =>
      have hp : Pos x := (pos_iff_lt x).2 hgt
      pos_mul hp hp)

/-- `(1 + 1) · ½ = 1`. -/
theorem two_mul_half : Eqv (mul (add one one) (ofRat SFrac.half)) one :=
  let h2 := ofRat SFrac.half
  have zh : Eqv (add (add h2 h2) (neg one)) zero := eqv_of_pointwise fun _ => rfl
  eqv_trans (Ring.eqv_of_check cring (Ring.env cring [h2]) ((1 + 1) * Ring.v 0)
      (Ring.v 0 + Ring.v 0) rfl)
    (Ring.CRing.eqv_of_add_neg_eqv_zero cring zh)

/-- `1` and `−1` are different reals. -/
theorem one_not_eqv_neg_one : ¬ Eqv one (neg one) := fun h =>
  -- 1 + 1 = −1 + 1 = 0, so 1 = (1 + 1) · ½ = 0
  have h2 : Eqv (add one one) zero :=
    eqv_trans (add_congr h (eqv_refl one)) (eqv_trans (add_comm _ _) (add_neg one))
  zero_ne_one (eqv_symm (eqv_trans (eqv_symm two_mul_half)
    (eqv_trans (mul_congr h2 (eqv_refl _)) (Ring.CRing.zero_mul cring _))))

end Real

/-- In a ring with a ring map from the reals, `1 + 1` is not `0` unless `1` is. -/
theorem Ring.Hom.not_two_eqv_zero {R : Type u} {K : Ring.NCRing R} (f : Ring.Hom Real.ring K)
    (hK : ¬ K.eqv K.one K.zero) : ¬ K.eqv (K.add K.one K.one) K.zero := fun htwo =>
  -- 1 = f 1 = f ((1 + 1) ½) = f (1 + 1) f ½ = (1 + 1) f ½ = 0
  let h2r := Real.ofRat SFrac.half
  have hf2 : K.eqv (f.toFun (Real.add Real.one Real.one)) (K.add K.one K.one) :=
    K.trans (f.map_add Real.one Real.one) (K.add_congr f.map_one f.map_one)
  hK (K.trans (K.symm f.map_one)
    (K.trans (f.map_eqv (a := Real.one) (b := Real.mul (Real.add Real.one Real.one) h2r)
        (Real.eqv_symm Real.two_mul_half))
      (K.trans (f.map_mul (Real.add Real.one Real.one) h2r)
        (K.trans (K.mul_congr (K.trans hf2 htwo) (K.refl _)) (K.zero_mul _)))))

namespace Cpx

/-- The complex register as a ring up to equality. -/
def ring : Ring.NCRing Cpx := cring.toNCRing

/-- The reals, on the line, as a ring map into the complex register. -/
def ofRealHom : Ring.Hom Real.ring ring where
  toFun := ofReal
  map_eqv h := ⟨h, Real.eqv_refl _⟩
  map_add _ _ := ⟨Real.eqv_refl _, Real.eqv_symm (Real.add_zero Real.zero)⟩
  map_mul x y := ofReal_mul x y
  map_one := eqv_refl one

/-- `ofRealHom` is `ofReal`. -/
theorem ofRealHom_toFun (x : Real) : ofRealHom.toFun x = ofReal x := rfl

/-- Every point is `a + b i`. -/
theorem eqv_add_mul_i (z : Cpx) : Eqv z (add (ofReal z.re) (mul (ofReal z.im) i)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (Ring.v 0)
      (Ring.v 0 + (Ring.v 1 * 0 - 0 * 1)) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (Ring.v 1)
      (0 + (Ring.v 1 * 1 + 0 * 0)) rfl⟩

/-- `ofReal (−1)` is `−1`. -/
theorem ofReal_neg_one : Eqv (ofReal (Real.neg Real.one)) (neg one) :=
  ⟨Real.eqv_refl _, Real.eqv_symm (Ring.CRing.neg_zero Real.cring)⟩

section Lift

variable {R : Type u} (K : Ring.NCRing R) (f : Ring.Hom Real.ring K) (m : R)

/-- In a ring with a ring map `f` from the reals, a geometric mean of `f φ` and `f ψ` is exactly
a square root of `−1`. -/
theorem mid_phi_psi_iff_mul_self :
    Mid K.eqv K.mul (f.toFun Real.phi) (f.toFun Real.psi) m ↔
      K.eqv (K.mul m m) (K.neg K.one) :=
  -- Explicit arguments: inferring them could make the elaborator unfold `Real.phi`.
  have e : K.eqv (K.mul (f.toFun Real.phi) (f.toFun Real.psi)) (K.neg K.one) :=
    K.trans (K.symm (f.map_mul Real.phi Real.psi))
      (K.trans (f.map_eqv (a := Real.mul Real.phi Real.psi) (b := Real.neg Real.one)
          Real.phi_mul_psi)
        (K.trans (f.map_neg Real.one) (K.neg_congr f.map_one)))
  ⟨fun h => K.trans h e, fun h => K.trans h (K.symm e)⟩

/-- `a + b i ↦ f a + f b · m`. -/
def lift (z : Cpx) : R := K.add (f.toFun z.re) (K.mul (f.toFun z.im) m)

/-- `lift K f m z` unfolds to `f a + f b · m`. -/
theorem lift_def (z : Cpx) : lift K f m z = K.add (f.toFun z.re) (K.mul (f.toFun z.im) m) := rfl

/-- `lift` extends `f`. -/
theorem lift_ofReal (x : Real) : K.eqv (lift K f m (ofReal x)) (f.toFun x) :=
  K.trans (K.add_congr (K.refl _) (K.trans (K.mul_congr f.map_zero (K.refl m)) (K.zero_mul m)))
    (K.add_zero _)

/-- `lift` sends `i` to `m`. -/
theorem lift_i : K.eqv (lift K f m i) m :=
  K.trans (K.add_congr f.map_zero (K.mul_congr f.map_one (K.refl m)))
    (K.trans (K.zero_add _) (K.one_mul m))

/-- `lift` respects the relations. -/
theorem lift_congr {z w : Cpx} (h : Eqv z w) : K.eqv (lift K f m z) (lift K f m w) :=
  K.add_congr (f.map_eqv h.1) (K.mul_congr (f.map_eqv h.2) (K.refl m))

/-- `lift` sends sums to sums. -/
theorem lift_add (z w : Cpx) :
    K.eqv (lift K f m (add z w)) (K.add (lift K f m z) (lift K f m w)) :=
  -- (A + C) + (B + D) m = (A + C) + (B m + D m) = (A + B m) + (C + D m)
  K.trans (K.add_congr (f.map_add z.re w.re)
      (K.trans (K.mul_congr (f.map_add z.im w.im) (K.refl m)) (K.add_mul _ _ m)))
    (K.add_add_add_comm _ _ _ _)

/-- When `m · m = −1` and `m` commutes with the reals, `lift` sends products to products. -/
theorem lift_mul (hm : K.eqv (K.mul m m) (K.neg K.one))
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x))) (z w : Cpx) :
    K.eqv (lift K f m (mul z w)) (K.mul (lift K f m z) (lift K f m w)) :=
  let A := f.toFun z.re
  let B := f.toFun z.im
  let C := f.toFun w.re
  let D := f.toFun w.im
  have hre : K.eqv (f.toFun (Real.add (Real.mul z.re w.re) (Real.neg (Real.mul z.im w.im))))
      (K.add (K.mul A C) (K.neg (K.mul B D))) :=
    K.trans (f.map_add (Real.mul z.re w.re) (Real.neg (Real.mul z.im w.im)))
      (K.add_congr (f.map_mul z.re w.re)
        (K.trans (f.map_neg (Real.mul z.im w.im)) (K.neg_congr (f.map_mul z.im w.im))))
  have him : K.eqv (f.toFun (Real.add (Real.mul z.re w.im) (Real.mul z.im w.re)))
      (K.add (K.mul A D) (K.mul B C)) :=
    K.trans (f.map_add (Real.mul z.re w.im) (Real.mul z.im w.re))
      (K.add_congr (f.map_mul z.re w.im) (f.map_mul z.im w.re))
  -- (A + B m)(C + D m) = (A C + (A D) m) + ((B C) m + −(B D))
  have hexp : K.eqv (K.mul (lift K f m z) (lift K f m w))
      (K.add (K.add (K.mul A C) (K.mul (K.mul A D) m))
        (K.add (K.mul (K.mul B C) m) (K.neg (K.mul B D)))) :=
    K.trans (K.add_mul A (K.mul B m) (K.add C (K.mul D m)))
      (K.add_congr
        (K.trans (K.mul_add A C (K.mul D m))
          (K.add_congr (K.refl _) (K.symm (K.mul_assoc A D m))))
        (K.trans (K.mul_add (K.mul B m) C (K.mul D m))
          (K.add_congr (K.mul_mul_swap (K.symm (hc w.re)))
            (K.mul_mul_mul_sq (K.symm (hc w.im)) hm))))
  -- … = (A C + −(B D)) + (A D + B C) m
  have hre' : K.eqv (K.add (K.add (K.mul A C) (K.mul (K.mul A D) m))
        (K.add (K.mul (K.mul B C) m) (K.neg (K.mul B D))))
      (K.add (K.add (K.mul A C) (K.neg (K.mul B D))) (K.mul (K.add (K.mul A D) (K.mul B C)) m)) :=
    K.trans (K.add_congr (K.refl _) (K.add_comm _ _))
      (K.trans (K.add_add_add_comm _ _ _ _)
        (K.add_congr (K.refl _) (K.symm (K.add_mul _ _ m))))
  K.trans (K.add_congr hre (K.mul_congr him (K.refl m)))
    (K.symm (K.trans hexp hre'))

/-- When `m · m = −1` and `m` commutes with the reals, `lift` is a ring map. -/
def liftHom (hm : K.eqv (K.mul m m) (K.neg K.one))
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x))) : Ring.Hom ring K where
  toFun := lift K f m
  map_eqv h := lift_congr K f m h
  map_add := lift_add K f m
  map_mul := lift_mul K f m hm hc
  map_one := K.trans (lift_ofReal K f m Real.one) f.map_one

/-- `liftHom` is `lift`. -/
theorem liftHom_toFun (hm : K.eqv (K.mul m m) (K.neg K.one))
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x))) (z : Cpx) :
    (liftHom K f m hm hc).toFun z = lift K f m z := rfl

/-- Every ring map `Cpx → R` that extends `f` and sends `i` to `m` agrees with `lift K f m`. -/
theorem eqv_lift_of_extends (h : Ring.Hom ring K)
    (hf : ∀ x, K.eqv (h.toFun (ofReal x)) (f.toFun x)) (hi : K.eqv (h.toFun i) m) (z : Cpx) :
    K.eqv (h.toFun z) (lift K f m z) :=
  K.trans (h.map_eqv (eqv_add_mul_i z))
    (K.trans (h.map_add (ofReal z.re) (mul (ofReal z.im) i))
      (K.add_congr (hf z.re)
        (K.trans (h.map_mul (ofReal z.im) i) (K.mul_congr (hf z.im) hi))))

/-- The complex register is commutative, so a ring map out of it that extends `f` and sends `i`
to `m` makes `m` commute with every `f x`. -/
theorem commutes_of_hom (h : Ring.Hom ring K)
    (hf : ∀ x, K.eqv (h.toFun (ofReal x)) (f.toFun x)) (hi : K.eqv (h.toFun i) m) (x : Real) :
    K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x)) :=
  K.trans (K.mul_congr (K.symm (hf x)) (K.symm hi))
    (K.trans (K.symm (h.map_mul (ofReal x) i))
      (K.trans (h.map_eqv (mul_comm (ofReal x) i))
        (K.trans (h.map_mul i (ofReal x)) (K.mul_congr hi (hf x)))))

/-- If `m · m = −1`, `K` is nontrivial and `lift K f m z ≈ 0`, then `z ≈ 0`. -/
theorem eqv_zero_of_lift_eqv_zero (hm : K.eqv (K.mul m m) (K.neg K.one))
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x)))
    (hK : ¬ K.eqv K.one K.zero) {z : Cpx} (hz : K.eqv (lift K f m z) K.zero) : Eqv z zero :=
  let A := f.toFun z.re
  let B := f.toFun z.im
  let n := Real.add (Real.mul z.re z.re) (Real.mul z.im z.im)
  -- A = −(B m), so A A = (B m)(B m) = −(B B), and f (a² + b²) = A A + B B = 0
  have hA : K.eqv A (K.neg (K.mul B m)) := K.neg_unique (K.trans (K.add_comm _ _) hz)
  have hAA : K.eqv (K.mul A A) (K.neg (K.mul B B)) :=
    K.trans (K.mul_congr hA hA)
      (K.trans (K.neg_mul_neg _ _) (K.mul_mul_mul_sq (K.symm (hc z.im)) hm))
  have hfn : K.eqv (f.toFun n) K.zero :=
    K.trans (f.map_add (Real.mul z.re z.re) (Real.mul z.im z.im))
      (K.trans (K.add_congr (K.trans (f.map_mul z.re z.re) hAA) (f.map_mul z.im z.im))
        (K.trans (K.add_comm _ _) (K.add_neg _)))
  -- a² + b² is not positive: an inverse would give 1 = f 1 = f (n c) = f n · f c = 0
  have hnot : ¬ Real.Pos n := fun hp =>
    let ⟨c, hc'⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt n).1 hp))
    hK (K.trans (K.symm f.map_one)
      (K.trans (f.map_eqv (a := Real.one) (b := Real.mul n c) (Real.eqv_symm hc'))
        (K.trans (f.map_mul n c) (K.trans (K.mul_congr hfn (K.refl _)) (K.zero_mul _)))))
  ⟨Real.eqv_of_not_apart fun ha =>
      hnot (Real.pos_add_nonneg (Real.pos_mul_self_of_apart_zero ha) (Real.nonNeg_mul_self z.im)),
   Real.eqv_of_not_apart fun hb =>
      hnot (Real.pos_congr (Real.add_comm _ _)
        (Real.pos_add_nonneg (Real.pos_mul_self_of_apart_zero hb) (Real.nonNeg_mul_self z.re)))⟩

/-- If `m · m = −1`, `m` commutes with the reals and `K` is nontrivial, `lift K f m` reflects the
relation. -/
theorem lift_injective (hm : K.eqv (K.mul m m) (K.neg K.one))
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x))) (hK : ¬ K.eqv K.one K.zero)
    {z w : Cpx} (h : K.eqv (lift K f m z) (lift K f m w)) : Eqv z w :=
  have h0 : K.eqv (lift K f m (add z (neg w))) K.zero :=
    K.trans (lift_add K f m z (neg w))
      (K.trans (K.add_congr h ((liftHom K f m hm hc).map_neg w)) (K.add_neg _))
  ring.eqv_of_add_neg_eqv_zero (eqv_zero_of_lift_eqv_zero K f m hm hc hK h0)

/-- A ring map from the complex register extending `f` and sending `i` to a geometric mean `m`
of `f φ` and `f ψ` exists exactly when `m` commutes with the reals. -/
theorem exists_hom_iff_commutes (hm : Mid K.eqv K.mul (f.toFun Real.phi) (f.toFun Real.psi) m) :
    (∃ g : Ring.Hom ring K, (∀ x, K.eqv (g.toFun (ofReal x)) (f.toFun x)) ∧ K.eqv (g.toFun i) m) ↔
      ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x)) :=
  ⟨fun ⟨g, hf, hi⟩ => commutes_of_hom K f m g hf hi,
   fun hc => ⟨liftHom K f m ((mid_phi_psi_iff_mul_self K f m).1 hm) hc, lift_ofReal K f m,
     lift_i K f m⟩⟩

/-- **Initiality.** For a ring map `f` from the reals and a geometric mean `m` of `f φ` and `f ψ`
that commutes with the reals, there is a ring map `g : Cpx → R` extending `f` and sending `i` to
`m`; every ring map with these two properties agrees with `g` at every point; and if `K` is
nontrivial, `g` reflects the relation. -/
theorem initial_host (hm : Mid K.eqv K.mul (f.toFun Real.phi) (f.toFun Real.psi) m)
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x))) :
    ∃ g : Ring.Hom ring K,
      (∀ x, K.eqv (g.toFun (ofReal x)) (f.toFun x)) ∧ K.eqv (g.toFun i) m ∧
      (∀ h : Ring.Hom ring K, (∀ x, K.eqv (h.toFun (ofReal x)) (f.toFun x)) →
        K.eqv (h.toFun i) m → ∀ z, K.eqv (h.toFun z) (g.toFun z)) ∧
      (¬ K.eqv K.one K.zero → ∀ z w, K.eqv (g.toFun z) (g.toFun w) → Eqv z w) :=
  have hm' := (mid_phi_psi_iff_mul_self K f m).1 hm
  ⟨liftHom K f m hm' hc, lift_ofReal K f m, lift_i K f m,
   fun h hf hi => eqv_lift_of_extends K f m h hf hi,
   fun hK _ _ => lift_injective K f m hm' hc hK⟩

end Lift

/-- **Initiality among commutative hosts**, where every element commutes with the reals. -/
theorem initial_host_of_comm {R : Type u} (K : Ring.CRing R) (f : Ring.Hom Real.ring K.toNCRing)
    (m : R) (hm : Mid K.eqv K.mul (f.toFun Real.phi) (f.toFun Real.psi) m) :
    ∃ g : Ring.Hom ring K.toNCRing,
      (∀ x, K.eqv (g.toFun (ofReal x)) (f.toFun x)) ∧ K.eqv (g.toFun i) m ∧
      (∀ h : Ring.Hom ring K.toNCRing, (∀ x, K.eqv (h.toFun (ofReal x)) (f.toFun x)) →
        K.eqv (h.toFun i) m → ∀ z, K.eqv (h.toFun z) (g.toFun z)) ∧
      (¬ K.eqv K.one K.zero → ∀ z w, K.eqv (g.toFun z) (g.toFun w) → Eqv z w) :=
  initial_host K.toNCRing f m hm fun x => K.mul_comm (f.toFun x) m

/-! ## Every ring map from the complex register picks a mean -/

section Maps

variable {R : Type u} (K : Ring.NCRing R)

/-- A ring map from the complex register sends `i` to a square root of `−1`. -/
theorem Hom.map_i_mul_self (h : Ring.Hom ring K) :
    K.eqv (K.mul (h.toFun i) (h.toFun i)) (K.neg K.one) :=
  K.trans (K.symm (h.map_mul i i))
    (K.trans (h.map_eqv (eqv_trans i_mul_i ofReal_neg_one))
      (K.trans (h.map_neg one) (K.neg_congr h.map_one)))

/-- A ring map `h` from the complex register restricts to a ring map from the reals. -/
def Hom.restrict (h : Ring.Hom ring K) : Ring.Hom Real.ring K :=
  ⟨fun x => h.toFun (ofReal x), fun e => h.map_eqv (ofRealHom.map_eqv e),
   fun x y => K.trans (h.map_eqv (ofRealHom.map_add x y)) (h.map_add (ofReal x) (ofReal y)),
   fun x y => K.trans (h.map_eqv (ofRealHom.map_mul x y)) (h.map_mul (ofReal x) (ofReal y)),
   h.map_one⟩

/-- A ring map `h` from the complex register sends `i` to a geometric mean of the images of
`φ` and `ψ`. -/
theorem Hom.mid_map_i (h : Ring.Hom ring K) :
    Mid K.eqv K.mul (h.toFun (ofReal Real.phi)) (h.toFun (ofReal Real.psi)) (h.toFun i) :=
  (mid_phi_psi_iff_mul_self K (Hom.restrict K h) (h.toFun i)).2 (Hom.map_i_mul_self K h)

/-- In a nontrivial ring with a ring map from the reals, no square root `m` of `−1` is related to
`−m`. -/
theorem not_eqv_neg_of_mul_self (f : Ring.Hom Real.ring K) (hK : ¬ K.eqv K.one K.zero) {m : R}
    (hm : K.eqv (K.mul m m) (K.neg K.one)) : ¬ K.eqv m (K.neg m) := fun e =>
  -- m = −m gives (m + m) m = 0 and (m + m) m = −(1 + 1), so 1 + 1 = 0
  have h0 : K.eqv (K.mul (K.add m m) m) K.zero :=
    K.trans (K.mul_congr (K.trans (K.add_congr (K.refl m) e) (K.add_neg m)) (K.refl m))
      (K.zero_mul m)
  have h2 : K.eqv (K.mul (K.add m m) m) (K.neg (K.add K.one K.one)) :=
    K.trans (K.add_mul m m m) (K.trans (K.add_congr hm hm) (K.symm (K.neg_add K.one K.one)))
  f.not_two_eqv_zero hK
    (K.trans (K.symm (K.neg_neg _)) (K.trans (K.neg_congr (K.trans (K.symm h2) h0)) K.neg_zero))

/-- If `m` commutes with the reals, so does `−m`. -/
theorem commutes_neg (f : Ring.Hom Real.ring K) {m : R}
    (hc : ∀ x, K.eqv (K.mul (f.toFun x) m) (K.mul m (f.toFun x))) (x : Real) :
    K.eqv (K.mul (f.toFun x) (K.neg m)) (K.mul (K.neg m) (f.toFun x)) :=
  K.trans (K.neg_mul_right _ _) (K.trans (K.neg_congr (hc x)) (K.symm (K.neg_mul_left _ _)))

/-- If `j` and `−j` are the only geometric means of `f φ` and `f ψ`, every ring map from the
complex register extending `f` agrees at every point with `lift K f j` or with
`lift K f (−j)`. -/
theorem hom_cases (f : Ring.Hom Real.ring K) (j : R)
    (hj : ∀ m, Mid K.eqv K.mul (f.toFun Real.phi) (f.toFun Real.psi) m ↔
      K.eqv m j ∨ K.eqv m (K.neg j))
    (h : Ring.Hom ring K) (hf : ∀ x, K.eqv (h.toFun (ofReal x)) (f.toFun x)) :
    (∀ z, K.eqv (h.toFun z) (lift K f j z)) ∨ (∀ z, K.eqv (h.toFun z) (lift K f (K.neg j) z)) :=
  ((hj (h.toFun i)).1 ((mid_phi_psi_iff_mul_self K f (h.toFun i)).2 (Hom.map_i_mul_self K h))).elim
    (fun hi => Or.inl (eqv_lift_of_extends K f j h hf hi))
    (fun hi => Or.inr (eqv_lift_of_extends K f (K.neg j) h hf hi))

/-- For a square root `j` of `−1` in a nontrivial `K`, `−j` is one too, and `lift K f j` and
`lift K f (−j)` differ at `i`. -/
theorem lift_neg_ne (f : Ring.Hom Real.ring K) (hK : ¬ K.eqv K.one K.zero) {j : R}
    (hj : K.eqv (K.mul j j) (K.neg K.one)) :
    K.eqv (K.mul (K.neg j) (K.neg j)) (K.neg K.one) ∧
      ¬ K.eqv (lift K f j i) (lift K f (K.neg j) i) :=
  ⟨K.trans (K.neg_mul_neg j j) hj, fun e =>
    not_eqv_neg_of_mul_self K f hK hj
      (K.trans (K.symm (lift_i K f j)) (K.trans e (lift_i K f (K.neg j))))⟩

end Maps

/-! ## The ring maps of the complex register fixing the reals -/

/-- Conjugation: `a + b i ↦ a − b i`. -/
def conj (z : Cpx) : Cpx := ⟨z.re, Real.neg z.im⟩

/-- `conj z` unfolds to `⟨z.re, −z.im⟩`. -/
theorem conj_def (z : Cpx) : conj z = ⟨z.re, Real.neg z.im⟩ := rfl

/-- `lift` with `i` is the identity. -/
theorem lift_ofRealHom_i (z : Cpx) : Eqv (lift ring ofRealHom i z) z :=
  eqv_symm (eqv_add_mul_i z)

/-- `lift` with `−i` is conjugation. -/
theorem lift_ofRealHom_neg_i (z : Cpx) : Eqv (lift ring ofRealHom (neg i) z) (conj z) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
      (Ring.v 0 + (Ring.v 1 * (-0) - 0 * (-1))) (Ring.v 0) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im])
      (0 + (Ring.v 1 * (-1) + 0 * (-0))) (-Ring.v 1) rfl⟩

/-- `i · i = −1` in the complex register as a ring. -/
theorem i_mul_i_neg_one : Eqv (mul i i) (neg one) := eqv_trans i_mul_i ofReal_neg_one

/-- Conjugation is a ring map fixing the reals. -/
def conjHom : Ring.Hom ring ring :=
  liftHom ring ofRealHom (neg i) (eqv_trans neg_i_mul_neg_i i_mul_i_neg_one)
    (commutes_neg ring ofRealHom fun x => mul_comm (ofReal x) i)

/-- `conjHom` agrees with `conj`. -/
theorem conjHom_eqv (z : Cpx) : Eqv (conjHom.toFun z) (conj z) := lift_ofRealHom_neg_i z

/-- The ring maps of the complex register that fix the reals are exactly the identity and
conjugation, up to agreement at every point; the two differ at `i`. -/
theorem hom_over_reals_cases (h : Ring.Hom ring ring)
    (hf : ∀ x, Eqv (h.toFun (ofReal x)) (ofReal x)) :
    ((∀ z, Eqv (h.toFun z) z) ∨ (∀ z, Eqv (h.toFun z) (conj z))) ∧ ¬ Eqv i (conj i) :=
  ⟨(hom_cases ring ofRealHom i (fun z => mid_phi_psi_iff z) h hf).elim
      (fun hz => Or.inl fun z => eqv_trans (hz z) (lift_ofRealHom_i z))
      (fun hz => Or.inr fun z => eqv_trans (hz z) (lift_ofRealHom_neg_i z)),
   fun e => (lift_neg_ne ring ofRealHom (fun h1 => Real.zero_ne_one (Real.eqv_symm h1.1))
      i_mul_i_neg_one).2
      (eqv_trans (lift_ofRealHom_i i) (eqv_trans e (eqv_symm (lift_ofRealHom_neg_i i))))⟩

end Cpx

/-! ## A noncommutative host: the quaternions -/

/-- Four components. -/
structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

namespace Quad

variable {α : Type}

/-- Componentwise sum, for any addition. -/
def hadd (add : α → α → α) (x y : Quad α) : Quad α :=
  ⟨add x.a y.a, add x.b y.b, add x.c y.c, add x.d y.d⟩

/-- Componentwise negation. -/
def hneg (neg : α → α) (x : Quad α) : Quad α := ⟨neg x.a, neg x.b, neg x.c, neg x.d⟩

/-- Hamilton's product `(a + b i + c j + d k)(a' + b' i + c' j + d' k)`, for any operations. -/
def hmul (add mul : α → α → α) (neg : α → α) (x y : Quad α) : Quad α :=
  ⟨add (add (add (mul x.a y.a) (neg (mul x.b y.b))) (neg (mul x.c y.c))) (neg (mul x.d y.d)),
   add (add (add (mul x.a y.b) (mul x.b y.a)) (mul x.c y.d)) (neg (mul x.d y.c)),
   add (add (add (mul x.a y.c) (neg (mul x.b y.d))) (mul x.c y.a)) (mul x.d y.b),
   add (add (add (mul x.a y.d) (mul x.b y.c)) (neg (mul x.c y.b))) (mul x.d y.a)⟩

end Quad

/-- Quaternions `a + b i + c j + d k` with real components. -/
abbrev Quat : Type := Quad Real

namespace Quat

/-- Componentwise equality. -/
def Eqv (x y : Quat) : Prop :=
  Real.Eqv x.a y.a ∧ Real.Eqv x.b y.b ∧ Real.Eqv x.c y.c ∧ Real.Eqv x.d y.d

theorem eqv_def (x y : Quat) :
    Eqv x y = (Real.Eqv x.a y.a ∧ Real.Eqv x.b y.b ∧ Real.Eqv x.c y.c ∧ Real.Eqv x.d y.d) := rfl

/-- A real, on the axis of `1`. -/
def ofReal (x : Real) : Quat := ⟨x, Real.zero, Real.zero, Real.zero⟩
def zero : Quat := ofReal Real.zero
def one : Quat := ofReal Real.one
def i : Quat := ⟨Real.zero, Real.one, Real.zero, Real.zero⟩
def j : Quat := ⟨Real.zero, Real.zero, Real.one, Real.zero⟩
def k : Quat := ⟨Real.zero, Real.zero, Real.zero, Real.one⟩
def add (x y : Quat) : Quat := Quad.hadd Real.add x y
def neg (x : Quat) : Quat := Quad.hneg Real.neg x
/-- Hamilton's product. -/
def mul (x y : Quat) : Quat := Quad.hmul Real.add Real.mul Real.neg x y

/-! ### Identities by the normalizer, componentwise -/

/-- Quadruples of ring expressions, evaluated in the reals. -/
def evalQ (ρ : Nat → Real) (E : Quad Ring.Expr) : Quat :=
  ⟨Ring.eval Real.cring ρ E.a, Ring.eval Real.cring ρ E.b, Ring.eval Real.cring ρ E.c,
   Ring.eval Real.cring ρ E.d⟩

/-- Componentwise check of an identity of quadruples of expressions. -/
theorem eqv_of_check (ρ : Nat → Real) (E F : Quad Ring.Expr)
    (ha : Ring.check E.a F.a = true) (hb : Ring.check E.b F.b = true)
    (hc : Ring.check E.c F.c = true) (hd : Ring.check E.d F.d = true) :
    Eqv (evalQ ρ E) (evalQ ρ F) :=
  ⟨Ring.eqv_of_check Real.cring ρ _ _ ha, Ring.eqv_of_check Real.cring ρ _ _ hb,
   Ring.eqv_of_check Real.cring ρ _ _ hc, Ring.eqv_of_check Real.cring ρ _ _ hd⟩

/-- Four consecutive variables. -/
def vq (n : Nat) : Quad Ring.Expr := ⟨Ring.v n, Ring.v (n + 1), Ring.v (n + 2), Ring.v (n + 3)⟩
def mulE (x y : Quad Ring.Expr) : Quad Ring.Expr :=
  Quad.hmul Ring.Expr.add Ring.Expr.mul Ring.Expr.neg x y
def addE (x y : Quad Ring.Expr) : Quad Ring.Expr := Quad.hadd Ring.Expr.add x y
def negE (x : Quad Ring.Expr) : Quad Ring.Expr := Quad.hneg Ring.Expr.neg x
def constE (a b c d : Ring.Expr) : Quad Ring.Expr := ⟨a, b, c, d⟩
/-- The components of up to three quaternions, as variables `0`–`11`. -/
def env3 (x y z : Quat) : Nat → Real :=
  Ring.env Real.cring [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d]

theorem eqv_refl (x : Quat) : Eqv x x :=
  ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
theorem eqv_symm {x y : Quat} (h : Eqv x y) : Eqv y x :=
  ⟨Real.eqv_symm h.1, Real.eqv_symm h.2.1, Real.eqv_symm h.2.2.1, Real.eqv_symm h.2.2.2⟩
theorem eqv_trans {x y z : Quat} (h₁ : Eqv x y) (h₂ : Eqv y z) : Eqv x z :=
  ⟨Real.eqv_trans h₁.1 h₂.1, Real.eqv_trans h₁.2.1 h₂.2.1, Real.eqv_trans h₁.2.2.1 h₂.2.2.1,
   Real.eqv_trans h₁.2.2.2 h₂.2.2.2⟩

theorem add_congr {x x' y y' : Quat} (hx : Eqv x x') (hy : Eqv y y') :
    Eqv (add x y) (add x' y') :=
  ⟨Real.add_congr hx.1 hy.1, Real.add_congr hx.2.1 hy.2.1, Real.add_congr hx.2.2.1 hy.2.2.1,
   Real.add_congr hx.2.2.2 hy.2.2.2⟩

theorem neg_congr {x x' : Quat} (hx : Eqv x x') : Eqv (neg x) (neg x') :=
  ⟨Real.neg_congr hx.1, Real.neg_congr hx.2.1, Real.neg_congr hx.2.2.1, Real.neg_congr hx.2.2.2⟩

theorem mul_congr {x x' y y' : Quat} (hx : Eqv x x') (hy : Eqv y y') :
    Eqv (mul x y) (mul x' y') :=
  have ⟨ha, hb, hc, hd⟩ := hx
  have ⟨ka, kb, kc, kd⟩ := hy
  ⟨Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr ha ka)
      (Real.neg_congr (Real.mul_congr hb kb))) (Real.neg_congr (Real.mul_congr hc kc)))
      (Real.neg_congr (Real.mul_congr hd kd)),
   Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr ha kb) (Real.mul_congr hb ka))
      (Real.mul_congr hc kd)) (Real.neg_congr (Real.mul_congr hd kc)),
   Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr ha kc)
      (Real.neg_congr (Real.mul_congr hb kd))) (Real.mul_congr hc ka)) (Real.mul_congr hd kb),
   Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr ha kd) (Real.mul_congr hb kc))
      (Real.neg_congr (Real.mul_congr hc kb))) (Real.mul_congr hd ka)⟩

theorem add_assoc (x y z : Quat) : Eqv (add (add x y) z) (add x (add y z)) :=
  eqv_of_check (env3 x y z) (addE (addE (vq 0) (vq 4)) (vq 8)) (addE (vq 0) (addE (vq 4) (vq 8)))
    rfl rfl rfl rfl

theorem add_comm (x y : Quat) : Eqv (add x y) (add y x) :=
  eqv_of_check (env3 x y y) (addE (vq 0) (vq 4)) (addE (vq 4) (vq 0)) rfl rfl rfl rfl

theorem add_zero (x : Quat) : Eqv (add x zero) x :=
  eqv_of_check (env3 x x x) (addE (vq 0) (constE 0 0 0 0)) (vq 0) rfl rfl rfl rfl

theorem add_neg (x : Quat) : Eqv (add x (neg x)) zero :=
  eqv_of_check (env3 x x x) (addE (vq 0) (negE (vq 0))) (constE 0 0 0 0) rfl rfl rfl rfl

theorem mul_assoc (x y z : Quat) : Eqv (mul (mul x y) z) (mul x (mul y z)) :=
  eqv_of_check (env3 x y z) (mulE (mulE (vq 0) (vq 4)) (vq 8)) (mulE (vq 0) (mulE (vq 4) (vq 8)))
    rfl rfl rfl rfl

theorem mul_one (x : Quat) : Eqv (mul x one) x :=
  eqv_of_check (env3 x x x) (mulE (vq 0) (constE 1 0 0 0)) (vq 0) rfl rfl rfl rfl

theorem one_mul (x : Quat) : Eqv (mul one x) x :=
  eqv_of_check (env3 x x x) (mulE (constE 1 0 0 0) (vq 0)) (vq 0) rfl rfl rfl rfl

theorem mul_add (x y z : Quat) : Eqv (mul x (add y z)) (add (mul x y) (mul x z)) :=
  eqv_of_check (env3 x y z) (mulE (vq 0) (addE (vq 4) (vq 8)))
    (addE (mulE (vq 0) (vq 4)) (mulE (vq 0) (vq 8))) rfl rfl rfl rfl

theorem add_mul (x y z : Quat) : Eqv (mul (add x y) z) (add (mul x z) (mul y z)) :=
  eqv_of_check (env3 x y z) (mulE (addE (vq 0) (vq 4)) (vq 8))
    (addE (mulE (vq 0) (vq 8)) (mulE (vq 4) (vq 8))) rfl rfl rfl rfl

/-- The quaternions as a ring up to componentwise equality. -/
def ring : Ring.NCRing Quat where
  eqv := Eqv
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  refl := eqv_refl
  symm := eqv_symm
  trans := eqv_trans
  add_congr := add_congr
  mul_congr := mul_congr
  neg_congr := neg_congr
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  mul_add := mul_add
  add_mul := add_mul

/-- The reals, on the axis of `1`, as a ring map into the quaternions. -/
def ofRealHom : Ring.Hom Real.ring ring where
  toFun := ofReal
  map_eqv h := ⟨h, Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
  map_add x y := eqv_of_check (Ring.env Real.cring [x, y]) (constE (Ring.v 0 + Ring.v 1) 0 0 0)
    (addE (constE (Ring.v 0) 0 0 0) (constE (Ring.v 1) 0 0 0)) rfl rfl rfl rfl
  map_mul x y := eqv_of_check (Ring.env Real.cring [x, y]) (constE (Ring.v 0 * Ring.v 1) 0 0 0)
    (mulE (constE (Ring.v 0) 0 0 0) (constE (Ring.v 1) 0 0 0)) rfl rfl rfl rfl
  map_one := eqv_refl one

/-- The reals are central in the quaternions. -/
theorem ofReal_mul_comm (x : Real) (q : Quat) : Eqv (mul (ofReal x) q) (mul q (ofReal x)) :=
  eqv_of_check (Ring.env Real.cring [x, q.a, q.b, q.c, q.d]) (mulE (constE (Ring.v 0) 0 0 0) (vq 1))
    (mulE (vq 1) (constE (Ring.v 0) 0 0 0)) rfl rfl rfl rfl

theorem i_mul_i : Eqv (mul i i) (neg one) :=
  eqv_of_check (Ring.env Real.cring []) (mulE (constE 0 1 0 0) (constE 0 1 0 0))
    (negE (constE 1 0 0 0)) rfl rfl rfl rfl

theorem j_mul_j : Eqv (mul j j) (neg one) :=
  eqv_of_check (Ring.env Real.cring []) (mulE (constE 0 0 1 0) (constE 0 0 1 0))
    (negE (constE 1 0 0 0)) rfl rfl rfl rfl

theorem k_mul_k : Eqv (mul k k) (neg one) :=
  eqv_of_check (Ring.env Real.cring []) (mulE (constE 0 0 0 1) (constE 0 0 0 1))
    (negE (constE 1 0 0 0)) rfl rfl rfl rfl

theorem i_mul_j : Eqv (mul i j) k :=
  eqv_of_check (Ring.env Real.cring []) (mulE (constE 0 1 0 0) (constE 0 0 1 0))
    (constE 0 0 0 1) rfl rfl rfl rfl

theorem j_mul_i : Eqv (mul j i) (neg k) :=
  eqv_of_check (Ring.env Real.cring []) (mulE (constE 0 0 1 0) (constE 0 1 0 0))
    (negE (constE 0 0 0 1)) rfl rfl rfl rfl

/-- The quaternions are not commutative: `i j` and `j i` differ. -/
theorem not_mul_comm_i_j : ¬ Eqv (mul i j) (mul j i) := fun h =>
  Real.one_not_eqv_neg_one (eqv_trans (eqv_symm i_mul_j) (eqv_trans h j_mul_i)).2.2.2

/-- The quaternions are nontrivial. -/
theorem one_not_eqv_zero : ¬ Eqv one zero := fun h => Real.zero_ne_one (Real.eqv_symm h.1)

theorem i_not_eqv_j : ¬ Eqv i j := fun h => Real.zero_ne_one (Real.eqv_symm h.2.1)
theorem i_not_eqv_k : ¬ Eqv i k := fun h => Real.zero_ne_one (Real.eqv_symm h.2.1)
theorem j_not_eqv_k : ¬ Eqv j k := fun h => Real.zero_ne_one (Real.eqv_symm h.2.2.1)

/-- Every square root of `−1` in the quaternions is the image of `i` under an injective ring map
from the complex register over the reals, and a geometric mean of `φ` and `ψ`. -/
theorem host_of_mul_self {m : Quat} (hm : Eqv (mul m m) (neg one)) :
    Mid Eqv mul (ofReal Real.phi) (ofReal Real.psi) m ∧
    ∃ g : Ring.Hom Cpx.ring ring,
      (∀ x, Eqv (g.toFun (Cpx.ofReal x)) (ofReal x)) ∧ Eqv (g.toFun Cpx.i) m ∧
      ∀ z w, Eqv (g.toFun z) (g.toFun w) → Cpx.Eqv z w :=
  have hmid := (Cpx.mid_phi_psi_iff_mul_self ring ofRealHom m).2 hm
  let ⟨g, hf, hi, _, hinj⟩ := Cpx.initial_host ring ofRealHom m hmid
    (fun x => ofReal_mul_comm x m)
  ⟨hmid, g, hf, hi, hinj one_not_eqv_zero⟩

/-- In the quaternions, `i`, `j` and `k` are three pairwise different geometric means of `φ` and
`ψ`, and each is the image of `i` under an injective ring map from the complex register over the
reals: in a noncommutative host the mean is not two-fold. -/
theorem three_embeddings :
    (Mid Eqv mul (ofReal Real.phi) (ofReal Real.psi) i ∧
      Mid Eqv mul (ofReal Real.phi) (ofReal Real.psi) j ∧
      Mid Eqv mul (ofReal Real.phi) (ofReal Real.psi) k) ∧
    (¬ Eqv i j ∧ ¬ Eqv i k ∧ ¬ Eqv j k) ∧
    ∀ m, (Eqv m i ∨ Eqv m j ∨ Eqv m k) →
      ∃ g : Ring.Hom Cpx.ring ring,
        (∀ x, Eqv (g.toFun (Cpx.ofReal x)) (ofReal x)) ∧ Eqv (g.toFun Cpx.i) m ∧
        ∀ z w, Eqv (g.toFun z) (g.toFun w) → Cpx.Eqv z w :=
  ⟨⟨(host_of_mul_self i_mul_i).1, (host_of_mul_self j_mul_j).1, (host_of_mul_self k_mul_k).1⟩,
   ⟨i_not_eqv_j, i_not_eqv_k, j_not_eqv_k⟩,
   fun _ hm => (host_of_mul_self (hm.elim
      (fun e => eqv_trans (mul_congr e e) i_mul_i)
      (fun h' => h'.elim (fun e => eqv_trans (mul_congr e e) j_mul_j)
        (fun e => eqv_trans (mul_congr e e) k_mul_k)))).2⟩

end Quat

end NumberTheory
