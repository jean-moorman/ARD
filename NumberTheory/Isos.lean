import Distinction

/-!
# Isomorphism combinators

Identity, inverse, composition, and the isomorphisms that make `⊕` and `×` behave like `+` and `·`.
Every field of `Iso` is pointwise, so none of these needs `funext`. No axioms.
-/

namespace Potentiality.Iso

universe u v w x

/-- The identity isomorphism. -/
def refl (A : Sort u) : Iso A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Composition of isomorphisms. -/
def trans {A : Sort u} {B : Sort v} {C : Sort w} (i : Iso A B) (j : Iso B C) : Iso A C :=
  ⟨fun a => j.toFun (i.toFun a), fun c => i.invFun (j.invFun c),
   fun a => (congrArg i.invFun (j.left_inv (i.toFun a))).trans (i.left_inv a),
   fun c => (congrArg j.toFun (i.right_inv (j.invFun c))).trans (j.right_inv c)⟩

/-- The inverse of an isomorphism. -/
def symm {A : Sort u} {B : Sort v} (i : Iso A B) : Iso B A :=
  ⟨i.invFun, i.toFun, i.right_inv, i.left_inv⟩

/-- The forward map of an isomorphism is injective. -/
theorem toFun_injective {A : Sort u} {B : Sort v} (i : Iso A B) (x y : A)
    (h : i.toFun x = i.toFun y) : x = y :=
  (i.left_inv x).symm.trans ((congrArg i.invFun h).trans (i.left_inv y))

/-- Two empty types are isomorphic. -/
def ofEmpty {A : Sort u} {B : Sort v} (hA : A → False) (hB : B → False) : Iso A B :=
  ⟨fun a => (hA a).elim, fun b => (hB b).elim, fun a => (hA a).elim, fun b => (hB b).elim⟩

/-- `⊕` respects isomorphism. -/
def sumCongr {A : Type u} {B : Type v} {C : Type w} {D : Type x} (i : Iso A B) (j : Iso C D) :
    Iso (A ⊕ C) (B ⊕ D) :=
  ⟨fun | .inl a => .inl (i.toFun a) | .inr c => .inr (j.toFun c),
   fun | .inl b => .inl (i.invFun b) | .inr d => .inr (j.invFun d),
   fun | .inl a => congrArg Sum.inl (i.left_inv a) | .inr c => congrArg Sum.inr (j.left_inv c),
   fun | .inl b => congrArg Sum.inl (i.right_inv b) | .inr d => congrArg Sum.inr (j.right_inv d)⟩

/-- `⊕` is associative. -/
def sumAssoc (A : Type u) (B : Type v) (C : Type w) : Iso ((A ⊕ B) ⊕ C) (A ⊕ (B ⊕ C)) :=
  ⟨fun | .inl (.inl a) => .inl a | .inl (.inr b) => .inr (.inl b) | .inr c => .inr (.inr c),
   fun | .inl a => .inl (.inl a) | .inr (.inl b) => .inl (.inr b) | .inr (.inr c) => .inr c,
   fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl,
   fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl⟩

/-- `⊕` is commutative. -/
def sumComm (A : Type u) (B : Type v) : Iso (A ⊕ B) (B ⊕ A) :=
  ⟨fun | .inl a => .inr a | .inr b => .inl b,
   fun | .inl b => .inr b | .inr a => .inl a,
   fun | .inl _ => rfl | .inr _ => rfl,
   fun | .inl _ => rfl | .inr _ => rfl⟩

/-- Adding an empty type changes nothing. -/
def sumEmptyRight (A : Type u) {B : Type v} (hB : B → False) : Iso (A ⊕ B) A :=
  ⟨fun | .inl a => a | .inr b => (hB b).elim,
   .inl,
   fun | .inl _ => rfl | .inr b => (hB b).elim,
   fun _ => rfl⟩

/-- `×` respects isomorphism. -/
def prodCongr {A : Type u} {B : Type v} {C : Type w} {D : Type x} (i : Iso A B) (j : Iso C D) :
    Iso (A × C) (B × D) :=
  ⟨fun p => (i.toFun p.1, j.toFun p.2), fun q => (i.invFun q.1, j.invFun q.2),
   fun ⟨a, c⟩ => by
     show (i.invFun (i.toFun a), j.invFun (j.toFun c)) = (a, c)
     rw [i.left_inv a, j.left_inv c],
   fun ⟨b, d⟩ => by
     show (i.toFun (i.invFun b), j.toFun (j.invFun d)) = (b, d)
     rw [i.right_inv b, j.right_inv d]⟩

/-- `×` is commutative. -/
def prodComm (A : Type u) (B : Type v) : Iso (A × B) (B × A) :=
  ⟨fun p => (p.2, p.1), fun q => (q.2, q.1), fun _ => rfl, fun _ => rfl⟩

/-- Pairing with `Unit` changes nothing. -/
def prodUnit (A : Type u) : Iso (A × Unit) A :=
  ⟨Prod.fst, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩

/-- `×` distributes over `⊕`. -/
def prodSumDistrib (A : Type u) (B : Type v) (C : Type w) :
    Iso (A × (B ⊕ C)) (A × B ⊕ A × C) :=
  ⟨fun | (a, .inl b) => .inl (a, b) | (a, .inr c) => .inr (a, c),
   fun | .inl (a, b) => (a, .inl b) | .inr (a, c) => (a, .inr c),
   fun | (_, .inl _) => rfl | (_, .inr _) => rfl,
   fun | .inl _ => rfl | .inr _ => rfl⟩

end Potentiality.Iso
