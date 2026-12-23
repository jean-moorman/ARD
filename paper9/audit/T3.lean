import Geometry
open Geometry
-- Q8 = sign × {1,i,j,k}, hom to Bool
inductive U | o | i | j | k
def um : U → U → Bool × U
  | .o, x => (false, x) | .i, .o => (false, .i) | .j, .o => (false, .j) | .k, .o => (false, .k)
  | .i, .i => (true, .o) | .j, .j => (true, .o) | .k, .k => (true, .o)
  | .i, .j => (false, .k) | .j, .k => (false, .i) | .k, .i => (false, .j)
  | .j, .i => (true, .k) | .k, .j => (true, .i) | .i, .k => (true, .j)
abbrev Q := Bool × U
def qm (a b : Q) : Q := ((a.1 ^^ b.1) ^^ (um a.2 b.2).1, (um a.2 b.2).2)
def qn : Q → Q | (s, .o) => (s, .o) | (s, u) => (!s, u)
def Q8 : AddGrp Q where
  eqv := Eq
  zero := (false, .o)
  add := qm
  neg := qn
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  add_congr h h' := by cases h; cases h'; rfl
  neg_congr h := by cases h; rfl
  add_assoc := by rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩; cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl
  zero_add := by rintro ⟨a, x⟩; cases a <;> cases x <;> rfl
  add_zero := by rintro ⟨a, x⟩; cases a <;> cases x <;> rfl
  neg_add := by rintro ⟨a, x⟩; cases a <;> cases x <;> rfl
  add_neg := by rintro ⟨a, x⟩; cases a <;> cases x <;> rfl
def Z2 : AddGrp Bool where
  eqv := Eq
  zero := false
  add := xor
  neg := id
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  add_congr h h' := by cases h; cases h'; rfl
  neg_congr h := h
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  neg_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
def pu : U → Bool | .o => false | .i => false | .j => true | .k => true
def p : Lift.GrpHom Q8 Z2 where
  f q := pu q.2
  congr h := by cases h; rfl
  add := by rintro ⟨a, x⟩ ⟨b, y⟩; cases a <;> cases b <;> cases x <;> cases y <;> rfl
theorem q8 : Lift.Exchange Z2 true ∧ Z2.eqv (p.f (false, .j)) true ∧
    (∃ d, Lift.Deck p d ∧ Q8.eqv (Q8.add (false,.j) (false,.j)) (Q8.add d d)) ∧ ¬ Lift.Splits p true := by
  refine ⟨⟨rfl, fun h => Bool.noConfusion h⟩, rfl, ⟨(false, .i), rfl, rfl⟩, ?_⟩
  rintro ⟨⟨a, x⟩, h1, h2⟩
  cases x
  · exact Bool.noConfusion (show false = true from h1)
  · exact Bool.noConfusion (show false = true from h1)
  · cases a <;> exact Bool.noConfusion (show true = false from congrArg Prod.fst h2)
  · cases a <;> exact Bool.noConfusion (show true = false from congrArg Prod.fst h2)
#print axioms q8
