import Geometry.«59_TheTetrahedronIsTheFixedPointOfTheExchangeBetweenTheCubeAndTheOctahedron»

/-!
# 60 — The Hurwitz units turn the tetrahedron

(Title approved by the author 2026-12-22. Reading approved by the author 2026-12-22: the 24
Hurwitz units extend module 57's eight integral units and act as the rotations of the tetrahedron
through the double cover `S³ → SO(3)`.) No axioms.

Quaternions with rational components (`Hurwitz.QQ`, module 39's `Quad` over the rationals, Hamilton's
product), where equality is decided, so every statement below is a finite computation checked by
`rfl`.

* **The Hurwitz units** (`Hurwitz.units`): the eight units with integral components `±1, ±i, ±j, ±k`
  (`Hurwitz.lip`: `±1` and the six integral mediators of module 57) and the sixteen
  `(±1 ± i ± j ± k)/2` (`Hurwitz.halves`). They are 24 distinct quaternions of norm `1`, closed under
  multiplication (`Hurwitz.units_group`).
* **They turn the tetrahedron**: `v ↦ q v q̄` maps the four vertices of `T` (module 56, as pure
  quaternions) onto themselves for every unit `q` (`Hurwitz.rot_tet`), and `q`, `−q` act alike
  (`Hurwitz.rot_neg`).
* **The double cover**: each induced permutation of the four vertices comes from exactly two units,
  `q` and `−q`; the induced permutations are exactly the twelve even permutations of four vertices
  (`Hurwitz.double_cover`). The integral units give the identity and the three half turns, each
  moving every vertex; the sixteen others give the eight rotations by a third of a turn, each fixing
  one vertex (`Hurwitz.lip_halves`).

The rotations of space by unit real quaternions are module 55's; restricting them to these rational
units is not formalized.
-/

namespace Geometry

open NumberTheory

namespace Hurwitz

/-- Quaternions with rational components. -/
abbrev QQ : Type := Quad SFrac

/-- Hamilton's product. -/
def mul (x y : QQ) : QQ := Quad.hmul SFrac.add SFrac.mul SFrac.neg x y

def neg (x : QQ) : QQ := Quad.hneg SFrac.neg x

/-- The conjugate. -/
def conj (x : QQ) : QQ := ⟨x.a, SFrac.neg x.b, SFrac.neg x.c, SFrac.neg x.d⟩

/-- The squared norm. -/
def nsq (x : QQ) : SFrac :=
  SFrac.add (SFrac.add (SFrac.add (SFrac.mul x.a x.a) (SFrac.mul x.b x.b)) (SFrac.mul x.c x.c)) (SFrac.mul x.d x.d)

/-- Turning `v` by `q`: `q v q̄`. -/
def rot (q v : QQ) : QQ := mul (mul q v) (conj q)

theorem rot_def (q v : QQ) : rot q v = mul (mul q v) (conj q) := rfl

/-- Equality, computed. -/
def qeq (x y : QQ) : Bool := Jitter.qB x.a y.a && Jitter.qB x.b y.b && Jitter.qB x.c y.c && Jitter.qB x.d y.d

def memQ (x : QQ) (l : List QQ) : Bool := l.any (qeq x)

/-- `r` or `−r`. -/
def sgq : Bool → SFrac → SFrac
  | true, r => r
  | false, r => SFrac.neg r

/-- The eight units with integral components: `±1, ±i, ±j, ±k`. -/
def lip : List QQ :=
  [true, false].flatMap fun s =>
    [⟨sgq s SFrac.one, SFrac.zero, SFrac.zero, SFrac.zero⟩, ⟨SFrac.zero, sgq s SFrac.one, SFrac.zero, SFrac.zero⟩,
     ⟨SFrac.zero, SFrac.zero, sgq s SFrac.one, SFrac.zero⟩, ⟨SFrac.zero, SFrac.zero, SFrac.zero, sgq s SFrac.one⟩]

/-- The sixteen units `(±1 ± i ± j ± k)/2`. -/
def halves : List QQ :=
  [true, false].flatMap fun a => [true, false].flatMap fun b => [true, false].flatMap fun c =>
    [true, false].map fun d => ⟨sgq a SFrac.half, sgq b SFrac.half, sgq c SFrac.half, sgq d SFrac.half⟩

/-- The Hurwitz units. -/
def units : List QQ := lip ++ halves

/-- The tetrahedron `T` of module 56 (`Poly.tetra`), as pure quaternions. -/
def tet : List QQ :=
  [⟨SFrac.zero, SFrac.one, SFrac.one, SFrac.one⟩,
   ⟨SFrac.zero, SFrac.one, SFrac.neg SFrac.one, SFrac.neg SFrac.one⟩,
   ⟨SFrac.zero, SFrac.neg SFrac.one, SFrac.one, SFrac.neg SFrac.one⟩,
   ⟨SFrac.zero, SFrac.neg SFrac.one, SFrac.neg SFrac.one, SFrac.one⟩]

/-- **The units are a group of 24**: distinct, of norm `1`, closed under multiplication. -/
theorem units_group :
    units.length = 24 ∧
    units.all (fun p => Nat.beq (units.filter (qeq p)).length 1) = true ∧
    units.all (fun q => Jitter.qB (nsq q) SFrac.one) = true ∧
    units.all (fun p => units.all fun q => memQ (mul p q) units) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Every unit turns the tetrahedron onto itself.** -/
theorem rot_tet : units.all (fun q => tet.all fun v => memQ (rot q v) tet) = true := rfl

/-- `q` and `−q` turn alike. -/
theorem rot_neg : units.all (fun q => tet.all fun v => qeq (rot (neg q) v) (rot q v)) = true := rfl

/-! ## The induced permutations -/

/-- The position of `v` in a list. -/
def idxIn (v : QQ) : List QQ → Nat
  | [] => 0
  | w :: l => match qeq v w with
    | true => 0
    | false => idxIn v l + 1

/-- The permutation of the four vertices induced by `q`. -/
def perm (q : QQ) : List Nat := tet.map fun v => idxIn (rot q v) tet

def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && natListEq l m
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- The number of inversions. -/
def inv : List Nat → Nat
  | [] => 0
  | a :: l => (l.filter fun b => Nat.blt b a).length + inv l

/-- An even permutation. -/
def evenP (l : List Nat) : Bool := Nat.beq (inv l % 2) 0

/-- The number of fixed points. -/
def fixCount : Nat → List Nat → Nat
  | _, [] => 0
  | k, a :: l => (match Nat.beq a k with | true => 1 | false => 0) + fixCount (k + 1) l

/-- Insert `a` at every position. -/
def inserts (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (inserts a l).map (b :: ·)

/-- All permutations of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (perms l).flatMap (inserts a)

theorem perms_four : (perms [0, 1, 2, 3]).length = 24 ∧ ((perms [0, 1, 2, 3]).filter evenP).length = 12 :=
  ⟨rfl, rfl⟩

/-- **The double cover**: each induced permutation comes from exactly two units (`q` and `−q`);
every induced permutation is an even permutation of the four vertices, and every even permutation
is induced. -/
theorem double_cover :
    units.all (fun q => Nat.beq (units.filter fun q' => natListEq (perm q') (perm q)).length 2) = true ∧
    units.all (fun q => (perms [0, 1, 2, 3]).any (natListEq (perm q)) && evenP (perm q)) = true ∧
    ((perms [0, 1, 2, 3]).filter evenP).all (fun p => units.any fun q => natListEq (perm q) p) = true :=
  ⟨rfl, rfl, rfl⟩

/-- **The integral units are the half turns, the others the thirds of a turn**: `±1` fix every
vertex, `±i, ±j, ±k` move every vertex (the three half turns), and each `(±1 ± i ± j ± k)/2` fixes
exactly one vertex (a third of a turn about the axis through it). -/
theorem lip_halves :
    lip.all (fun q => Nat.beq (fixCount 0 (perm q)) 4 || Nat.beq (fixCount 0 (perm q)) 0) = true ∧
    (lip.filter fun q => Nat.beq (fixCount 0 (perm q)) 0).length = 6 ∧
    halves.all (fun q => Nat.beq (fixCount 0 (perm q)) 1) = true :=
  ⟨rfl, rfl, rfl⟩

end Hurwitz

end Geometry
