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
  multiplication (`Hurwitz.units_group`), containing `1` and, with each, its inverse, the conjugate
  (`Hurwitz.units_inverse`).
* **They turn the tetrahedron**: `v ↦ q v q̄` maps the four vertices of `T` (module 56, as pure
  quaternions, `Hurwitz.tet_tetra`) onto themselves for every unit `q` (`Hurwitz.rot_tet`, `Hurwitz.rot_tet_onto`), and `q`, `−q` act alike
  (`Hurwitz.rot_neg`).
* **The double cover**: each induced permutation of the four vertices comes from exactly two units,
  `q` and `−q`; the induced permutations are exactly the twelve even permutations of four vertices
  (`Hurwitz.double_cover`). `±1` give the identity; `±i, ±j, ±k` the three half turns, each
  moving every vertex; the sixteen others the eight rotations by a third of a turn, each fixing
  one vertex (`Hurwitz.lip_halves`, `Hurwitz.turn_orders`). That products go to
  composites is `Vec3.rot_mul` (55), for the rotations themselves.

The rotations of space by unit real quaternions are module 55's; that these units give exactly the rotations of
the tetrahedron, over the reals, is module 68.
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

/-- **Twenty-four units**: distinct, of norm `1`, closed under multiplication. -/
theorem units_group :
    units.length = 24 ∧
    units.all (fun p => Nat.beq (units.filter (qeq p)).length 1) = true ∧
    units.all (fun q => Jitter.qB (nsq q) SFrac.one) = true ∧
    units.all (fun p => units.all fun q => memQ (mul p q) units) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The unit `1`. -/
def oneQ : QQ := ⟨SFrac.one, SFrac.zero, SFrac.zero, SFrac.zero⟩

/-- `1` is a unit, and the conjugate of a unit is a unit and its two-sided inverse. -/
theorem units_inverse : memQ oneQ units = true ∧
    units.all (fun p => memQ (conj p) units && qeq (mul p (conj p)) oneQ && qeq (mul (conj p) p) oneQ &&
      qeq (mul oneQ p) p && qeq (mul p oneQ) p) = true := ⟨rfl, rfl⟩

/-- `1` or `−1`, from the integers of module 56. -/
def sgnQ (r : Int) : SFrac := match Int.decEq r 1 with
  | isTrue _ => SFrac.one
  | isFalse _ => SFrac.neg SFrac.one

/-- `tet` is module 56's tetrahedron `T`. -/
theorem tet_tetra : tet.length = Poly.tetra.length ∧
    Poly.tetra.all (fun p => memQ ⟨SFrac.zero, sgnQ p.1, sgnQ p.2.1, sgnQ p.2.2⟩ tet) = true := ⟨rfl, rfl⟩

/-- Every vertex is reached. -/
theorem rot_tet_onto : units.all (fun q => tet.all fun w => tet.any fun v => qeq (rot q v) w) = true := rfl

/-- **Every unit turns the tetrahedron into itself** (onto: `rot_tet_onto`). -/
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

/-- **Fixed vertices**: each integral unit fixes every vertex or none, exactly six (`±i, ±j, ±k`, see
`turn_orders`) fixing none; and each `(±1 ± i ± j ± k)/2` fixes
exactly one vertex (a third of a turn about the axis through it, `turn_orders`). -/
theorem lip_halves :
    lip.all (fun q => Nat.beq (fixCount 0 (perm q)) 4 || Nat.beq (fixCount 0 (perm q)) 0) = true ∧
    (lip.filter fun q => Nat.beq (fixCount 0 (perm q)) 0).length = 6 ∧
    halves.all (fun q => Nat.beq (fixCount 0 (perm q)) 1) = true :=
  ⟨rfl, rfl, rfl⟩

/-- The permutation at a place of a list. -/
def atP : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => atP l n

/-- Composition of permutations given as lists. -/
def compP (p q : List Nat) : List Nat := q.map (atP p)

/-- The six integral units other than `±1`. -/
def imagU : List QQ := lip.filter fun q => !(qeq q oneQ || qeq q (neg oneQ))

/-- **`±1` act as the identity, `±i, ±j, ±k` as half turns, the sixteen others as thirds of a turn**: the
six square to `−1` and their permutations have order two; the sixteen cube to `±1` and their permutations
cube to the identity. -/
theorem turn_orders :
    (natListEq (perm oneQ) [0, 1, 2, 3] && natListEq (perm (neg oneQ)) [0, 1, 2, 3]) = true ∧
    imagU.length = 6 ∧
    imagU.all (fun q => Nat.beq (fixCount 0 (perm q)) 0 && natListEq (compP (perm q) (perm q)) [0, 1, 2, 3] &&
      qeq (mul q q) (neg oneQ)) = true ∧
    halves.all (fun q => natListEq (compP (perm q) (compP (perm q) (perm q))) [0, 1, 2, 3] &&
      (qeq (mul q (mul q q)) oneQ || qeq (mul q (mul q q)) (neg oneQ))) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end Hurwitz

end Geometry
