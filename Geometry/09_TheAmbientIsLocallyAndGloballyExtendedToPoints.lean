import Potentiality
import Distinction

/-!
# 09 — The ambient is locally and globally extended to points

(Title from the author's outline. Reading approved by the author 2026-12-22: points recover the
classical definition, Mathlib's affine space `AddTorsor V P`.)

A *point* is an element of an affine space: a type `P` on which a group of vectors `V` acts
freely and transitively, with the difference of two points a vector. Stated up to relations, as
every structure in this project (setoids, not quotients). No `Nat`, no axioms.

* **Undifferentiated as a whole** (`Torsor.sameOrbit_total`): any two points are related by a
  translation; the action is free (`Torsor.free`), so the relating vector is unique
  (`Torsor.vadd_eqv_iff`).
* **Undifferentiated at every position** (`Torsor.invariant_iff`): a property of points that
  respects equality and is preserved by every translation holds at one point exactly when it
  holds at every point. And no position is distinguished: for any `p` and `q` the map
  `x ↦ (x − p) + q` carries `p` to `q`, commutes with every translation and keeps every difference
  (`Torsor.shift_base`, `Torsor.shift_equivariant`, `Torsor.shift_vsub`).
* **An origin makes points vectors; changing the origin adds a constant vector**: for each `o`, `p ↦ p − o` and
  `v ↦ v + o` are inverse (`Torsor.toVec_ofVec`, `Torsor.ofVec_toVec`) and carry translation to
  addition (`Torsor.toVec_vadd`); two origins differ by a constant vector (Chasles,
  `Torsor.vsub_chasles`, `Torsor.toVec_change`).
* **Every group is an affine space over itself** (`AddGrp.selfTorsor`).
-/

namespace Geometry

universe u v

/-- A group, written additively, up to a relation. -/
structure AddGrp (V : Type u) where
  eqv : V → V → Prop
  zero : V
  add : V → V → V
  neg : V → V
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c
  add_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (add a b) (add a' b')
  neg_congr : ∀ {a a'}, eqv a a' → eqv (neg a) (neg a')
  add_assoc : ∀ a b c, eqv (add (add a b) c) (add a (add b c))
  zero_add : ∀ a, eqv (add zero a) a
  add_zero : ∀ a, eqv (add a zero) a
  neg_add : ∀ a, eqv (add (neg a) a) zero
  add_neg : ∀ a, eqv (add a (neg a)) zero

/-- **An affine space**: points `P`, a group of vectors acting on them (`vadd`, `v +ᵥ p`), and the
vector between two points (`vsub`, `p −ᵥ q`), with `0 +ᵥ p = p`, `(v + w) +ᵥ p = v +ᵥ (w +ᵥ p)`,
`(p −ᵥ q) +ᵥ q = p`, `(v +ᵥ p) −ᵥ p = v`, and at least one point: Mathlib's `AddTorsor`, up to
relations. -/
structure Torsor {V : Type u} (G : AddGrp V) (P : Type v) where
  peqv : P → P → Prop
  prefl : ∀ p, peqv p p
  psymm : ∀ {p q}, peqv p q → peqv q p
  ptrans : ∀ {p q r}, peqv p q → peqv q r → peqv p r
  vadd : V → P → P
  vsub : P → P → V
  vadd_congr : ∀ {v v' p p'}, G.eqv v v' → peqv p p' → peqv (vadd v p) (vadd v' p')
  vsub_congr : ∀ {p p' q q'}, peqv p p' → peqv q q' → G.eqv (vsub p q) (vsub p' q')
  zero_vadd : ∀ p, peqv (vadd G.zero p) p
  add_vadd : ∀ v w p, peqv (vadd (G.add v w) p) (vadd v (vadd w p))
  vsub_vadd : ∀ p q, peqv (vadd (vsub p q) q) p
  vadd_vsub : ∀ v p, G.eqv (vsub (vadd v p) p) v
  nonempty : Nonempty P

namespace Torsor

variable {V : Type u} {G : AddGrp V} {P : Type v} (T : Torsor G P)

/-- Two points are related by a translation. -/
def SameOrbit (p q : P) : Prop := ∃ v, T.peqv (T.vadd v q) p

theorem sameOrbit_def (p q : P) : T.SameOrbit p q = ∃ v, T.peqv (T.vadd v q) p := rfl

/-- **Undifferentiated as a whole**: any two points are related by a translation. -/
theorem sameOrbit_total (p q : P) : T.SameOrbit p q := ⟨T.vsub p q, T.vsub_vadd p q⟩

/-- The action is free: a translation that fixes one point's image is determined. -/
theorem free {v w : V} {p : P} (h : T.peqv (T.vadd v p) (T.vadd w p)) : G.eqv v w :=
  G.trans (G.symm (T.vadd_vsub v p)) (G.trans (T.vsub_congr h (T.prefl p)) (T.vadd_vsub w p))

/-- The vector relating two points is unique: `v +ᵥ q = p` iff `v = p −ᵥ q`. -/
theorem vadd_eqv_iff (v : V) (p q : P) : T.peqv (T.vadd v q) p ↔ G.eqv v (T.vsub p q) :=
  ⟨fun h => G.trans (G.symm (T.vadd_vsub v q)) (T.vsub_congr h (T.prefl q)),
   fun h => T.ptrans (T.vadd_congr h (T.prefl q)) (T.vsub_vadd p q)⟩

/-- **Undifferentiated at every position**: a property that respects equality and is preserved
by every translation holds at one point exactly when it holds at every point. -/
theorem invariant_iff (Φ : P → Prop) (hc : ∀ {x y}, T.peqv x y → Φ x → Φ y)
    (hΦ : ∀ v x, Φ x → Φ (T.vadd v x)) (p q : P) : Φ p ↔ Φ q :=
  ⟨fun h => hc (T.vsub_vadd q p) (hΦ _ p h), fun h => hc (T.vsub_vadd p q) (hΦ _ q h)⟩

/-- So such a property, true at one point, is true everywhere. -/
theorem invariant_everywhere (Φ : P → Prop) (hc : ∀ {x y}, T.peqv x y → Φ x → Φ y)
    (hΦ : ∀ v x, Φ x → Φ (T.vadd v x)) {p : P} (h : Φ p) : ∀ q, Φ q := fun q =>
  (T.invariant_iff Φ hc hΦ p q).1 h

/-- The vector of a point from the origin `o`. -/
def toVec (o p : P) : V := T.vsub p o

/-- The point at vector `v` from the origin `o`. -/
def ofVec (o : P) (v : V) : P := T.vadd v o

theorem toVec_def (o p : P) : T.toVec o p = T.vsub p o := rfl
theorem ofVec_def (o : P) (v : V) : T.ofVec o v = T.vadd v o := rfl

theorem ofVec_toVec (o p : P) : T.peqv (T.ofVec o (T.toVec o p)) p := T.vsub_vadd p o

theorem toVec_ofVec (o : P) (v : V) : G.eqv (T.toVec o (T.ofVec o v)) v := T.vadd_vsub v o

/-- From an origin, translation is addition of vectors. -/
theorem toVec_vadd (o : P) (v : V) (p : P) :
    G.eqv (T.toVec o (T.vadd v p)) (G.add v (T.toVec o p)) :=
  G.symm ((T.vadd_eqv_iff _ _ _).1
    (T.ptrans (T.add_vadd v (T.vsub p o) o) (T.vadd_congr (G.refl v) (T.vsub_vadd p o))))

/-- **Chasles**: `p −ᵥ o = (p −ᵥ o') + (o' −ᵥ o)`. -/
theorem vsub_chasles (p o o' : P) :
    G.eqv (T.vsub p o) (G.add (T.vsub p o') (T.vsub o' o)) :=
  G.symm ((T.vadd_eqv_iff _ _ _).1
    (T.ptrans (T.add_vadd _ _ o) (T.ptrans (T.vadd_congr (G.refl _) (T.vsub_vadd o' o))
      (T.vsub_vadd p o'))))

/-- **Changing the origin adds a constant vector**, on the right. -/
theorem toVec_change (o o' p : P) :
    G.eqv (T.toVec o p) (G.add (T.toVec o' p) (T.vsub o' o)) := T.vsub_chasles p o o'

/-! ## No position is distinguished: any point can be moved to any other -/

/-- The map carrying `p` to `q` and keeping every difference: `x ↦ (x − p) + q`. -/
def shift (p q : P) (x : P) : P :=
  T.vadd (T.vsub x p) q

/-- It carries `p` to `q`. -/
theorem shift_base (p q : P) :
    T.peqv (T.shift p q p) q :=
  T.ptrans (T.vadd_congr (G.trans (T.vsub_congr (T.psymm (T.zero_vadd p)) (T.prefl p)) (T.vadd_vsub _ _)) (T.prefl q)) (T.zero_vadd q)

/-- It commutes with every translation. -/
theorem shift_equivariant (p q : P) (v : V) (x : P) :
    T.peqv (T.shift p q (T.vadd v x)) (T.vadd v (T.shift p q x)) :=
  T.ptrans (T.vadd_congr (T.toVec_vadd p v x) (T.prefl q)) (T.add_vadd _ _ _)

/-- It keeps every difference of points. -/
theorem shift_vsub (p q x y : P) :
    G.eqv (T.vsub (T.shift p q x) (T.shift p q y)) (T.vsub x y) :=
  G.symm ((T.vadd_eqv_iff _ _ _).1 (T.ptrans (T.psymm (shift_equivariant T p q _ y))
    (T.vadd_congr (T.vsub_congr (T.vsub_vadd x y) (T.prefl p)) (T.prefl q))))

end Torsor

namespace AddGrp

variable {V : Type u} (G : AddGrp V)

/-- **Every group is an affine space over itself**: `v +ᵥ p = v + p`, `p −ᵥ q = p + (−q)`. -/
def selfTorsor : Torsor G V where
  peqv := G.eqv
  prefl := G.refl
  psymm := G.symm
  ptrans := G.trans
  vadd := G.add
  vsub p q := G.add p (G.neg q)
  vadd_congr := G.add_congr
  vsub_congr hp hq := G.add_congr hp (G.neg_congr hq)
  zero_vadd := G.zero_add
  add_vadd := G.add_assoc
  vsub_vadd p q := G.trans (G.add_assoc _ _ _) (G.trans (G.add_congr (G.refl p) (G.neg_add q)) (G.add_zero p))
  vadd_vsub v p := G.trans (G.add_assoc _ _ _) (G.trans (G.add_congr (G.refl v) (G.add_neg p)) (G.add_zero v))
  nonempty := ⟨G.zero⟩

theorem selfTorsor_vadd (v p : V) : G.selfTorsor.vadd v p = G.add v p := rfl
theorem selfTorsor_vsub (p q : V) : G.selfTorsor.vsub p q = G.add p (G.neg q) := rfl

end AddGrp

end Geometry
