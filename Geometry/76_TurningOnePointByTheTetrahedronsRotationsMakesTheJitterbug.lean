import Geometry.«68_TheHurwitzUnitsAreTheRotationsOfTheTetrahedron»
import Geometry.«69_TheJitterbugsMomentsAreReal»

/-!
# 76 — Turning one point by the tetrahedron's rotations makes the jitterbug

(Title approved by the author 2026-12-23.) No axioms.

Module 58 gives the jitterbug as twelve labelled points `(0, ±a, ±b)` and their cyclic shifts, for weights `a, b ≥ 0` with `a² − ab + b² = 1`.
The statements here hold for all real weights unless a hypothesis is stated, so in particular at every moment of the jitterbug. A *rotation of the tetrahedron*
is a rotation of space carrying the vertices of module 60's tetrahedron to its vertices (`Orbit.Keeps`; 68: those by the 24 Hurwitz units, two units for each).

* **One point turned** (`Orbit.orbit_rotations`): at each moment the twelve labelled points are exactly the places to which the rotations of the tetrahedron take the
  one point `(0, a, b)`. The point changes with the moment, the rotations do not. The same with units: `Orbit.jitterbug_orbit`.
* **Twelve rotations** (`Orbit.twelve`, `Orbit.turn_keeps`): each rotation of the tetrahedron is the turn of exactly one of the twelve labels, and each turn is one.
* **The rotations of the tetrahedron permute the points** (`Orbit.holds_uniform`, `Orbit.holds_onto`): each carries points to points and reaches every point,
  by one relabelling for all weights.
* **While neither weight is `0`, unequal rotations take `(0, a, b)` to unequal points** (`Orbit.free_rotations`; with units, `Orbit.orbit_free`), so the twelve points are
  distinct (`Orbit.pts_inj`); with both weights apart from `0` they are apart (`Orbit.pts_apart`). If a weight is `0` two labels
  share a point (`Orbit.not_free`). If exactly one is, the points coincide exactly in pairs (`Orbit.pairs_a`, `Orbit.pairs_b`); on the jitterbug
  the weights are never both `0` (58, `Jitter.flex_not_both`).
-/

namespace Geometry
open NumberTheory
open Jitter Hurwitz
namespace Orbit

/-- A vector of space from a triple. -/
def vec (p : Real × Real × Real) : Vec3 := ⟨p.1, p.2.1, p.2.2⟩

/-- **The twelve turns**: a cyclic shift of the axes with an even number of signs changed. They carry the same labels as the twelve points of
the jitterbug: `turn l` sends `(0, a, b)` to the point `l`. -/
def turn : Lbl → Vec3 → Vec3
  | (.x, s, t), v => ⟨sg Real.cring (boolB s t) v.x, sg Real.cring s v.y, sg Real.cring t v.z⟩
  | (.y, s, t), v => ⟨sg Real.cring t v.z, sg Real.cring (boolB s t) v.x, sg Real.cring s v.y⟩
  | (.z, s, t), v => ⟨sg Real.cring s v.y, sg Real.cring t v.z, sg Real.cring (boolB s t) v.x⟩

/-- The same turns on rational quaternions with real part `0`. -/
def turnQ : Lbl → QQ → QQ
  | (.x, s, t), v => ⟨SFrac.zero, sgq (boolB s t) v.b, sgq s v.c, sgq t v.d⟩
  | (.y, s, t), v => ⟨SFrac.zero, sgq t v.d, sgq (boolB s t) v.b, sgq s v.c⟩
  | (.z, s, t), v => ⟨SFrac.zero, sgq s v.c, sgq t v.d, sgq (boolB s t) v.b⟩

/-- The first axis, as a rational quaternion. -/
def iq : QQ := ⟨SFrac.zero, SFrac.one, SFrac.zero, SFrac.zero⟩
/-- The second axis. -/
def jq : QQ := ⟨SFrac.zero, SFrac.zero, SFrac.one, SFrac.zero⟩
/-- The third axis. -/
def kq : QQ := ⟨SFrac.zero, SFrac.zero, SFrac.zero, SFrac.one⟩

/-- `q` turns the three axes as the label `l` does. -/
def same (q : QQ) (l : Lbl) : Bool :=
  qeq (rot q iq) (turnQ l iq) && qeq (rot q jq) (turnQ l jq) && qeq (rot q kq) (turnQ l kq)

/-- Each Hurwitz unit turns the axes as one of the twelve labels, and each label is reached. -/
theorem units_turns : units.all (fun q => labels.any (same q)) = true ∧ labels.all (fun l => units.any fun q => same q l) = true := ⟨rfl, rfl⟩

theorem turn_congr (l : Lbl) {v w : Vec3} (h : Vec3.Eqv v w) : Vec3.Eqv (turn l v) (turn l w) := by
  have g : ∀ (s : Bool) {u u' : Real}, Real.Eqv u u' → Real.Eqv (sg Real.cring s u) (sg Real.cring s u') := fun s _ _ e => by
    cases s with
    | true => exact e
    | false => exact Real.neg_congr e
  obtain ⟨c, s, t⟩ := l
  cases c
  · exact ⟨g _ h.1, g _ h.2.1, g _ h.2.2⟩
  · exact ⟨g _ h.2.2, g _ h.1, g _ h.2.1⟩
  · exact ⟨g _ h.2.1, g _ h.2.2, g _ h.1⟩

/-- A sum over the three axes, each with the sign `σ`, picks out one coordinate, with that sign. -/
theorem comb (σ : Bool) (x y z : Real) :
    Real.Eqv (Real.add (Real.add (Real.mul x (sg Real.cring σ Real.one)) (Real.mul y (sg Real.cring σ Real.zero))) (Real.mul z (sg Real.cring σ Real.zero)))
      (sg Real.cring σ x) ∧
    Real.Eqv (Real.add (Real.add (Real.mul x (sg Real.cring σ Real.zero)) (Real.mul y (sg Real.cring σ Real.one))) (Real.mul z (sg Real.cring σ Real.zero)))
      (sg Real.cring σ y) ∧
    Real.Eqv (Real.add (Real.add (Real.mul x (sg Real.cring σ Real.zero)) (Real.mul y (sg Real.cring σ Real.zero))) (Real.mul z (sg Real.cring σ Real.one)))
      (sg Real.cring σ z) := by
  let ρ := Ring.env Real.cring [x, y, z]
  cases σ with
  | true => exact ⟨Ring.eqv_of_check Real.cring ρ (Ring.v 0 * 1 + Ring.v 1 * 0 + Ring.v 2 * 0) (Ring.v 0) rfl,
      Ring.eqv_of_check Real.cring ρ (Ring.v 0 * 0 + Ring.v 1 * 1 + Ring.v 2 * 0) (Ring.v 1) rfl,
      Ring.eqv_of_check Real.cring ρ (Ring.v 0 * 0 + Ring.v 1 * 0 + Ring.v 2 * 1) (Ring.v 2) rfl⟩
  | false => exact ⟨Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -1 + Ring.v 1 * -0 + Ring.v 2 * -0) (-Ring.v 0) rfl,
      Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -0 + Ring.v 1 * -1 + Ring.v 2 * -0) (-Ring.v 1) rfl,
      Ring.eqv_of_check Real.cring ρ (Ring.v 0 * -0 + Ring.v 1 * -0 + Ring.v 2 * -1) (-Ring.v 2) rfl⟩

/-- A turn is linear: it is known from what it does to the axes. -/
theorem turn_combo (l : Lbl) (v : Vec3) : Vec3.Eqv
    (Vec3.add (Vec3.add (Vec3.smul v.x (turn l Vec3.e1)) (Vec3.smul v.y (turn l Vec3.e2))) (Vec3.smul v.z (turn l Vec3.e3))) (turn l v) := by
  obtain ⟨c, s, t⟩ := l
  cases c
  · exact ⟨(comb (boolB s t) v.x v.y v.z).1, (comb s v.x v.y v.z).2.1, (comb t v.x v.y v.z).2.2⟩
  · exact ⟨(comb t v.x v.y v.z).2.2, (comb (boolB s t) v.x v.y v.z).1, (comb s v.x v.y v.z).2.1⟩
  · exact ⟨(comb s v.x v.y v.z).2.1, (comb t v.x v.y v.z).2.2, (comb (boolB s t) v.x v.y v.z).1⟩

theorem sg_ofRat (σ : Bool) (q : SFrac) : Real.Eqv (Real.ofRat (sgq σ q)) (sg Real.cring σ (Real.ofRat q)) := by
  cases σ with
  | true => exact Real.eqv_refl _
  | false => exact Real.eqv_symm (Circle.ofRat_neg q)

theorem toV_turnQ (l : Lbl) (v : QQ) : Vec3.Eqv (toV (turnQ l v)) (turn l (toV v)) := by
  obtain ⟨c, s, t⟩ := l
  cases c <;> exact ⟨sg_ofRat _ _, sg_ofRat _ _, sg_ofRat _ _⟩

theorem axis_turn (q : QQ) (l : Lbl) (w : QQ) (e : Vec3) (h0 : Real.Eqv (Real.ofRat w.a) Real.zero) (he : Vec3.Eqv e (toV w))
    (hw : qeq (rot q w) (turnQ l w) = true) : Vec3.Eqv (Vec3.rot (toQ q) e) (turn l e) :=
  have a : Vec3.Eqv (Vec3.rot (toQ q) e) (toV (turnQ l w)) := rot_vertex q h0 he hw
  have b : Vec3.Eqv (toV (turnQ l w)) (turn l (toV w)) := toV_turnQ l w
  have c : Vec3.Eqv (turn l (toV w)) (turn l e) := turn_congr l (Vec3.eqv_symm he)
  Vec3.eqv_trans a (Vec3.eqv_trans b c)

theorem iq_zero : Real.Eqv (Real.ofRat iq.a) Real.zero := Real.eqv_refl _
theorem jq_zero : Real.Eqv (Real.ofRat jq.a) Real.zero := Real.eqv_refl _
theorem kq_zero : Real.Eqv (Real.ofRat kq.a) Real.zero := Real.eqv_refl _
theorem e1_iq : Vec3.Eqv Vec3.e1 (toV iq) := ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
theorem e2_jq : Vec3.Eqv Vec3.e2 (toV jq) := ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩
theorem e3_kq : Vec3.Eqv Vec3.e3 (toV kq) := ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩

/-- A rotation that agrees with a turn on the axes is that turn. -/
theorem eq_turn_of_axes {f : Vec3 → Vec3} (r : Vec3.IsRotation f) (l : Lbl) (h1 : Vec3.Eqv (f Vec3.e1) (turn l Vec3.e1))
    (h2 : Vec3.Eqv (f Vec3.e2) (turn l Vec3.e2)) (h3 : Vec3.Eqv (f Vec3.e3) (turn l Vec3.e3)) (v : Vec3) : Vec3.Eqv (f v) (turn l v) :=
  have a := r.congr (Vec3.coords v)
  have b := Vec3.rotation_combo r v.x v.y v.z Vec3.e1 Vec3.e2 Vec3.e3
  have c := Vec3.add_congr (Vec3.add_congr (Vec3.smul_congr v.x h1) (Vec3.smul_congr v.y h2)) (Vec3.smul_congr v.z h3)
  Vec3.eqv_trans a (Vec3.eqv_trans b (Vec3.eqv_trans c (turn_combo l v)))

/-- `same q l` over the reals: the rotation by `q` is the turn `l`. -/
theorem rot_eq_turn {q : QQ} (hq : q ∈ units) {l : Lbl} (h : same q l = true) (v : Vec3) :
    Vec3.Eqv (Vec3.rot (toQ q) v) (turn l v) :=
  have h12 := Squares.band_true h
  have h' := Squares.band_true h12.1
  eq_turn_of_axes (Vec3.rot_isRotation (normOne_toQ hq)) l (axis_turn q l iq Vec3.e1 iq_zero e1_iq h'.1)
    (axis_turn q l jq Vec3.e2 jq_zero e2_jq h'.2) (axis_turn q l kq Vec3.e3 kq_zero e3_kq h12.2) v

theorem unit_turn {q : QQ} (hq : q ∈ units) : ∃ l, ∀ v, Vec3.Eqv (Vec3.rot (toQ q) v) (turn l v) :=
  let ⟨l, _, h⟩ := Four.any_true _ (all_of_mem units_turns.1 hq); ⟨l, rot_eq_turn hq h⟩

theorem turn_unit (l : Lbl) : ∃ q, q ∈ units ∧ ∀ v, Vec3.Eqv (Vec3.rot (toQ q) v) (turn l v) :=
  let ⟨q, hq, h⟩ := Four.any_true _ (all_of_mem units_turns.2 (mem_labels l)); ⟨q, hq, rot_eq_turn hq h⟩

/-- The point the jitterbug starts from. -/
def start (a b : Real) : Vec3 := ⟨Real.zero, a, b⟩

/-- The turn `l` takes the start to the point `l`. -/
theorem turn_start (a b : Real) (l : Lbl) : Vec3.Eqv (turn l (start a b)) (vec (pt Real.cring a b l)) := by
  have z : ∀ σ, Real.Eqv (sg Real.cring σ Real.zero) Real.zero := fun σ => by
    cases σ with
    | true => exact Real.eqv_refl _
    | false => exact Ring.CRing.neg_zero Real.cring
  obtain ⟨c, s, t⟩ := l
  cases c
  · exact ⟨z _, Real.eqv_refl _, Real.eqv_refl _⟩
  · exact ⟨Real.eqv_refl _, z _, Real.eqv_refl _⟩
  · exact ⟨Real.eqv_refl _, Real.eqv_refl _, z _⟩

/-- **The jitterbug is one point turned**: for all weights `a, b`, its twelve points are the places to which the rotations by
the Hurwitz units take `(0, a, b)`. -/
theorem jitterbug_orbit (a b : Real) (v : Vec3) :
    (∃ l, Vec3.Eqv v (vec (pt Real.cring a b l))) ↔ ∃ q, q ∈ units ∧ Vec3.Eqv v (Vec3.rot (toQ q) (start a b)) :=
  ⟨fun ⟨l, h⟩ => let ⟨q, hq, e⟩ := turn_unit l
     ⟨q, hq, Vec3.eqv_trans h (Vec3.eqv_trans (Vec3.eqv_symm (turn_start a b l)) (Vec3.eqv_symm (e _)))⟩,
   fun ⟨_, hq, h⟩ => let ⟨l, e⟩ := unit_turn hq; ⟨l, Vec3.eqv_trans h (Vec3.eqv_trans (e _) (turn_start a b l))⟩⟩

/-- A rotation of the tetrahedron carries each of the twelve points to one of them. -/
theorem rotation_holds {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) (hT : ∀ v, IsVertex v → IsVertex (f v)) (a b : Real) (l : Lbl) :
    ∃ m, Vec3.Eqv (f (vec (pt Real.cring a b l))) (vec (pt Real.cring a b m)) := by
  obtain ⟨p, hp, e⟩ := (tet_rotation_iff hf).1 hT
  obtain ⟨q, hq, e'⟩ := (jitterbug_orbit a b _).1 ⟨l, Vec3.eqv_refl _⟩
  have c : memQ (mul p q) units = true := all_of_mem (all_of_mem units_group.2.2.2 hp) hq
  obtain ⟨r, hr, er⟩ := Four.any_true _ c
  have s : ∀ v, Vec3.Eqv (Vec3.rot (toQ p) (Vec3.rot (toQ q) v)) (Vec3.rot (toQ r) v) := fun v =>
    Vec3.eqv_trans (Vec3.eqv_symm (Vec3.rot_mul _ _ v)) (Vec3.rot_congr (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (toQ_mul p q))
      ((qeq_iff _ _).1 er)) (Vec3.eqv_refl v))
  exact (jitterbug_orbit a b _).2 ⟨r, hr, Vec3.eqv_trans (hf.congr e') (Vec3.eqv_trans (e _) (s _))⟩

/-- While neither weight is `0`, two units take the start to the same point exactly when they are equal or opposite. -/
theorem orbit_free {a b : Real} (ha : ¬ Real.Eqv a Real.zero) (hb : ¬ Real.Eqv b Real.zero) {p q : QQ} (hp : p ∈ units) (hq : q ∈ units) :
    Vec3.Eqv (Vec3.rot (toQ p) (start a b)) (Vec3.rot (toQ q) (start a b)) ↔ qeq p q = true ∨ qeq p (neg q) = true := by
  constructor
  · intro h
    obtain ⟨l, el⟩ := unit_turn hp
    obtain ⟨m, em⟩ := unit_turn hq
    have e : Vec3.Eqv (vec (pt Real.cring a b l)) (vec (pt Real.cring a b m)) :=
      Vec3.eqv_trans (Vec3.eqv_symm (Vec3.eqv_trans (el _) (turn_start a b l))) (Vec3.eqv_trans h (Vec3.eqv_trans (em _) (turn_start a b m)))
    cases hlm : lblB l m with
    | false => exact ((coincide_end l m hlm e).elim ha hb).elim
    | true =>
      have := (lblB_iff l m).1 hlm
      subst this
      exact (units_two_to_one hp hq).1 fun v => Vec3.eqv_trans (el v) (Vec3.eqv_symm (em v))
  · intro h
    exact (units_two_to_one hp hq).2 h _

/-! ## In terms of the rotations of the tetrahedron -/

/-- A rotation of the tetrahedron: a rotation of space that carries its vertices to its vertices. -/
def Keeps (f : Vec3 → Vec3) : Prop := Vec3.IsRotation f ∧ ∀ v, IsVertex v → IsVertex (f v)

theorem keeps_def (f : Vec3 → Vec3) : Keeps f = (Vec3.IsRotation f ∧ ∀ v, IsVertex v → IsVertex (f v)) := rfl

theorem isRot_of_eqv {f g : Vec3 → Vec3} (hg : Vec3.IsRotation g) (h : ∀ v, Vec3.Eqv (f v) (g v)) : Vec3.IsRotation f where
  congr e := Vec3.eqv_trans (h _) (Vec3.eqv_trans (hg.congr e) (Vec3.eqv_symm (h _)))
  add v w := Vec3.eqv_trans (h _) (Vec3.eqv_trans (hg.add v w) (Vec3.add_congr (Vec3.eqv_symm (h _)) (Vec3.eqv_symm (h _))))
  smul a v := Vec3.eqv_trans (h _) (Vec3.eqv_trans (hg.smul a v) (Vec3.smul_congr a (Vec3.eqv_symm (h _))))
  dot v w := Real.eqv_trans (Vec3.dot_congr (h _) (h _)) (hg.dot v w)
  cross v w := Vec3.eqv_trans (Vec3.cross_congr (h _) (h _)) (Vec3.eqv_trans (hg.cross v w) (Vec3.eqv_symm (h _)))

/-- Each of the twelve turns is a rotation of the tetrahedron. -/
theorem turn_keeps (l : Lbl) : Keeps (turn l) :=
  let ⟨_, hq, e⟩ := turn_unit l
  have r := isRot_of_eqv (Vec3.rot_isRotation (normOne_toQ hq)) (fun v => Vec3.eqv_symm (e v))
  ⟨r, (tet_rotation_iff r).2 ⟨_, hq, fun v => Vec3.eqv_symm (e v)⟩⟩

theorem keeps_turn {f : Vec3 → Vec3} (h : Keeps f) : ∃ l, ∀ v, Vec3.Eqv (f v) (turn l v) :=
  let ⟨_, hq, e⟩ := (tet_rotation_iff h.1).1 h.2
  let ⟨l, e'⟩ := unit_turn hq
  ⟨l, fun v => Vec3.eqv_trans (e v) (e' v)⟩

/-- **The jitterbug is one point turned by the rotations of the tetrahedron**: for all weights `a, b`, its twelve labelled points are the places to
which those rotations take `(0, a, b)`. -/
theorem orbit_rotations (a b : Real) (v : Vec3) :
    (∃ l, Vec3.Eqv v (vec (pt Real.cring a b l))) ↔ ∃ f, Keeps f ∧ Vec3.Eqv v (f (start a b)) :=
  ⟨fun ⟨l, h⟩ => ⟨turn l, turn_keeps l, Vec3.eqv_trans h (Vec3.eqv_symm (turn_start a b l))⟩,
   fun ⟨_, hf, h⟩ => let ⟨l, e⟩ := keeps_turn hf; ⟨l, Vec3.eqv_trans h (Vec3.eqv_trans (e _) (turn_start a b l))⟩⟩

/-- While neither weight is `0`, different labels have different points. -/
theorem pts_inj {a b : Real} (ha : ¬ Real.Eqv a Real.zero) (hb : ¬ Real.Eqv b Real.zero) {l m : Lbl}
    (e : Vec3.Eqv (vec (pt Real.cring a b l)) (vec (pt Real.cring a b m))) : l = m := by
  cases h : lblB l m with
  | false => exact ((coincide_end l m h e).elim ha hb).elim
  | true => exact (lblB_iff l m).1 h

/-- **While neither weight is `0`, two rotations of the tetrahedron take `(0, a, b)` to the same point only if they are the same rotation.** -/
theorem free_rotations {a b : Real} (ha : ¬ Real.Eqv a Real.zero) (hb : ¬ Real.Eqv b Real.zero) {f g : Vec3 → Vec3}
    (hf : Keeps f) (hg : Keeps g) : Vec3.Eqv (f (start a b)) (g (start a b)) ↔ ∀ v, Vec3.Eqv (f v) (g v) := by
  constructor
  · intro h
    obtain ⟨l, el⟩ := keeps_turn hf
    obtain ⟨m, em⟩ := keeps_turn hg
    have := pts_inj ha hb (Vec3.eqv_trans (Vec3.eqv_symm (Vec3.eqv_trans (el _) (turn_start a b l)))
      (Vec3.eqv_trans h (Vec3.eqv_trans (em _) (turn_start a b m))))
    subst this
    exact fun v => Vec3.eqv_trans (el v) (Vec3.eqv_symm (em v))
  · exact fun h => h _

theorem not_one_zero : ¬ Real.Eqv Real.one Real.zero := fun h => Real.zero_ne_one (Real.eqv_symm h)

/-- Different labels are different turns. -/
theorem turn_inj {l m : Lbl} (h : ∀ v, Vec3.Eqv (turn l v) (turn m v)) : l = m :=
  pts_inj (a := Real.one) (b := Real.one) not_one_zero not_one_zero
    (Vec3.eqv_trans (Vec3.eqv_symm (turn_start _ _ l)) (Vec3.eqv_trans (h _) (turn_start _ _ m)))

/-- **Twelve rotations**: each rotation of the tetrahedron is the turn of exactly one label. -/
theorem twelve {f : Vec3 → Vec3} (h : Keeps f) : ∃ l, (∀ v, Vec3.Eqv (f v) (turn l v)) ∧ ∀ m, (∀ v, Vec3.Eqv (f v) (turn m v)) → m = l :=
  let ⟨l, e⟩ := keeps_turn h
  ⟨l, e, fun _ e' => turn_inj fun v => Vec3.eqv_trans (Vec3.eqv_symm (e' v)) (e v)⟩

theorem keeps_comp {f g : Vec3 → Vec3} (hf : Keeps f) (hg : Keeps g) : Keeps (fun v => f (g v)) :=
  ⟨{ congr := fun e => hf.1.congr (hg.1.congr e)
     add := fun v w => Vec3.eqv_trans (hf.1.congr (hg.1.add v w)) (hf.1.add _ _)
     smul := fun a v => Vec3.eqv_trans (hf.1.congr (hg.1.smul a v)) (hf.1.smul _ _)
     dot := fun v w => Real.eqv_trans (hf.1.dot _ _) (hg.1.dot v w)
     cross := fun v w => Vec3.eqv_trans (hf.1.cross _ _) (hf.1.congr (hg.1.cross v w)) },
   fun v h => hf.2 _ (hg.2 v h)⟩

/-- **A rotation of the tetrahedron carries the jitterbug's points to its points**, by one relabelling for all weights. -/
theorem holds_uniform {f : Vec3 → Vec3} (hf : Keeps f) (l : Lbl) :
    ∃ m, ∀ a b, Vec3.Eqv (f (vec (pt Real.cring a b l))) (vec (pt Real.cring a b m)) :=
  let ⟨m, e⟩ := keeps_turn (keeps_comp hf (turn_keeps l))
  ⟨m, fun a b => Vec3.eqv_trans (hf.1.congr (Vec3.eqv_symm (turn_start a b l))) (Vec3.eqv_trans (e _) (turn_start a b m))⟩

/-- A rotation of the tetrahedron has an inverse that is one. -/
theorem keeps_inv {f : Vec3 → Vec3} (hf : Keeps f) : ∃ g, Keeps g ∧ ∀ v, Vec3.Eqv (f (g v)) v := by
  obtain ⟨p, hp, e⟩ := (tet_rotation_iff hf.1).1 hf.2
  have c := all_of_mem units_inverse.2 hp
  have c1 := Squares.band_true c
  have c2 := Squares.band_true c1.1
  have c3 := Squares.band_true c2.1
  have c4 := Squares.band_true c3.1
  obtain ⟨r, hr, er⟩ := Four.any_true _ c4.1
  have R := Vec3.rot_isRotation (normOne_toQ hr)
  refine ⟨Vec3.rot (toQ r), ⟨R, (tet_rotation_iff R).2 ⟨r, hr, fun _ => Vec3.eqv_refl _⟩⟩, fun v => ?_⟩
  have k : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (toQ p) (toQ r)) (toQ oneQ) :=
    NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl _) (NumberTheory.Quat.eqv_symm ((qeq_iff _ _).1 er)))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (toQ_mul _ _)) ((qeq_iff _ _).1 c4.2))
  have n1 : Quat.NormOne (toQ oneQ) := normOne_toQ (List.Mem.head _)
  exact Vec3.eqv_trans (e _) (Vec3.eqv_trans (Vec3.eqv_symm (Vec3.rot_mul _ _ v)) (Vec3.eqv_trans (Vec3.rot_congr k (Vec3.eqv_refl v))
    ((Vec3.rot_trivial_iff n1).2 (Or.inl (NumberTheory.Quat.eqv_refl _)) v)))

/-- It reaches every point, again uniformly in the weights. -/
theorem holds_onto {f : Vec3 → Vec3} (hf : Keeps f) (m : Lbl) :
    ∃ l, ∀ a b, Vec3.Eqv (f (vec (pt Real.cring a b l))) (vec (pt Real.cring a b m)) :=
  let ⟨_, hg, e⟩ := keeps_inv hf
  let ⟨l, h⟩ := holds_uniform hg m
  ⟨l, fun a b => Vec3.eqv_trans (hf.1.congr (Vec3.eqv_symm (h a b))) (e _)⟩

/-- If a weight is `0`, two different labels have the same point. -/
theorem not_free {a b : Real} (h : Real.Eqv a Real.zero ∨ Real.Eqv b Real.zero) : ∃ l m : Lbl, l ≠ m ∧
    Vec3.Eqv (vec (pt Real.cring a b l)) (vec (pt Real.cring a b m)) :=
  h.elim (fun h => ⟨(.x, true, true), (.x, false, true), (fun e => Bool.noConfusion (congrArg (fun p => p.2.1) e)), end_a Real.cring h .x true⟩)
    (fun h => ⟨(.x, true, true), (.x, true, false), (fun e => Bool.noConfusion (congrArg (fun p => p.2.2) e)), end_b Real.cring h .x true⟩)

theorem sg_inj {u : Real} (h : ¬ Real.Eqv u Real.zero) {s s' : Bool} (e : Real.Eqv (sg Real.cring s u) (sg Real.cring s' u)) : s = s' := by
  cases s <;> cases s'
  · rfl
  · exact (h (sg_false_true e)).elim
  · exact (h (sg_true_false e)).elim
  · rfl

/-- **At the end `b = 0` the points coincide exactly in pairs**: two labels share a point iff they differ at most in the sign of `b`. -/
theorem pairs_b {a b : Real} (ha : ¬ Real.Eqv a Real.zero) (hb : Real.Eqv b Real.zero) : ∀ l m : Lbl,
    PEqv Real.cring (pt Real.cring a b l) (pt Real.cring a b m) ↔ l.1 = m.1 ∧ l.2.1 = m.2.1 := by
  have z := fun t => sg_zero Real.cring hb t
  intro l m
  constructor
  · intro h
    obtain ⟨c, s, t⟩ := l
    obtain ⟨c', s', t'⟩ := m
    have S : ∀ s s' : Bool, Real.Eqv (sg Real.cring s a) (sg Real.cring s' a) → s = s' := fun s s' e => by
      cases s <;> cases s'
      · rfl
      · exact (ha (sg_false_true e)).elim
      · exact (ha (sg_true_false e)).elim
      · rfl
    cases c <;> cases c'
    · exact ⟨rfl, S _ _ h.2.1⟩
    · exact (ha (zero_sg s (Real.eqv_symm h.2.1))).elim
    · exact (ha (zero_sg _ h.1)).elim
    · exact (ha (zero_sg _ h.2.1)).elim
    · exact ⟨rfl, S _ _ h.2.2⟩
    · exact (ha (sg_zero' _ h.2.2)).elim
    · exact (ha (sg_zero' _ h.1)).elim
    · exact (ha (zero_sg _ h.2.2)).elim
    · exact ⟨rfl, S _ _ h.1⟩
  · intro ⟨h1, h2⟩
    obtain ⟨c, s, t⟩ := l
    obtain ⟨c', s', t'⟩ := m
    cases h1; cases h2
    have w := Real.eqv_trans (z t) (Real.eqv_symm (z t'))
    cases c
    · exact ⟨Real.eqv_refl _, Real.eqv_refl _, w⟩
    · exact ⟨w, Real.eqv_refl _, Real.eqv_refl _⟩
    · exact ⟨Real.eqv_refl _, w, Real.eqv_refl _⟩

/-- The same at the end `a = 0`: the labels differ at most in the sign of `a`. -/
theorem pairs_a {a b : Real} (ha : Real.Eqv a Real.zero) (hb : ¬ Real.Eqv b Real.zero) : ∀ l m : Lbl,
    PEqv Real.cring (pt Real.cring a b l) (pt Real.cring a b m) ↔ l.1 = m.1 ∧ l.2.2 = m.2.2 := by
  have z := fun t => sg_zero Real.cring ha t
  intro l m
  constructor
  · intro h
    obtain ⟨c, s, t⟩ := l
    obtain ⟨c', s', t'⟩ := m
    cases c <;> cases c'
    · exact ⟨rfl, sg_inj hb h.2.2⟩
    · exact (hb (zero_sg _ h.1)).elim
    · exact (hb (sg_zero' _ h.2.2)).elim
    · exact (hb (sg_zero' _ h.1)).elim
    · exact ⟨rfl, sg_inj hb h.1⟩
    · exact (hb (zero_sg _ h.2.1)).elim
    · exact (hb (zero_sg _ h.2.2)).elim
    · exact (hb (sg_zero' _ h.2.1)).elim
    · exact ⟨rfl, sg_inj hb h.2.1⟩
  · intro ⟨h1, h2⟩
    obtain ⟨c, s, t⟩ := l
    obtain ⟨c', s', t'⟩ := m
    cases h1; cases h2
    have w := Real.eqv_trans (z s) (Real.eqv_symm (z s'))
    cases c
    · exact ⟨Real.eqv_refl _, w, Real.eqv_refl _⟩
    · exact ⟨Real.eqv_refl _, Real.eqv_refl _, w⟩
    · exact ⟨w, Real.eqv_refl _, Real.eqv_refl _⟩

theorem lt_neg {x y : Real} (h : Real.Lt x y) : Real.Lt (Real.neg y) (Real.neg x) :=
  Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (Ring.v 1 + -Ring.v 0) (-Ring.v 0 + -(-Ring.v 1)) rfl) h
theorem nz : Real.Eqv (Real.neg Real.zero) Real.zero := Ring.CRing.neg_zero Real.cring

theorem ap_sg {u : Real} (h : Real.Apart u Real.zero) : ∀ s, Real.Apart (sg Real.cring s u) Real.zero
  | true => h
  | false => h.elim (fun h => Or.inr (Real.lt_congr' nz (Real.eqv_refl _) (lt_neg h))) (fun h => Or.inl (Real.lt_congr' (Real.eqv_refl _) nz (lt_neg h)))

theorem ap_flip {u : Real} (h : Real.Apart u Real.zero) : Real.Apart u (Real.neg u) :=
  h.elim (fun h => Or.inl (Real.lt_trans' h (Real.lt_congr' nz (Real.eqv_refl _) (lt_neg h))))
    (fun h => Or.inr (Real.lt_trans' (Real.lt_congr' (Real.eqv_refl _) nz (lt_neg h)) h))

/-- Two points are apart: some coordinate is. -/
def VApart (v w : Vec3) : Prop := Real.Apart v.x w.x ∨ Real.Apart v.y w.y ∨ Real.Apart v.z w.z

theorem ap_ss {u : Real} (h : Real.Apart u Real.zero) : ∀ s s', s ≠ s' → Real.Apart (sg Real.cring s u) (sg Real.cring s' u)
  | true, true, n => (n rfl).elim
  | false, false, n => (n rfl).elim
  | true, false, _ => ap_flip h
  | false, true, _ => Real.apart_symm (ap_flip h)

/-- **With both weights apart from `0`, the twelve points are pairwise apart.** -/
theorem pts_apart {a b : Real} (ha : Real.Apart a Real.zero) (hb : Real.Apart b Real.zero) (l m : Lbl) (hne : l ≠ m) :
    VApart (vec (pt Real.cring a b l)) (vec (pt Real.cring a b m)) := by
  obtain ⟨c, s, t⟩ := l
  obtain ⟨c', s', t'⟩ := m
  have A := fun s => ap_sg ha s
  have B := fun s => ap_sg hb s
  have A' := fun s => Real.apart_symm (A s)
  have B' := fun s => Real.apart_symm (B s)
  cases c <;> cases c'
  · cases Bool.decEq s s' with
    | isFalse n => exact Or.inr (Or.inl (ap_ss ha _ _ n))
    | isTrue e => cases Bool.decEq t t' with
      | isFalse n => exact Or.inr (Or.inr (ap_ss hb _ _ n))
      | isTrue e' => subst e; subst e'; exact (hne rfl).elim
  · exact Or.inl (B' _)
  · exact Or.inl (A' _)
  · exact Or.inl (B _)
  · cases Bool.decEq s s' with
    | isFalse n => exact Or.inr (Or.inr (ap_ss ha _ _ n))
    | isTrue e => cases Bool.decEq t t' with
      | isFalse n => exact Or.inl (ap_ss hb _ _ n)
      | isTrue e' => subst e; subst e'; exact (hne rfl).elim
  · exact Or.inr (Or.inl (B' _))
  · exact Or.inl (A _)
  · exact Or.inr (Or.inl (B _))
  · cases Bool.decEq s s' with
    | isFalse n => exact Or.inl (ap_ss ha _ _ n)
    | isTrue e => cases Bool.decEq t t' with
      | isFalse n => exact Or.inr (Or.inl (ap_ss hb _ _ n))
      | isTrue e' => subst e; subst e'; exact (hne rfl).elim

end Orbit
end Geometry
