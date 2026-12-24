import Geometry.«72_AQuaternionRotatesSpaceByTwiceItsAngle»
import Geometry.«75_EnclosingACenterTakesCornersAtBothEndsOfEveryDirection»
import Geometry.«76_TurningOnePointByTheTetrahedronsRotationsMakesTheJitterbug»

/-!
# 78 — Every turn of space reverses one direction and then another

(Title and readings approved by the author 2026-12-23.) No axioms.

*Reversing the direction* `n`, a unit vector, sends `n` to `−n` and keeps every vector across it (`Mirror.mirror`, `Mirror.mirror_reverses`, `Mirror.mirror_keeps`): a mirror. It keeps scalar products and
reverses orientation (`Mirror.mirror_dot`, `Mirror.mirror_cross_unit`).

* **Two reversals are a turn** (`Mirror.two_reversals`): reversing `n` and then `m` is the rotation by the unit quaternion `m · n + n × m`. When `n × m` is apart from `0`, this is a turn by twice the angle between the two
  directions (`Mirror.angle`, with 72).
* **Every rotation that moves some vector is two reversals** (`Mirror.rotation_is_two_reversals`), *moves* meaning that some coordinate changes by an amount apart from zero. For every rotation
  this holds doubly refuted (`Mirror.rotation_two_reversals`): one that moves nothing is one reversal done twice. The title is to be read with this restriction, and it cannot be dropped here: outright for all rotations, the claim would name
  a zero among any three reals whose products in pairs are zero (`Mirror.llpo3`).
* **Reversing the three axes one after another reverses all of space** (`Mirror.three_reversals`): `v ↦ −v`, which is what conjugation, the reversal of the quaternions, does to space (`Mirror.conj_space`; 46).
-/

namespace Geometry
open NumberTheory
open Circle
namespace Mirror

/-- Reversing the direction `n` (a unit vector): `v − 2 (n · v) n`. -/
def mirror (n v : Vec3) : Vec3 := Vec3.add v (Vec3.smul (Real.neg (Real.add (Vec3.dot n v) (Vec3.dot n v))) n)

theorem mirror_def (n v : Vec3) : mirror n v = Vec3.add v (Vec3.smul (Real.neg (Real.add (Vec3.dot n v) (Vec3.dot n v))) n) := rfl

/-- The same without assuming `n` a unit vector: `|n|² v − 2 (n · v) n`. -/
def refl2 (n v : Vec3) : Vec3 :=
  Vec3.add (Vec3.smul (Vec3.dot n n) v) (Vec3.smul (Real.neg (Real.add (Vec3.dot n v) (Vec3.dot n v))) n)

theorem refl2_eqv {n : Vec3} (hn : Real.Eqv (Vec3.dot n n) Real.one) (v : Vec3) : Vec3.Eqv (refl2 n v) (mirror n v) :=
  have e : ∀ x y : Real, Real.Eqv (Real.add (Real.mul (Vec3.dot n n) x) y) (Real.add x y) := fun x y =>
    Real.add_congr (Real.eqv_trans (Real.mul_congr hn (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x)) (Real.eqv_refl y)
  ⟨e _ _, e _ _, e _ _⟩

theorem mirror_congr (n : Vec3) {v w : Vec3} (h : Vec3.Eqv v w) : Vec3.Eqv (mirror n v) (mirror n w) :=
  have d := Vec3.dot_congr (Vec3.eqv_refl n) h
  have c : ∀ x : Real, Real.Eqv (Real.mul (Real.neg (Real.add (Vec3.dot n v) (Vec3.dot n v))) x)
      (Real.mul (Real.neg (Real.add (Vec3.dot n w) (Vec3.dot n w))) x) := fun x =>
    Real.mul_congr (Real.neg_congr (Real.add_congr d d)) (Real.eqv_refl x)
  ⟨Real.add_congr h.1 (c _), Real.add_congr h.2.1 (c _), Real.add_congr h.2.2 (c _)⟩

/-- **It reverses `n`** … -/
theorem mirror_reverses {n : Vec3} (hn : Real.Eqv (Vec3.dot n n) Real.one) : Vec3.Eqv (mirror n n) (Vec3.neg n) :=
  have e : ∀ x : Real, Real.Eqv (Real.add x (Real.mul (Real.neg (Real.add (Vec3.dot n n) (Vec3.dot n n))) x)) (Real.neg x) := fun x =>
    Real.eqv_trans (Real.add_congr (Real.eqv_refl x) (Real.mul_congr (Real.neg_congr (Real.add_congr hn hn)) (Real.eqv_refl x)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (Ring.v 0 + -(1 + 1) * Ring.v 0) (-Ring.v 0) rfl)
  ⟨e _, e _, e _⟩

/-- … **and nothing else**: it keeps every vector across `n`. -/
theorem mirror_keeps {n v : Vec3} (h : Real.Eqv (Vec3.dot n v) Real.zero) : Vec3.Eqv (mirror n v) v :=
  have e : ∀ x y : Real, Real.Eqv (Real.add x (Real.mul (Real.neg (Real.add (Vec3.dot n v) (Vec3.dot n v))) y)) x := fun x y =>
    Real.eqv_trans (Real.add_congr (Real.eqv_refl x) (Real.mul_congr (Real.neg_congr (Real.add_congr h h)) (Real.eqv_refl y)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (Ring.v 0 + -(0 + 0) * Ring.v 1) (Ring.v 0) rfl)
  ⟨e _ _, e _ _, e _ _⟩

/-- The quaternion of two reversals, first of `n`, then of `m`: `m · n + n × m`. -/
def pairQ (m n : Vec3) : Quat := ⟨Vec3.dot m n, (Vec3.cross n m).x, (Vec3.cross n m).y, (Vec3.cross n m).z⟩

theorem pairQ_def (m n : Vec3) : pairQ m n = ⟨Vec3.dot m n, (Vec3.cross n m).x, (Vec3.cross n m).y, (Vec3.cross n m).z⟩ := rfl

theorem pairQ_nsq (m n : Vec3) : Real.Eqv (Quat.nsq (pairQ m n)) (Real.mul (Vec3.dot m m) (Vec3.dot n n)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [m.x, m.y, m.z, n.x, n.y, n.z])
    ((Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5) * (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5)
      + (Ring.v 4 * Ring.v 2 + -(Ring.v 5 * Ring.v 1)) * (Ring.v 4 * Ring.v 2 + -(Ring.v 5 * Ring.v 1))
      + (Ring.v 5 * Ring.v 0 + -(Ring.v 3 * Ring.v 2)) * (Ring.v 5 * Ring.v 0 + -(Ring.v 3 * Ring.v 2))
      + (Ring.v 3 * Ring.v 1 + -(Ring.v 4 * Ring.v 0)) * (Ring.v 3 * Ring.v 1 + -(Ring.v 4 * Ring.v 0)))
    ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) * (Ring.v 3 * Ring.v 3 + Ring.v 4 * Ring.v 4 + Ring.v 5 * Ring.v 5)) rfl

theorem pairQ_normOne {m n : Vec3} (hm : Real.Eqv (Vec3.dot m m) Real.one) (hn : Real.Eqv (Vec3.dot n n) Real.one) :
    Quat.NormOne (pairQ m n) :=
  Real.eqv_trans (pairQ_nsq m n) (Real.eqv_trans (Real.mul_congr hm hn) (Ring.CRing.one_mul Real.cring Real.one))

/-! ### Expressions for the normalizer -/

def dE (u v : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.Expr := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def cE (u v : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.Expr × Ring.Expr × Ring.Expr :=
  (u.2.1 * v.2.2 + -(u.2.2 * v.2.1), u.2.2 * v.1 + -(u.1 * v.2.2), u.1 * v.2.1 + -(u.2.1 * v.1))
def r2E (n v : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.Expr × Ring.Expr × Ring.Expr :=
  (dE n n * v.1 + -(dE n v + dE n v) * n.1, dE n n * v.2.1 + -(dE n v + dE n v) * n.2.1, dE n n * v.2.2 + -(dE n v + dE n v) * n.2.2)
/-- `rot_formula` as expressions. -/
def fE (s : Ring.Expr) (w v : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.Expr × Ring.Expr × Ring.Expr :=
  ((s * s + -(dE w w)) * v.1 + (dE w v + dE w v) * w.1 + (s + s) * (cE w v).1,
   (s * s + -(dE w w)) * v.2.1 + (dE w v + dE w v) * w.2.1 + (s + s) * (cE w v).2.1,
   (s * s + -(dE w w)) * v.2.2 + (dE w v + dE w v) * w.2.2 + (s + s) * (cE w v).2.2)

def nn (i : Nat) : Ring.Expr × Ring.Expr × Ring.Expr := (Ring.v i, Ring.v (i + 1), Ring.v (i + 2))
def twoE : Ring.Expr × Ring.Expr × Ring.Expr := r2E (nn 0) (r2E (nn 3) (nn 6))
def turnE : Ring.Expr × Ring.Expr × Ring.Expr := fE (dE (nn 0) (nn 3)) (cE (nn 3) (nn 0)) (nn 6)
set_option maxRecDepth 100000 in
theorem two_x : Ring.check twoE.1 turnE.1 = true := rfl
set_option maxRecDepth 100000 in
theorem two_y : Ring.check twoE.2.1 turnE.2.1 = true := rfl
set_option maxRecDepth 100000 in
theorem two_z : Ring.check twoE.2.2 turnE.2.2 = true := rfl

/-- A triple of expressions, evaluated. -/
def evV (ρ : Nat → Real) (E : Ring.Expr × Ring.Expr × Ring.Expr) : Vec3 := ⟨Ring.eval Real.cring ρ E.1, Ring.eval Real.cring ρ E.2.1, Ring.eval Real.cring ρ E.2.2⟩
theorem ev_r2 (ρ : Nat → Real) (n v : Ring.Expr × Ring.Expr × Ring.Expr) : evV ρ (r2E n v) = refl2 (evV ρ n) (evV ρ v) := rfl
theorem ev_d (ρ : Nat → Real) (n v : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.eval Real.cring ρ (dE n v) = Vec3.dot (evV ρ n) (evV ρ v) := rfl
theorem ev_c (ρ : Nat → Real) (n v : Ring.Expr × Ring.Expr × Ring.Expr) : evV ρ (cE n v) = Vec3.cross (evV ρ n) (evV ρ v) := rfl
/-- The right side of `Axis.rot_formula`. -/
def act (a : Real) (w v : Vec3) : Vec3 :=
  Vec3.add (Vec3.add (Vec3.smul (Real.add (Real.mul a a) (Real.neg (Vec3.dot w w))) v) (Vec3.smul (Real.add (Vec3.dot w v) (Vec3.dot w v)) w))
    (Vec3.smul (Real.add a a) (Vec3.cross w v))
theorem ev_f (ρ : Nat → Real) (s : Ring.Expr) (w v : Ring.Expr × Ring.Expr × Ring.Expr) :
    evV ρ (fE s w v) = act (Ring.eval Real.cring ρ s) (evV ρ w) (evV ρ v) := rfl
theorem ev_check {E F : Ring.Expr × Ring.Expr × Ring.Expr} (ρ : Nat → Real) (h1 : Ring.check E.1 F.1 = true) (h2 : Ring.check E.2.1 F.2.1 = true)
    (h3 : Ring.check E.2.2 F.2.2 = true) : Vec3.Eqv (evV ρ E) (evV ρ F) :=
  ⟨Ring.eqv_of_check Real.cring ρ _ _ h1, Ring.eqv_of_check Real.cring ρ _ _ h2, Ring.eqv_of_check Real.cring ρ _ _ h3⟩
theorem ev_0 (m n v : Vec3) : evV (Ring.env Real.cring [m.x, m.y, m.z, n.x, n.y, n.z, v.x, v.y, v.z]) (nn 0) = m := rfl
theorem ev_3 (m n v : Vec3) : evV (Ring.env Real.cring [m.x, m.y, m.z, n.x, n.y, n.z, v.x, v.y, v.z]) (nn 3) = n := rfl
theorem ev_6 (m n v : Vec3) : evV (Ring.env Real.cring [m.x, m.y, m.z, n.x, n.y, n.z, v.x, v.y, v.z]) (nn 6) = v := rfl

/-- **Reversing `n` and then `m` is turning by `m · n + n × m`**, for all vectors, lengths included. -/
theorem refl2_refl2 (m n v : Vec3) : Vec3.Eqv (refl2 m (refl2 n v)) (Vec3.rot (pairQ m n) v) := by
  have h : Vec3.Eqv (Vec3.rot (pairQ m n) v) (act (Vec3.dot m n) (Vec3.cross n m) v) := Axis.rot_formula (Vec3.dot m n) (Vec3.cross n m) v
  have k := ev_check (E := r2E (nn 0) (r2E (nn 3) (nn 6))) (F := fE (dE (nn 0) (nn 3)) (cE (nn 3) (nn 0)) (nn 6))
    (Ring.env Real.cring [m.x, m.y, m.z, n.x, n.y, n.z, v.x, v.y, v.z]) two_x two_y two_z
  rw [ev_r2, ev_r2, ev_f, ev_d, ev_c, ev_0, ev_3, ev_6] at k
  exact Vec3.eqv_trans k (Vec3.eqv_symm h)

/-- **Two reversals are a turn**: reversing the direction `n` and then the direction `m` is the rotation by the unit quaternion `m · n + n × m`. -/
theorem two_reversals {m n : Vec3} (hm : Real.Eqv (Vec3.dot m m) Real.one) (hn : Real.Eqv (Vec3.dot n n) Real.one) (v : Vec3) :
    Vec3.Eqv (mirror m (mirror n v)) (Vec3.rot (pairQ m n) v) :=
  Vec3.eqv_trans (mirror_congr m (Vec3.eqv_symm (refl2_eqv hn v))) (Vec3.eqv_trans (Vec3.eqv_symm (refl2_eqv hm _)) (refl2_refl2 m n v))

theorem reversals_isRotation {m n : Vec3} (hm : Real.Eqv (Vec3.dot m m) Real.one) (hn : Real.Eqv (Vec3.dot n n) Real.one) :
    Vec3.IsRotation (fun v => mirror m (mirror n v)) :=
  Orbit.isRot_of_eqv (Vec3.rot_isRotation (pairQ_normOne hm hn)) (two_reversals hm hn)

theorem unit_of_pos {w : Vec3} (h : Real.Pos (Vec3.dot w w)) : ∃ k, Real.Eqv (Vec3.dot (Vec3.smul k w) (Vec3.smul k w)) Real.one := by
  let s := Real.sqrt (Vec3.dot w w)
  have hs : Real.Eqv (Real.mul s s) (Vec3.dot w w) := Real.sqrt_mul_self (Real.nonNeg_of_pos h)
  obtain ⟨y, _, hy⟩ := Corners.inv_pos h
  refine ⟨Real.mul s y, Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.sqrt (Vec3.dot w w), y, w.x, w.y, w.z])
    (Ring.v 0 * Ring.v 1 * Ring.v 2 * (Ring.v 0 * Ring.v 1 * Ring.v 2) + Ring.v 0 * Ring.v 1 * Ring.v 3 * (Ring.v 0 * Ring.v 1 * Ring.v 3)
      + Ring.v 0 * Ring.v 1 * Ring.v 4 * (Ring.v 0 * Ring.v 1 * Ring.v 4))
    ((Ring.v 0 * Ring.v 0) * Ring.v 1 * ((Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3 + Ring.v 4 * Ring.v 4) * Ring.v 1)) rfl) ?_⟩
  exact Real.eqv_trans (Real.mul_congr (Real.eqv_trans (Real.mul_congr hs (Real.eqv_refl y)) hy) hy) (Ring.CRing.one_mul Real.cring Real.one)

/-- A unit vector has a unit vector across it. -/
theorem exists_across {u : Vec3} (hu : Real.Eqv (Vec3.dot u u) Real.one) :
    ∃ v : Vec3, Real.Eqv (Vec3.dot v v) Real.one ∧ Real.Eqv (Vec3.dot v u) Real.zero := by
  have go : ∀ w : Vec3, Real.Eqv (Vec3.dot w u) Real.zero → Real.Pos (Vec3.dot w w) →
      ∃ v : Vec3, Real.Eqv (Vec3.dot v v) Real.one ∧ Real.Eqv (Vec3.dot v u) Real.zero := fun w h p => by
    obtain ⟨k, hk⟩ := unit_of_pos p
    exact ⟨_, hk, Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [k, w.x, w.y, w.z, u.x, u.y, u.z])
      (Ring.v 0 * Ring.v 1 * Ring.v 4 + Ring.v 0 * Ring.v 2 * Ring.v 5 + Ring.v 0 * Ring.v 3 * Ring.v 6)
      (Ring.v 0 * (Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + Ring.v 3 * Ring.v 6)) rfl)
      (Real.eqv_trans (Real.mul_congr (Real.eqv_refl k) h) (Ring.CRing.mul_zero Real.cring k))⟩
  have ρ := Ring.env Real.cring [u.x, u.y, u.z]
  cases Corners.pos_split (Real.pos_congr (Real.eqv_symm hu) Real.pos_one) with
  | inl h =>
    exact go ⟨Real.neg u.y, u.x, Real.zero⟩
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u.x, u.y, u.z]) (-Ring.v 1 * Ring.v 0 + Ring.v 0 * Ring.v 1 + 0 * Ring.v 2) 0 rfl)
      (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u.x, u.y]) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)
        (-Ring.v 1 * -Ring.v 1 + Ring.v 0 * Ring.v 0 + 0 * 0) rfl) h)
  | inr h =>
    exact go ⟨Real.zero, Real.neg u.z, u.y⟩
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u.x, u.y, u.z]) (0 * Ring.v 0 + -Ring.v 2 * Ring.v 1 + Ring.v 1 * Ring.v 2) 0 rfl)
      (Real.pos_of_pos_of_le h (Corners.le_of_sub (Real.nonNeg_mul_self u.y) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u.y, u.z])
        (Ring.v 0 * Ring.v 0) (0 * 0 + -Ring.v 1 * -Ring.v 1 + Ring.v 0 * Ring.v 0 + -(Ring.v 1 * Ring.v 1)) rfl)))

def mE : Ring.Expr × Ring.Expr × Ring.Expr := (Ring.v 0 * (nn 5).1 + Ring.v 1 * (cE (nn 2) (nn 5)).1,
  Ring.v 0 * (nn 5).2.1 + Ring.v 1 * (cE (nn 2) (nn 5)).2.1, Ring.v 0 * (nn 5).2.2 + Ring.v 1 * (cE (nn 2) (nn 5)).2.2)
def mmE : Ring.Expr := Ring.v 0 * Ring.v 0 * dE (nn 5) (nn 5) + Ring.v 1 * Ring.v 1 * (dE (nn 2) (nn 2) * dE (nn 5) (nn 5) + -(dE (nn 5) (nn 2) * dE (nn 5) (nn 2)))
def crE (i : Ring.Expr) (j : Ring.Expr) : Ring.Expr := Ring.v 1 * i * dE (nn 5) (nn 5) + -(Ring.v 1 * j * dE (nn 5) (nn 2))
theorem mm_ok : Ring.check (dE mE mE) mmE = true := rfl
theorem mv_ok : Ring.check (dE mE (nn 5)) (Ring.v 0 * dE (nn 5) (nn 5)) = true := rfl
theorem cr_x : Ring.check (cE (nn 5) mE).1 (crE (Ring.v 2) (Ring.v 5)) = true := rfl
theorem cr_y : Ring.check (cE (nn 5) mE).2.1 (crE (Ring.v 3) (Ring.v 6)) = true := rfl
theorem cr_z : Ring.check (cE (nn 5) mE).2.2 (crE (Ring.v 4) (Ring.v 7)) = true := rfl

/-- For a unit `v` across a unit `u` and `c² + s² = 1`, the pair `c v + s (u × v)`, `v` has the quaternion `c + s u`. -/
theorem pair_of_axis {c s : Real} {u v : Vec3} (hu : Real.Eqv (Vec3.dot u u) Real.one) (hv : Real.Eqv (Vec3.dot v v) Real.one)
    (h : Real.Eqv (Vec3.dot v u) Real.zero) (hcs : Real.Eqv (Real.add (Real.mul c c) (Real.mul s s)) Real.one) :
    Real.Eqv (Vec3.dot (Vec3.add (Vec3.smul c v) (Vec3.smul s (Vec3.cross u v))) (Vec3.add (Vec3.smul c v) (Vec3.smul s (Vec3.cross u v)))) Real.one ∧
    NumberTheory.Quat.Eqv (pairQ (Vec3.add (Vec3.smul c v) (Vec3.smul s (Vec3.cross u v))) v)
      ⟨c, Real.mul s u.x, Real.mul s u.y, Real.mul s u.z⟩ := by
  have co : ∀ {A k t : Real}, Real.Eqv A (Real.add (Real.mul (Real.mul s t) (Vec3.dot v v)) (Real.neg (Real.mul (Real.mul s k) (Vec3.dot v u)))) →
      Real.Eqv A (Real.mul s t) := fun {A k t} e =>
    Real.eqv_trans e (Real.eqv_trans (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hv) (Real.neg_congr (Real.mul_congr (Real.eqv_refl _) h)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.mul s t, Real.mul s k]) (Ring.v 0 * 1 + -(Ring.v 1 * 0)) (Ring.v 0) rfl))
  refine ⟨?_, ?_, co (k := v.x) ?_, co (k := v.y) ?_, co (k := v.z) ?_⟩
  · have e : Real.Eqv _ (Real.add (Real.mul (Real.mul c c) (Vec3.dot v v)) (Real.mul (Real.mul s s)
        (Real.add (Real.mul (Vec3.dot u u) (Vec3.dot v v)) (Real.neg (Real.mul (Vec3.dot v u) (Vec3.dot v u)))))) :=
      Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, u.x, u.y, u.z, v.x, v.y, v.z]) (dE mE mE) mmE mm_ok
    exact Real.eqv_trans e (Real.eqv_trans (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hv) (Real.mul_congr (Real.eqv_refl _)
      (Real.add_congr (Real.mul_congr hu hv) (Real.neg_congr (Real.mul_congr h h)))))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s]) (Ring.v 0 * Ring.v 0 * 1 + Ring.v 1 * Ring.v 1 * (1 * 1 + -(0 * 0)))
        (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl) hcs))
  · have e : Real.Eqv _ (Real.mul c (Vec3.dot v v)) := Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, u.x, u.y, u.z, v.x, v.y, v.z]) (dE mE (nn 5)) (Ring.v 0 * dE (nn 5) (nn 5)) mv_ok
    exact Real.eqv_trans e (Real.eqv_trans (Real.mul_congr (Real.eqv_refl c) hv) (Ring.CRing.mul_one Real.cring c))
  · exact Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, u.x, u.y, u.z, v.x, v.y, v.z]) (cE (nn 5) mE).1 (crE (Ring.v 2) (Ring.v 5)) cr_x
  · exact Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, u.x, u.y, u.z, v.x, v.y, v.z]) (cE (nn 5) mE).2.1 (crE (Ring.v 3) (Ring.v 6)) cr_y
  · exact Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, s, u.x, u.y, u.z, v.x, v.y, v.z]) (cE (nn 5) mE).2.2 (crE (Ring.v 4) (Ring.v 7)) cr_z

theorem of_axis (u : Vec3) (hu : Real.Eqv (Vec3.dot u u) Real.one) (θ : Real) : ∃ m n : Vec3, Real.Eqv (Vec3.dot m m) Real.one ∧
    Real.Eqv (Vec3.dot n n) Real.one ∧ NumberTheory.Quat.Eqv (pairQ m n) (Axis.axisQ u θ) :=
  let ⟨v, hv, h⟩ := exists_across hu
  have p := pair_of_axis hu hv h (cexpR_onCircle θ)
  ⟨_, v, p.1, hv, p.2⟩

theorem apart_mul {a b : Real} (h : Real.Apart (Real.mul a b) Real.zero) : Real.Apart a Real.zero :=
  let ⟨y, hy⟩ := Real.exists_inv_of_apart_zero h
  Real.apart_zero_of_mul_eqv_one (y := Real.mul b y) (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b, y])
    (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 0 * Ring.v 1 * Ring.v 2) rfl) hy)

theorem apart_add {a b : Real} (h : Real.Apart (Real.add a b) Real.zero) : Real.Apart a Real.zero ∨ Real.Apart b Real.zero :=
  h.elim (fun l => (Corners.pos_split (Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) (-(Ring.v 0 + Ring.v 1))
      (-Ring.v 0 + -Ring.v 1) rfl) (Corners.pos_neg_of_lt l))).elim (fun p => Or.inl (Corners.apart_of_pos_neg p)) (fun p => Or.inr (Corners.apart_of_pos_neg p)))
    (fun l => (Corners.pos_split ((Real.pos_iff_lt _).2 l)).elim (fun p => Or.inl (Corners.apart_of_pos p)) (fun p => Or.inr (Corners.apart_of_pos p)))

theorem pos_sq {a : Real} (h : Real.Apart a Real.zero) : Real.Pos (Real.mul a a) :=
  h.elim (fun l => Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a]) (-Ring.v 0 * -Ring.v 0) (Ring.v 0 * Ring.v 0) rfl)
      (Real.pos_mul (Corners.pos_neg_of_lt l) (Corners.pos_neg_of_lt l)))
    (fun l => Real.pos_mul ((Real.pos_iff_lt a).2 l) ((Real.pos_iff_lt a).2 l))

/-- Some coordinate of `v` and `w` is apart. -/
def Differ (v w : Vec3) : Prop := Real.Apart (Real.add v.x (Real.neg w.x)) Real.zero ∨
  Real.Apart (Real.add v.y (Real.neg w.y)) Real.zero ∨ Real.Apart (Real.add v.z (Real.neg w.z)) Real.zero

theorem differ_def (v w : Vec3) : Differ v w = (Real.Apart (Real.add v.x (Real.neg w.x)) Real.zero ∨
  Real.Apart (Real.add v.y (Real.neg w.y)) Real.zero ∨ Real.Apart (Real.add v.z (Real.neg w.z)) Real.zero) := rfl

/-- What a unit quaternion `a + w` does to `v`, less `v`: `−2|w|² v + 2 (w · v) w + 2a (w × v)`. -/
def movE : Ring.Expr × Ring.Expr × Ring.Expr :=
  let W := nn 1; let V := nn 4; let A := Ring.v 0
  (-(dE W W + dE W W) * V.1 + (dE W V + dE W V) * W.1 + (A + A) * (cE W V).1,
   -(dE W W + dE W W) * V.2.1 + (dE W V + dE W V) * W.2.1 + (A + A) * (cE W V).2.1,
   -(dE W W + dE W W) * V.2.2 + (dE W V + dE W V) * W.2.2 + (A + A) * (cE W V).2.2)
/-- The coefficients of the three coordinates of `w` in it. -/
def coE : (Ring.Expr × Ring.Expr × Ring.Expr) × (Ring.Expr × Ring.Expr × Ring.Expr) × (Ring.Expr × Ring.Expr × Ring.Expr) :=
  let W := nn 1; let V := nn 4; let A := Ring.v 0; let D := dE W V + dE W V
  ((D + -(W.1 * V.1 + W.1 * V.1), (A + A) * V.2.2 + -(W.2.1 * V.1 + W.2.1 * V.1), -((A + A) * V.2.1) + -(W.2.2 * V.1 + W.2.2 * V.1)),
   (-((A + A) * V.2.2) + -(W.1 * V.2.1 + W.1 * V.2.1), D + -(W.2.1 * V.2.1 + W.2.1 * V.2.1), (A + A) * V.1 + -(W.2.2 * V.2.1 + W.2.2 * V.2.1)),
   ((A + A) * V.2.1 + -(W.1 * V.2.2 + W.1 * V.2.2), -((A + A) * V.1) + -(W.2.1 * V.2.2 + W.2.1 * V.2.2), D + -(W.2.2 * V.2.2 + W.2.2 * V.2.2)))
def spE (k : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.Expr := Ring.v 1 * k.1 + Ring.v 2 * k.2.1 + Ring.v 3 * k.2.2
theorem mov_x : Ring.check movE.1 (spE coE.1) = true := rfl
theorem mov_y : Ring.check movE.2.1 (spE coE.2.1) = true := rfl
theorem mov_z : Ring.check movE.2.2 (spE coE.2.2) = true := rfl

theorem apart_three {b c d e1 e2 e3 : Real} (h : Real.Apart (Real.add (Real.add (Real.mul b e1) (Real.mul c e2)) (Real.mul d e3)) Real.zero) :
    Real.Apart b Real.zero ∨ Real.Apart c Real.zero ∨ Real.Apart d Real.zero :=
  (apart_add h).elim (fun h => (apart_add h).elim (fun h => Or.inl (apart_mul h)) (fun h => Or.inr (Or.inl (apart_mul h))))
    (fun h => Or.inr (Or.inr (apart_mul h)))

/-- `(a² − s) x + D + W − x` when `a² + s = 1`. -/
theorem less_self {a s x D W : Real} (h : Real.Eqv (Real.add (Real.mul a a) s) Real.one) :
    Real.Eqv (Real.add (Real.add (Real.add (Real.mul (Real.add (Real.mul a a) (Real.neg s)) x) D) W) (Real.neg x))
      (Real.add (Real.add (Real.mul (Real.neg (Real.add s s)) x) D) W) :=
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, s, x, D, W])
      ((Ring.v 0 * Ring.v 0 + -Ring.v 1) * Ring.v 2 + Ring.v 3 + Ring.v 4 + -Ring.v 2)
      ((Ring.v 0 * Ring.v 0 + Ring.v 1) * Ring.v 2 + (-(Ring.v 1 + Ring.v 1) * Ring.v 2 + Ring.v 3 + Ring.v 4 + -Ring.v 2)) rfl)
    (Real.eqv_trans (Real.add_congr (Real.mul_congr h (Real.eqv_refl x)) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.neg (Real.add s s), x, D, W])
        (1 * Ring.v 1 + (Ring.v 0 * Ring.v 1 + Ring.v 2 + Ring.v 3 + -Ring.v 1)) (Ring.v 0 * Ring.v 1 + Ring.v 2 + Ring.v 3) rfl))

theorem pos_sum {s t r : Real} (hr : Real.NonNeg r) (e : Real.Eqv (Real.add (Real.mul t t) r) s) (ht : Real.Apart t Real.zero) : Real.Pos s :=
  Real.pos_congr e (Real.pos_of_pos_of_le (pos_sq ht) (Corners.le_of_sub hr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.mul t t, r])
    (Ring.v 1) (Ring.v 0 + Ring.v 1 + -Ring.v 0) rfl)))

theorem pos_imSq {b c d : Real} (a : Real) (h : Real.Apart b Real.zero ∨ Real.Apart c Real.zero ∨ Real.Apart d Real.zero) :
    Real.Pos (Quat.imSq ⟨a, b, c, d⟩) := by
  have nn := fun t : Real => Real.nonNeg_mul_self t
  rcases h with h | h | h
  · exact pos_sum (Real.nonNeg_add (nn c) (nn d)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b, c, d])
      (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) h
  · exact pos_sum (Real.nonNeg_add (nn b) (nn d)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b, c, d])
      (Ring.v 1 * Ring.v 1 + (Ring.v 0 * Ring.v 0 + Ring.v 2 * Ring.v 2)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) h
  · exact pos_sum (Real.nonNeg_add (nn b) (nn c)) (Ring.eqv_of_check Real.cring (Ring.env Real.cring [b, c, d])
      (Ring.v 2 * Ring.v 2 + (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2) rfl) h

/-- A unit quaternion that moves some vector has an imaginary part apart from zero. -/
theorem imSq_pos {a : Real} {w : Vec3} (hq : Quat.NormOne ⟨a, w.x, w.y, w.z⟩) {v : Vec3}
    (h : Differ (Vec3.rot ⟨a, w.x, w.y, w.z⟩ v) v) : Real.Pos (Quat.imSq ⟨a, w.x, w.y, w.z⟩) := by
  have F := Axis.rot_formula a w v
  have N : Real.Eqv (Real.add (Real.mul a a) (Vec3.dot w w)) Real.one :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, w.x, w.y, w.z])
      (Ring.v 0 * Ring.v 0 + (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3))
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3) rfl) hq
  have r := Real.eqv_refl Real.zero
  have s : ∀ {X Y t : Real}, Real.Eqv X Y → Real.Eqv (Real.add X (Real.neg t)) (Real.add Y (Real.neg t)) := fun h =>
    Real.add_congr h (Real.eqv_refl _)
  have hx := Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, w.x, w.y, w.z, v.x, v.y, v.z]) movE.1 (spE coE.1) mov_x
  have hy := Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, w.x, w.y, w.z, v.x, v.y, v.z]) movE.2.1 (spE coE.2.1) mov_y
  have hz := Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, w.x, w.y, w.z, v.x, v.y, v.z]) movE.2.2 (spE coE.2.2) mov_z
  refine pos_imSq a ?_
  rcases h with h | h | h
  · exact apart_three (Real.apart_congr (Real.eqv_trans (s F.1) (Real.eqv_trans (less_self N) hx)) r h)
  · exact apart_three (Real.apart_congr (Real.eqv_trans (s F.2.1) (Real.eqv_trans (less_self N) hy)) r h)
  · exact apart_three (Real.apart_congr (Real.eqv_trans (s F.2.2) (Real.eqv_trans (less_self N) hz)) r h)

/-- `f` is two reversals: of a direction `n`, then of a direction `m`. -/
def TwoReversals (f : Vec3 → Vec3) : Prop := ∃ m n : Vec3, Real.Eqv (Vec3.dot m m) Real.one ∧ Real.Eqv (Vec3.dot n n) Real.one ∧
  ∀ v, Vec3.Eqv (f v) (mirror m (mirror n v))

theorem twoReversals_def (f : Vec3 → Vec3) : TwoReversals f = ∃ m n : Vec3, Real.Eqv (Vec3.dot m m) Real.one ∧
  Real.Eqv (Vec3.dot n n) Real.one ∧ ∀ v, Vec3.Eqv (f v) (mirror m (mirror n v)) := rfl

theorem of_imSq {f : Vec3 → Vec3} {q : Quat} (hq : Quat.NormOne q) (h : ∀ v, Vec3.Eqv (f v) (Vec3.rot q v)) (hi : Real.Pos (Quat.imSq q)) :
    TwoReversals f :=
  let ⟨u, θ, hu, e⟩ := Axis.exists_axis hq hi
  let ⟨m, n, hm, hn, e'⟩ := of_axis u hu θ
  ⟨m, n, hm, hn, fun v => Vec3.eqv_trans (h v) (Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_trans e (NumberTheory.Quat.eqv_symm e'))
    (Vec3.eqv_refl v)) (Vec3.eqv_symm (two_reversals hm hn v)))⟩

/-- **Every rotation that moves something is two reversals.** -/
theorem rotation_is_two_reversals {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) {v : Vec3} (h : Differ (f v) v) : TwoReversals f := by
  obtain ⟨q, hq, e⟩ := Axis.rotation_is_spin hf
  have s : ∀ {a b c : Real}, Real.Eqv a b → Real.Eqv (Real.add a (Real.neg c)) (Real.add b (Real.neg c)) := fun h => Real.add_congr h (Real.eqv_refl _)
  have r := Real.eqv_refl Real.zero
  exact of_imSq hq e (imSq_pos (w := ⟨q.b, q.c, q.d⟩) hq (h.elim (fun h => Or.inl (Real.apart_congr (s (e v).1) r h)) fun h => Or.inr
    (h.elim (fun h => Or.inl (Real.apart_congr (s (e v).2.1) r h)) fun h => Or.inr (Real.apart_congr (s (e v).2.2) r h))))

theorem mirror_mirror {n : Vec3} (hn : Real.Eqv (Vec3.dot n n) Real.one) (v : Vec3) : Vec3.Eqv (mirror n (mirror n v)) v := by
  have e : Real.Eqv (Vec3.dot n (mirror n v)) (Real.neg (Vec3.dot n v)) :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [n.x, n.y, n.z, v.x, v.y, v.z, Vec3.dot n v])
      (Ring.v 0 * (Ring.v 3 + -(Ring.v 6 + Ring.v 6) * Ring.v 0) + Ring.v 1 * (Ring.v 4 + -(Ring.v 6 + Ring.v 6) * Ring.v 1)
        + Ring.v 2 * (Ring.v 5 + -(Ring.v 6 + Ring.v 6) * Ring.v 2))
      (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 4 + Ring.v 2 * Ring.v 5 + -(Ring.v 6 + Ring.v 6) * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2)) rfl)
      (Real.eqv_trans (Real.add_congr (Real.eqv_refl (Vec3.dot n v)) (Real.mul_congr (Real.eqv_refl _) hn))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Vec3.dot n v]) (Ring.v 0 + -(Ring.v 0 + Ring.v 0) * 1) (-Ring.v 0) rfl))
  have g : ∀ x y : Real, Real.Eqv (Real.add (Real.add x (Real.mul (Real.neg (Real.add (Vec3.dot n v) (Vec3.dot n v))) y))
      (Real.mul (Real.neg (Real.add (Vec3.dot n (mirror n v)) (Vec3.dot n (mirror n v)))) y)) x := fun x y =>
    Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.neg_congr (Real.add_congr e e)) (Real.eqv_refl y)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y, Vec3.dot n v]) (Ring.v 0 + -(Ring.v 2 + Ring.v 2) * Ring.v 1 + -(-Ring.v 2 + -Ring.v 2) * Ring.v 1) (Ring.v 0) rfl)
  exact ⟨g _ _, g _ _, g _ _⟩

/-- **Every rotation is two reversals, doubly refuted**: either it moves something, or it moves nothing and is one reversal done twice. -/
theorem rotation_two_reversals {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) : ¬¬ TwoReversals f := fun no => by
  obtain ⟨q, hq, e⟩ := Axis.rotation_is_spin hf
  have still : ∀ v, Vec3.Eqv (f v) v := fun v =>
    have z : ∀ {a b : Real}, ¬ Real.Apart (Real.add a (Real.neg b)) Real.zero → Real.Eqv a b := fun {a b} h =>
      Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) (Ring.v 0) (Ring.v 0 + -Ring.v 1 + Ring.v 1) rfl)
        (Real.eqv_trans (Real.add_congr (Real.eqv_of_not_apart h) (Real.eqv_refl b)) (Ring.CRing.zero_add Real.cring b))
    ⟨z fun h => no (rotation_is_two_reversals hf (v := v) (Or.inl h)), z fun h => no (rotation_is_two_reversals hf (v := v) (Or.inr (Or.inl h))),
      z fun h => no (rotation_is_two_reversals hf (v := v) (Or.inr (Or.inr h)))⟩
  exact no ⟨Vec3.e1, Vec3.e1, Vec3.dot_axes.1, Vec3.dot_axes.1, fun v =>
    Vec3.eqv_trans (still v) (Vec3.eqv_symm (mirror_mirror Vec3.dot_axes.1 v))⟩

/-- `mirror` as expressions. -/
def miE (n v : Ring.Expr × Ring.Expr × Ring.Expr) : Ring.Expr × Ring.Expr × Ring.Expr :=
  (v.1 + -(dE n v + dE n v) * n.1, v.2.1 + -(dE n v + dE n v) * n.2.1, v.2.2 + -(dE n v + dE n v) * n.2.2)
def thE : Ring.Expr × Ring.Expr × Ring.Expr := miE (1, 0, 0) (miE (0, 1, 0) (miE (0, 0, 1) (nn 0)))
theorem th_x : Ring.check thE.1 (-Ring.v 0) = true := rfl
theorem th_y : Ring.check thE.2.1 (-Ring.v 1) = true := rfl
theorem th_z : Ring.check thE.2.2 (-Ring.v 2) = true := rfl

theorem ev_mi (ρ : Nat → Real) (n v : Ring.Expr × Ring.Expr × Ring.Expr) : evV ρ (miE n v) = mirror (evV ρ n) (evV ρ v) := rfl
theorem ev_e1 (ρ : Nat → Real) : evV ρ (1, 0, 0) = Vec3.e1 := rfl
theorem ev_e2 (ρ : Nat → Real) : evV ρ (0, 1, 0) = Vec3.e2 := rfl
theorem ev_e3 (ρ : Nat → Real) : evV ρ (0, 0, 1) = Vec3.e3 := rfl
theorem ev_v (v : Vec3) : evV (Ring.env Real.cring [v.x, v.y, v.z]) (nn 0) = v := rfl

/-- **Reversing the three axes one after another reverses all of space.** -/
theorem three_reversals (v : Vec3) : Vec3.Eqv (mirror Vec3.e1 (mirror Vec3.e2 (mirror Vec3.e3 v))) (Vec3.neg v) := by
  have k := ev_check (E := miE (1, 0, 0) (miE (0, 1, 0) (miE (0, 0, 1) (nn 0)))) (F := (-Ring.v 0, -Ring.v 1, -Ring.v 2))
    (Ring.env Real.cring [v.x, v.y, v.z]) th_x th_y th_z
  rw [ev_mi, ev_mi, ev_mi, ev_e1, ev_e2, ev_e3, ev_v] at k
  exact k

/-! ## What a reversal keeps, the angle, and why the double refutation stays -/

open Ring (v)
/-- An identity of real polynomials, checked by the normalizer. -/
abbrev ck (l : List Real) (e f : Ring.Expr) (h : Ring.check e f = true) := Ring.eqv_of_check Real.cring (Ring.env Real.cring l) e f h

theorem cancel {a b : Real} (ha : Real.Pos (Real.mul a a)) (h : Real.Eqv (Real.mul b a) Real.zero) : Real.Eqv b Real.zero := by
  obtain ⟨y, _, hy⟩ := Corners.inv_pos ha
  exact Real.eqv_trans (Real.eqv_symm (Ring.CRing.mul_one Real.cring b)) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl b) (Real.eqv_symm hy))
    (Real.eqv_trans (ck [b, a, y] (v 0 * (v 1 * v 1 * v 2)) (v 0 * v 1 * (v 1 * v 2)) rfl)
      (Real.eqv_trans (Real.mul_congr h (Real.eqv_refl _)) (ck [Real.mul a y] (0 * v 0) 0 rfl))))

/-- A positive real `N` has a positive `k` with `k² N = 1`. -/
theorem scale {N : Real} (hN : Real.Pos N) : ∃ k, Real.Pos k ∧ Real.Eqv (Real.mul (Real.mul k k) N) Real.one := by
  obtain ⟨t, tp, ht⟩ := Corners.inv_pos hN
  have hs : Real.Eqv (Real.mul (Real.sqrt t) (Real.sqrt t)) t := Real.sqrt_mul_self (Real.nonNeg_of_pos tp)
  have e := Real.eqv_trans (Real.mul_congr hs (Real.eqv_refl N)) (Real.eqv_trans (Real.mul_comm t N) ht)
  generalize Real.sqrt t = s at e
  have ap : Real.Apart s Real.zero := Real.apart_zero_of_mul_eqv_one (y := Real.mul s N) (Real.eqv_trans (ck [s, N] (v 0 * (v 0 * v 1)) (v 0 * v 0 * v 1) rfl) e)
  exact ap.elim (fun l => ⟨Real.neg s, Corners.pos_neg_of_lt l, Real.eqv_trans (ck [s, N] (-v 0 * -v 0 * v 1) (v 0 * v 0 * v 1) rfl) e⟩)
    (fun l => ⟨s, (Real.pos_iff_lt s).2 l, e⟩)

theorem npos (x y z : Real) : Real.Pos (Real.add Real.one (Vec3.dot ⟨x, y, z⟩ ⟨x, y, z⟩)) :=
  have hNN : Real.NonNeg (Vec3.dot ⟨x, y, z⟩ ⟨x, y, z⟩) := Real.nonNeg_add (Real.nonNeg_add (Real.nonNeg_mul_self x) (Real.nonNeg_mul_self y)) (Real.nonNeg_mul_self z)
  Real.pos_add_nonneg Real.pos_one hNN
/-- A quaternion of length one along `1 + x i + y j + z k`. -/
theorem mkq (x y z : Real) : ∃ k N, Real.Eqv (Real.mul (Real.mul k k) N) Real.one ∧ Quat.NormOne ⟨k, Real.mul k x, Real.mul k y, Real.mul k z⟩ :=
  let ⟨k, _, kN⟩ := scale (npos x y z)
  have e : Real.Eqv (Quat.nsq ⟨k, Real.mul k x, Real.mul k y, Real.mul k z⟩) (Real.mul (Real.mul k k) (Real.add Real.one (Vec3.dot ⟨x, y, z⟩ ⟨x, y, z⟩))) := ck [k, x, y, z]
    (v 0 * v 0 + v 0 * v 1 * (v 0 * v 1) + v 0 * v 2 * (v 0 * v 2) + v 0 * v 3 * (v 0 * v 3))
    (v 0 * v 0 * (1 + (v 1 * v 1 + v 2 * v 2 + v 3 * v 3))) rfl
  ⟨k, _, kN, Real.eqv_trans e kN⟩

theorem z1 (n m : Vec3) : Real.Eqv (Vec3.dot n (Vec3.cross n m)) Real.zero := ck [n.x, n.y, n.z, m.x, m.y, m.z]
    (v 0 * (v 1 * v 5 + -(v 2 * v 4)) + v 1 * (v 2 * v 3 + -(v 0 * v 5)) + v 2 * (v 0 * v 4 + -(v 1 * v 3))) 0 rfl
theorem z2 (n m : Vec3) : Real.Eqv (Vec3.dot n (Vec3.neg (Vec3.cross n m))) Real.zero := ck [n.x, n.y, n.z, m.x, m.y, m.z]
    (v 0 * -(v 1 * v 5 + -(v 2 * v 4)) + v 1 * -(v 2 * v 3 + -(v 0 * v 5)) + v 2 * -(v 0 * v 4 + -(v 1 * v 3))) 0 rfl
theorem unk {k N x y z : Real} {n : Vec3} (kN : Real.Eqv (Real.mul (Real.mul k k) N) Real.one)
    (d : Real.Eqv (Vec3.dot n ⟨Real.mul k x, Real.mul k y, Real.mul k z⟩) Real.zero) : Real.Eqv (Vec3.dot n ⟨x, y, z⟩) Real.zero :=
  have e : Real.Eqv (Real.mul (Vec3.dot n ⟨x, y, z⟩) (Real.mul (Real.mul k k) N)) (Real.mul (Vec3.dot n ⟨Real.mul k x, Real.mul k y, Real.mul k z⟩) (Real.mul k N)) :=
    ck [n.x, n.y, n.z, x, y, z, k, N] ((v 0 * v 3 + v 1 * v 4 + v 2 * v 5) * (v 6 * v 6 * v 7)) ((v 0 * (v 6 * v 3) + v 1 * (v 6 * v 4) + v 2 * (v 6 * v 5)) * (v 6 * v 7)) rfl
  have e2 := Real.eqv_trans (Real.mul_congr d (Real.eqv_refl (Real.mul k N))) (Ring.CRing.zero_mul Real.cring _)
  Real.eqv_trans (Real.eqv_symm (Ring.CRing.mul_one Real.cring _)) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm kN)) (Real.eqv_trans e e2))
theorem fin {a b c α β γ : Real} (hab : Real.Eqv (Real.mul a b) Real.zero) (hac : Real.Eqv (Real.mul a c) Real.zero)
      (h : Real.Eqv (Real.add (Real.add (Real.mul α a) (Real.mul β b)) (Real.mul γ c)) Real.zero) (p : Real.Pos (Real.mul α α)) : Real.Eqv a Real.zero :=
  have e1 : Real.Eqv (Real.mul (Real.mul a a) α) (Real.add (Real.add (Real.mul a (Real.add (Real.add (Real.mul α a) (Real.mul β b)) (Real.mul γ c))) (Real.neg (Real.mul β (Real.mul a b)))) (Real.neg (Real.mul γ (Real.mul a c)))) := ck [a, b, c, α, β, γ] (v 0 * v 0 * v 3) (v 0 * (v 3 * v 0 + v 4 * v 1 + v 5 * v 2) + -(v 4 * (v 0 * v 1)) + -(v 5 * (v 0 * v 2))) rfl
  have e2 := Real.add_congr (Real.add_congr (Real.mul_congr (Real.eqv_refl a) h) (Real.neg_congr (Real.mul_congr (Real.eqv_refl β) hab))) (Real.neg_congr (Real.mul_congr (Real.eqv_refl γ) hac))
  have e3 : Real.Eqv (Real.add (Real.add (Real.mul a Real.zero) (Real.neg (Real.mul β Real.zero))) (Real.neg (Real.mul γ Real.zero))) Real.zero := ck [a, β, γ] (v 0 * 0 + -(v 1 * 0) + -(v 2 * 0)) 0 rfl
  Quat.eqv_zero_of_mul_self (cancel p (Real.eqv_trans e1 (Real.eqv_trans e2 e3)))
theorem cm {a b : Real} (h : Real.Eqv (Real.mul a b) Real.zero) : Real.Eqv (Real.mul b a) Real.zero := Real.eqv_trans (Real.mul_comm b a) h
theorem last {x y z : Real} {n : Vec3} (hn : Real.Eqv (Vec3.dot n n) Real.one) (d : Real.Eqv (Vec3.dot n ⟨x, y, z⟩) Real.zero) (hxy : Real.Eqv (Real.mul x y) Real.zero)
    (hxz : Real.Eqv (Real.mul x z) Real.zero) (hyz : Real.Eqv (Real.mul y z) Real.zero) :
    Real.Eqv x Real.zero ∨ Real.Eqv y Real.zero ∨ Real.Eqv z Real.zero :=
  have dy : Real.Eqv (Real.add (Real.add (Real.mul n.y y) (Real.mul n.x x)) (Real.mul n.z z)) Real.zero := Real.eqv_trans (ck [n.x, n.y, n.z, x, y, z] (v 1 * v 4 + v 0 * v 3 + v 2 * v 5) (v 0 * v 3 + v 1 * v 4 + v 2 * v 5) rfl) d
  have dz : Real.Eqv (Real.add (Real.add (Real.mul n.z z) (Real.mul n.x x)) (Real.mul n.y y)) Real.zero := Real.eqv_trans (ck [n.x, n.y, n.z, x, y, z] (v 2 * v 5 + v 0 * v 3 + v 1 * v 4) (v 0 * v 3 + v 1 * v 4 + v 2 * v 5) rfl) d
  (Corners.pos_split (Real.pos_congr (Real.eqv_symm hn) Real.pos_one)).elim
    (fun p => (Corners.pos_split p).elim (fun p => Or.inl (fin hxy hxz d p)) (fun p => Or.inr (Or.inl (fin (cm hxy) hyz dy p))))
    (fun p => Or.inr (Or.inr (fin (cm hxz) (cm hyz) dz p)))

theorem ex {k a b c : Real} {m n : Vec3} (e : NumberTheory.Quat.Eqv ⟨k, a, b, c⟩ (pairQ m n) ∨ NumberTheory.Quat.Eqv ⟨k, a, b, c⟩ (NumberTheory.Quat.neg (pairQ m n))) :
    Real.Eqv (Vec3.dot n ⟨a, b, c⟩) Real.zero := by
  rcases e with e | e
  · have h : Vec3.Eqv ⟨a, b, c⟩ (Vec3.cross n m) := ⟨e.2.1, e.2.2.1, e.2.2.2⟩
    exact Real.eqv_trans (Vec3.dot_congr (Vec3.eqv_refl n) h) (z1 n m)
  · have h : Vec3.Eqv ⟨a, b, c⟩ (Vec3.neg (Vec3.cross n m)) := ⟨e.2.1, e.2.2.1, e.2.2.2⟩
    exact Real.eqv_trans (Vec3.dot_congr (Vec3.eqv_refl n) h) (z2 n m)
/-- When the rotation by a unit quaternion is two reversals, there is a unit vector across its imaginary part. -/
theorem two_ex {q : Quat} (hq : Quat.NormOne q) (h : TwoReversals (Vec3.rot q)) :
    ∃ n, Real.Eqv (Vec3.dot n n) Real.one ∧ Real.Eqv (Vec3.dot n ⟨q.b, q.c, q.d⟩) Real.zero :=
  let ⟨m, n, hm, hn, h⟩ := h
  have r : ∀ u, Vec3.Eqv (Vec3.rot q u) (Vec3.rot (pairQ m n) u) := fun u => Vec3.eqv_trans (h u) (two_reversals hm hn u)
  ⟨n, hn, ex (k := q.a) ((Vec3.rot_eq_iff hq (pairQ_normOne hm hn)).1 r)⟩
/-- **Why the double refutation stays**: if every rotation were outright two reversals, then of any three reals whose products in pairs are `0`, one could be named that is `0`. -/
theorem llpo3 (H : ∀ f, Vec3.IsRotation f → TwoReversals f) (x y z : Real) (hxy : Real.Eqv (Real.mul x y) Real.zero)
    (hxz : Real.Eqv (Real.mul x z) Real.zero) (hyz : Real.Eqv (Real.mul y z) Real.zero) :
    Real.Eqv x Real.zero ∨ Real.Eqv y Real.zero ∨ Real.Eqv z Real.zero := by
  obtain ⟨k, N, kN, hq⟩ := mkq x y z
  obtain ⟨n, hn, d⟩ := two_ex hq (H _ (Vec3.rot_isRotation hq))
  exact last hn (unk kN d) hxy hxz hyz

/-- **Reversing a direction keeps scalar products** … -/
theorem mirror_dot {n : Vec3} (hn : Real.Eqv (Vec3.dot n n) Real.one) (a b : Vec3) :
    Real.Eqv (Vec3.dot (mirror n a) (mirror n b)) (Vec3.dot a b) := by
  let A := Vec3.dot n a; let B := Vec3.dot n b
  refine Real.eqv_trans (ck [n.x,n.y,n.z,a.x,a.y,a.z,b.x,b.y,b.z,A,B]
    ((v 3 + -(v 9 + v 9) * v 0) * (v 6 + -(v 10 + v 10) * v 0) + (v 4 + -(v 9 + v 9) * v 1) * (v 7 + -(v 10 + v 10) * v 1) + (v 5 + -(v 9 + v 9) * v 2) * (v 8 + -(v 10 + v 10) * v 2))
    ((v 3 * v 6 + v 4 * v 7 + v 5 * v 8) + -((v 9+v 9) * (v 0 * v 6 + v 1 * v 7 + v 2 * v 8)) + -((v 10+v 10) * (v 0 * v 3 + v 1 * v 4 + v 2 * v 5)) + (v 9 + v 9) * (v 10 + v 10) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) rfl) ?_
  exact Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.mul_congr (Real.eqv_refl _) hn))
    (ck [Vec3.dot a b, A, B] (v 0 + -((v 1 + v 1) * v 2) + -((v 2 + v 2) * v 1) + (v 1+v 1)*(v 2+v 2)*1) (v 0) rfl)

/-- **Conjugation, the reversal of the quaternions, reverses space.** -/
theorem conj_space (a : Vec3) : NumberTheory.Quat.Eqv (Quat.conj (Vec3.toQuat a)) (Vec3.toQuat (Vec3.neg a)) :=
  ⟨Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _, Real.eqv_refl _⟩

/-- **The turn is by twice the angle between the two directions**: when `n × m` is apart from `0` there are an axis `u` and an angle `θ`, whose cosine is `m · n`, such that reversing `n` and then `m` is
turning about `u` by the quaternion of `θ`, that is, by `2θ` (`Axis.rot_axis`, 72). -/
theorem angle {m n : Vec3} (hm : Real.Eqv (Vec3.dot m m) Real.one) (hn : Real.Eqv (Vec3.dot n n) Real.one)
    (h : Real.Pos (Vec3.dot (Vec3.cross n m) (Vec3.cross n m))) : ∃ (u : Vec3) (θ : Real), Real.Eqv (Vec3.dot u u) Real.one ∧
    Real.Eqv (Vec3.dot m n) (Circle.cexpR θ).re ∧ ∀ x, Vec3.Eqv (mirror m (mirror n x)) (Vec3.rot (Axis.axisQ u θ) x) :=
  let ⟨u, θ, hu, e⟩ := Axis.exists_axis (pairQ_normOne hm hn) h
  ⟨u, θ, hu, e.1, fun x => Vec3.eqv_trans (two_reversals hm hn x) (Vec3.rot_congr e (Vec3.eqv_refl x))⟩
def CE := cE (r2E (nn 0) (nn 3)) (r2E (nn 0) (nn 6))
def DE := r2E (nn 0) (cE (nn 3) (nn 6))
def DD : Ring.Expr × Ring.Expr × Ring.Expr := (-(dE (nn 0) (nn 0) * DE.1), -(dE (nn 0) (nn 0) * DE.2.1), -(dE (nn 0) (nn 0) * DE.2.2))
set_option maxRecDepth 100000 in
theorem c1 : Ring.check CE.1 DD.1 = true := rfl
set_option maxRecDepth 100000 in
theorem c2 : Ring.check CE.2.1 DD.2.1 = true := rfl
set_option maxRecDepth 100000 in
theorem c3 : Ring.check CE.2.2 DD.2.2 = true := rfl
/-- … **and reverses orientation**: for a unit `n` the product of the images is the negative of the image of the product (`mirror_cross_unit`). For any `n`, with lengths: -/
theorem mirror_cross (n a b : Vec3) :
    Vec3.Eqv (Vec3.cross (refl2 n a) (refl2 n b)) (Vec3.neg (Vec3.smul (Vec3.dot n n) (refl2 n (Vec3.cross a b)))) := by
  have k := ev_check (E := CE) (F := DD) (Ring.env Real.cring [n.x,n.y,n.z,a.x,a.y,a.z,b.x,b.y,b.z]) c1 c2 c3
  have l : evV (Ring.env Real.cring [n.x,n.y,n.z,a.x,a.y,a.z,b.x,b.y,b.z]) DD = Vec3.neg (Vec3.smul (Ring.eval Real.cring (Ring.env Real.cring [n.x,n.y,n.z,a.x,a.y,a.z,b.x,b.y,b.z]) (dE (nn 0) (nn 0))) (evV (Ring.env Real.cring [n.x,n.y,n.z,a.x,a.y,a.z,b.x,b.y,b.z]) DE)) := rfl
  rw [l, show CE = cE (r2E (nn 0) (nn 3)) (r2E (nn 0) (nn 6)) from rfl, show DE = r2E (nn 0) (cE (nn 3) (nn 6)) from rfl, ev_c, ev_r2, ev_r2, ev_r2, ev_c, ev_d, ev_0, ev_3, ev_6] at k
  exact k

theorem mirror_cross_unit {n : Vec3} (hn : Real.Eqv (Vec3.dot n n) Real.one) (a b : Vec3) :
    Vec3.Eqv (Vec3.cross (mirror n a) (mirror n b)) (Vec3.neg (mirror n (Vec3.cross a b))) := by
  have e := Vec3.cross_congr (refl2_eqv hn a) (refl2_eqv hn b)
  have o : Vec3.Eqv (Vec3.smul (Vec3.dot n n) (refl2 n (Vec3.cross a b))) (mirror n (Vec3.cross a b)) :=
    have k : ∀ {x y : Real}, Real.Eqv x y → Real.Eqv (Real.mul (Vec3.dot n n) x) y := fun h =>
      Real.eqv_trans (Real.mul_congr hn h) (Ring.CRing.one_mul Real.cring _)
    have r := refl2_eqv hn (Vec3.cross a b)
    ⟨k r.1, k r.2.1, k r.2.2⟩
  exact Vec3.eqv_trans (Vec3.eqv_symm e) (Vec3.eqv_trans (mirror_cross n a b) ⟨Real.neg_congr o.1, Real.neg_congr o.2.1, Real.neg_congr o.2.2⟩)

end Mirror
end Geometry
