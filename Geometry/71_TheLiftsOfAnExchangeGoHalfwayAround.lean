import Geometry.«70_ACoverLiftsAnExchangeToItsMediators»

/-!
# 71 — The lifts of an exchange go halfway around

(Title approved by the author 2026-12-23. One statement for the covers, continuing 70.) No axioms.

A cover is taken here as a map of groups `p` (module 09's `AddGrp`, not assumed commutative), from the motions
upstairs to the motions downstairs. Its **deck motions** are those over the motion that does nothing: they move each
point within its fibre.

**One statement** (`Lift.lift_mediates`). Let `b` be an exchange downstairs: done twice it does nothing, and it is
not nothing. Then every `m` over `b`, done twice, is a deck motion, and `m` itself is not. (That `m` is an act mediator, module
30, of `m` done twice holds for every motion of every group; what the cover adds is that this is a deck motion.) The
deck motion can be nothing, as in the tripling below; when no lift of `b` is an exchange, it never is
(`Lift.lift_of_not_splits`). The motions over `b` are one of them composed with the deck motions, on either
side (`Lift.fibre_iff`, `Lift.fibre_iff_left`).

**Whether the lift is itself an exchange** depends on the cover (`Lift.Splits`). It never is, for each of:

* **the line over the circle** (`Lift.line_lift`): the angles over the half turn are the `½ + K` (`Lift.line_iff`), and twice such an
  angle is the odd whole turn `2K + 1`. So `½`, the weld, is the mediator of the turn by `1`;
* **the circle over itself by doubling** (`Lift.double_lift`): over the half turn lie `±i` (`Lift.double_iff`), and twice each is
  `−1`;
* **the unit quaternions over the rotations of space** (`Lift.spin_lift`): a rotation `v ↦ q v q̄` is an exchange iff
  `q² = −1`, that is iff `q` is a unit imaginary quaternion, a mediator of module 45 (`Lift.spin_exchange_iff`).

Together: `Lift.covers_mediate`. (Something lies over every motion downstairs, so this is never empty: modules 53, 70
and, for space, 72.) The tripling of the circle is different: there the half turn lies over itself, an
exchange over an exchange (`Lift.triple_splits`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Circle

universe u v

namespace Lift

/-! ## Maps of groups, and what lies over an exchange -/

/-- A map of groups up to a relation. -/
structure GrpHom {V : Type u} {W : Type v} (E : AddGrp V) (B : AddGrp W) where
  f : V → W
  congr : ∀ {a b}, E.eqv a b → B.eqv (f a) (f b)
  add : ∀ a b, B.eqv (f (E.add a b)) (B.add (f a) (f b))

/-- An exchange: done twice it does nothing, and it is not nothing. -/
def Exchange {W : Type v} (B : AddGrp W) (b : W) : Prop := B.eqv (B.add b b) B.zero ∧ ¬ B.eqv b B.zero

theorem exchange_def {W : Type v} (B : AddGrp W) (b : W) :
    Exchange B b = (B.eqv (B.add b b) B.zero ∧ ¬ B.eqv b B.zero) := rfl

section
variable {V : Type u} {W : Type v} {E : AddGrp V} {B : AddGrp W} (p : GrpHom E B)

/-- `d` lies over the motion that does nothing. -/
def Deck (d : V) : Prop := B.eqv (p.f d) B.zero

theorem deck_def (d : V) : Deck p d = B.eqv (p.f d) B.zero := rfl

/-- Some `m` over `b` is, done twice, nothing. -/
def Splits (b : W) : Prop := ∃ m, B.eqv (p.f m) b ∧ E.eqv (E.add m m) E.zero

theorem splits_def (b : W) : Splits p b = ∃ m, B.eqv (p.f m) b ∧ E.eqv (E.add m m) E.zero := rfl

theorem add_left_cancel (B : AddGrp W) {a b c : W} (h : B.eqv (B.add a b) (B.add a c)) : B.eqv b c :=
  have t : ∀ x, B.eqv x (B.add (B.neg a) (B.add a x)) := fun x =>
    B.trans (B.symm (B.zero_add x)) (B.trans (B.add_congr (B.symm (B.neg_add a)) (B.refl x)) (B.add_assoc _ _ _))
  B.trans (t b) (B.trans (B.add_congr (B.refl _) h) (B.symm (t c)))

/-- A map of groups sends nothing to nothing. -/
theorem f_zero : B.eqv (p.f E.zero) B.zero :=
  add_left_cancel B (a := p.f E.zero) (B.trans (B.symm (p.add E.zero E.zero)) (B.trans (p.congr (E.add_zero E.zero)) (B.symm (B.add_zero _))))

/-- The motion `m` covers the motion `b` iff `m` lies over `b`. -/
theorem covers_iff (m : V) (b : W) :
    (∀ z, B.eqv (p.f (E.add m z)) (B.add b (p.f z))) ↔ B.eqv (p.f m) b :=
  ⟨fun h => B.trans (p.congr (E.symm (E.add_zero m))) (B.trans (h E.zero)
      (B.trans (B.add_congr (B.refl b) (f_zero p)) (B.add_zero b))),
   fun h z => B.trans (p.add m z) (B.add_congr h (B.refl _))⟩

/-- The motions over `b` are one of them composed with the deck motions, the deck motion acting first. -/
theorem fibre_iff {m : V} {b : W} (hm : B.eqv (p.f m) b) (m' : V) :
    B.eqv (p.f m') b ↔ ∃ d, Deck p d ∧ E.eqv m' (E.add m d) := by
  constructor
  · intro h
    have e : E.eqv m' (E.add m (E.add (E.neg m) m')) :=
      E.trans (E.symm (E.zero_add m')) (E.trans (E.add_congr (E.symm (E.add_neg m)) (E.refl m')) (E.add_assoc _ _ _))
    refine ⟨E.add (E.neg m) m', add_left_cancel B (a := p.f m) ?_, e⟩
    exact B.trans (B.symm (p.add _ _)) (B.trans (p.congr (E.symm e)) (B.trans h (B.trans (B.symm hm) (B.symm (B.add_zero _)))))
  · intro ⟨d, hd, e⟩
    exact B.trans (p.congr e) (B.trans (p.add _ _) (B.trans (B.add_congr hm hd) (B.add_zero b)))

/-- The same with the deck motion acting last. -/
theorem fibre_iff_left {m : V} {b : W} (hm : B.eqv (p.f m) b) (m' : V) :
    B.eqv (p.f m') b ↔ ∃ d, Deck p d ∧ E.eqv m' (E.add d m) := by
  constructor
  · intro h
    have e : E.eqv m' (E.add (E.add m' (E.neg m)) m) :=
      E.trans (E.symm (E.add_zero m')) (E.trans (E.add_congr (E.refl _) (E.symm (E.neg_add m))) (E.symm (E.add_assoc _ _ _)))
    refine ⟨E.add m' (E.neg m), ?_, e⟩
    exact B.trans (p.add _ _) (B.trans (B.add_congr (B.trans h (B.symm hm)) (B.refl _))
      (B.trans (B.symm (p.add _ _)) (B.trans (p.congr (E.add_neg m)) (f_zero p))))
  · intro ⟨d, hd, e⟩
    exact B.trans (p.congr e) (B.trans (p.add _ _) (B.trans (B.add_congr hd hm) (B.zero_add b)))

/-- **The lifts of an exchange are mediators of deck motions**: if `m` lies over the exchange `b`, then `m` done twice
is a deck motion, `m` is an act mediator of it, and `m` is not a deck motion. -/
theorem lift_mediates {b : W} (hb : Exchange B b) {m : V} (hm : B.eqv (p.f m) b) :
    Deck p (E.add m m) ∧ OpMediator E.eqv (E.add (E.add m m)) (E.add m) ∧ ¬ Deck p m :=
  ⟨B.trans (p.add m m) (B.trans (B.add_congr hm hm) hb.1),
   ⟨fun h => E.add_congr (E.refl m) h, fun z => E.symm (E.add_assoc m m z)⟩,
   fun h => hb.2 (B.trans (B.symm hm) h)⟩

/-- **When no lift of an exchange is an exchange, each goes halfway around a deck motion that is not nothing.** -/
theorem lift_of_not_splits {b : W} (hb : Exchange B b) (hs : ¬ Splits p b) {m : V} (hm : B.eqv (p.f m) b) :
    Deck p (E.add m m) ∧ ¬ E.eqv (E.add m m) E.zero :=
  ⟨(lift_mediates p hb hm).1, fun h => hs ⟨m, hm, h⟩⟩

end

/-! ## The groups -/

/-- The real line under addition (module 51). -/
abbrev lineGrp : AddGrp Real := Geometry.Real.addGrp

/-- The phase circle under multiplication. -/
def circleGrp : AddGrp {z : Cpx // Quat.OnCircle z} where
  eqv z w := Cpx.Eqv z.1 w.1
  zero := ⟨Cpx.one, onCircle_one⟩
  add z w := ⟨Cpx.mul z.1 w.1, onCircle_mul z.2 w.2⟩
  neg z := ⟨conj z.1, conj_onCircle z.2⟩
  refl z := Cpx.eqv_refl z.1
  symm := Cpx.eqv_symm
  trans := Cpx.eqv_trans
  add_congr := Cpx.mul_congr
  neg_congr := conj_congr
  add_assoc _ _ _ := Cpx.mul_assoc _ _ _
  zero_add z := Ring.CRing.one_mul Cpx.cring z.1
  add_zero z := Cpx.mul_one z.1
  neg_add z := conj_mul_self_eqv_one z.2
  add_neg z := Cover.mul_conj_one z.2

/-- The unit quaternions under multiplication. -/
def unitGrp : AddGrp {q : Quat // Quat.NormOne q} where
  eqv p q := NumberTheory.Quat.Eqv p.1 q.1
  zero := ⟨NumberTheory.Quat.one, Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + 0 * 0 + 0 * 0 + 0 * 0) 1 rfl⟩
  add p q := ⟨NumberTheory.Quat.mul p.1 q.1, Vec3.normOne_mul p.2 q.2⟩
  neg q := ⟨Quat.conj q.1, Vec3.normOne_conj q.2⟩
  refl q := NumberTheory.Quat.eqv_refl q.1
  symm := NumberTheory.Quat.eqv_symm
  trans := NumberTheory.Quat.eqv_trans
  add_congr := NumberTheory.Quat.mul_congr
  neg_congr := Quat.conj_congr
  add_assoc _ _ _ := NumberTheory.Quat.mul_assoc _ _ _
  zero_add q := NumberTheory.Quat.one_mul q.1
  add_zero q := NumberTheory.Quat.mul_one q.1
  neg_add q := Vec3.conj_mul_self q.2
  add_neg q := Vec3.mul_conj_self q.2

/-- A rotation of space with its inverse. -/
structure Rot where
  f : Vec3 → Vec3
  g : Vec3 → Vec3
  hf : Vec3.IsRotation f
  hg : Vec3.IsRotation g
  gf : ∀ v, Vec3.Eqv (g (f v)) v
  fg : ∀ v, Vec3.Eqv (f (g v)) v

/-- The rotations of space under composition, compared at every vector. -/
def rotGrp : AddGrp Rot where
  eqv r s := ∀ v, Vec3.Eqv (r.f v) (s.f v)
  zero := ⟨fun v => v, fun v => v, Vec3.id_isRotation, Vec3.id_isRotation, Vec3.eqv_refl, Vec3.eqv_refl⟩
  add r s := ⟨fun v => r.f (s.f v), fun v => s.g (r.g v), Vec3.comp_isRotation r.hf s.hf, Vec3.comp_isRotation s.hg r.hg,
    fun v => Vec3.eqv_trans (s.hg.congr (r.gf (s.f v))) (s.gf v),
    fun v => Vec3.eqv_trans (r.hf.congr (s.fg (r.g v))) (r.fg v)⟩
  neg r := ⟨r.g, r.f, r.hg, r.hf, r.fg, r.gf⟩
  refl _ v := Vec3.eqv_refl _
  symm h v := Vec3.eqv_symm (h v)
  trans h h' v := Vec3.eqv_trans (h v) (h' v)
  add_congr {a a' b b'} h h' v := Vec3.eqv_trans (a.hf.congr (h' v)) (h (b'.f v))
  neg_congr {a a'} h v :=
    -- `a⁻¹ v = a⁻¹ (a' (a'⁻¹ v)) = a⁻¹ (a (a'⁻¹ v)) = a'⁻¹ v`
    Vec3.eqv_trans (a.hg.congr (Vec3.eqv_symm (Vec3.eqv_trans (h (a'.g v)) (a'.fg v)))) (a.gf (a'.g v))
  add_assoc _ _ _ _ := Vec3.eqv_refl _
  zero_add _ _ := Vec3.eqv_refl _
  add_zero _ _ := Vec3.eqv_refl _
  neg_add r v := r.gf v
  add_neg r v := r.fg v

/-! ## The covers

Only the maps of groups are stated here; that they are continuous and locally trivial is module 54's, for the line. -/

/-- The line over the circle: `θ ↦ e(θ)`. -/
def lineCover : GrpHom lineGrp circleGrp where
  f θ := ⟨cexpR θ, cexpR_onCircle θ⟩
  congr := cexpR_congr
  add := cexpR_add

/-- The circle over itself by the `n`-th power. -/
def powCover (n : Nat) : GrpHom circleGrp circleGrp where
  f z := ⟨pow z.1 n, onCircle_pow z.2 n⟩
  congr h := pow_congr h n
  add z w := mul_pow z.1 w.1 n

/-- The circle over itself by doubling. -/
def doubleCover : GrpHom circleGrp circleGrp where
  f z := ⟨Cover.sq z.1, onCircle_mul z.2 z.2⟩
  congr h := Cpx.mul_congr h h
  add z w := Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [z.1, w.1]) (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 1))
    ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1)) rfl

theorem conj_conj (q : Quat) : NumberTheory.Quat.Eqv (Quat.conj (Quat.conj q)) q :=
  ⟨Real.eqv_refl _, Ring.CRing.neg_neg Real.cring _, Ring.CRing.neg_neg Real.cring _, Ring.CRing.neg_neg Real.cring _⟩

/-- The unit quaternions over the rotations of space: `q ↦ (v ↦ q v q̄)`. -/
def spinCover : GrpHom unitGrp rotGrp where
  f q := ⟨Vec3.rot q.1, Vec3.rot (Quat.conj q.1), Vec3.rot_isRotation q.2, Vec3.rot_isRotation (Vec3.normOne_conj q.2),
    Vec3.rot_conj_rot q.2, fun v => Vec3.eqv_trans (Vec3.rot_congr (NumberTheory.Quat.eqv_symm (conj_conj q.1)) (Vec3.eqv_refl _))
      (Vec3.rot_conj_rot (Vec3.normOne_conj q.2) v)⟩
  congr h v := Vec3.rot_congr h (Vec3.eqv_refl v)
  add p q v := Vec3.rot_mul p.1 q.1 v

/-! ## The exchanges downstairs, and their lifts -/

/-- `−1` is not `1`. -/
theorem neg_one_ne_one : ¬ Real.Eqv (Real.neg Real.one) Real.one := fun h =>
  Real.zero_ne_one (Real.eqv_symm (eqv_zero_of_neg_eqv h))

/-- **The circle has one exchange, the half turn.** -/
theorem circle_exchange_iff (b : {z : Cpx // Quat.OnCircle z}) :
    Exchange circleGrp b ↔ Cpx.Eqv b.1 (cexpR halfR) := by
  have h1 : Cpx.Eqv (Cover.sq Cpx.one) Cpx.one := Cpx.mul_one _
  have hneg : Cpx.Eqv (cexpR halfR) (Cpx.neg Cpx.one) :=
    Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _)) (halfTurn_eqv_neg Cpx.one)
  constructor
  · intro ⟨h, hn⟩
    exact ((Cover.sq_eqv_iff onCircle_one).1 (Cpx.eqv_trans h (Cpx.eqv_symm h1))).elim (fun e => absurd e hn)
      (fun e => Cpx.eqv_trans e (Cpx.eqv_symm hneg))
  · intro h
    refine ⟨Cpx.eqv_trans ((Cover.sq_eqv_iff onCircle_one).2 (Or.inr (Cpx.eqv_trans h hneg))) h1, fun e => ?_⟩
    exact halfTurn_no_fixed onCircle_one (Cpx.eqv_trans (Cpx.mul_one _) (Cpx.eqv_trans (Cpx.eqv_symm h) e))

/-- **The line over the half turn**: the angles over it are the `½ + K`; twice such an angle is the whole turn
`2K + 1`, never `0`. -/
theorem line_lift {m : Real} (hm : Cpx.Eqv (cexpR m) (cexpR halfR)) :
    ∃ K : Weight, Real.Eqv m (Real.add halfR (intR K)) ∧
      Real.Eqv (Real.add m m) (intR (zadd (zadd K K) (zofNat 1))) ∧ ¬ Real.Eqv (Real.add m m) Real.zero := by
  obtain ⟨K, hK⟩ := (cexpR_eqv_iff m halfR).1 hm
  have e1 : Real.Eqv m (Real.add halfR (intR K)) :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [m, halfR]) (Ring.v 0) (Ring.v 1 + (Ring.v 0 + -Ring.v 1)) rfl)
      (Real.add_congr (Real.eqv_refl _) hK)
  have e2 : Real.Eqv (Real.add m m) (intR (zadd (zadd K K) (zofNat 1))) :=
    Real.eqv_trans (Real.add_congr e1 e1) (Real.eqv_trans
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, intR K]) ((Ring.v 0 + Ring.v 1) + (Ring.v 0 + Ring.v 1))
        ((Ring.v 1 + Ring.v 1) + (Ring.v 0 + Ring.v 0)) rfl)
      (Real.eqv_symm (Real.eqv_trans (intR_zadd _ _) (Real.add_congr (intR_zadd _ _)
        (Real.eqv_trans intR_one (Real.eqv_symm halfR_add_halfR))))))
  refine ⟨K, e1, e2, fun h => ?_⟩
  have h0 : Isometric (zadd (zadd K K) (zofNat 1)) (zofNat 0) :=
    (intR_eqv_iff _ _).1 (Real.eqv_trans (Real.eqv_symm e2) (Real.eqv_trans h (Real.eqv_symm intR_zero)))
  -- then `−K` would be the mean of `0` and `1`
  refine no_int_mid_zero_one (zneg K) ?_
  exact isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [K]) (-Ring.v 0 + -Ring.v 0) (0 + 1 + -((Ring.v 0 + Ring.v 0) + 1)) rfl)
    (isometric_trans (zadd_congr (isometric_refl _) (zneg_congr h0))
      (Ring.eqv_of_check zcring (Ring.env zcring []) (0 + 1 + -0) (0 + 1) rfl))

/-- **The angles over the half turn are exactly the `½ + K`.** -/
theorem line_iff (m : Real) : Cpx.Eqv (cexpR m) (cexpR halfR) ↔ ∃ K : Weight, Real.Eqv m (Real.add halfR (intR K)) :=
  ⟨fun h => let ⟨K, h, _⟩ := line_lift h; ⟨K, h⟩,
   fun ⟨K, h⟩ => Cpx.eqv_trans (cexpR_congr h) (Cpx.eqv_trans (cexpR_add _ _)
     (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) (cexpR_intR K)) (Cpx.mul_one _)))⟩

/-- **`½` is the mediator of the turn by `1`** among the translations of the line: it lies over the half turn, twice it is
one whole turn, a deck motion, and translating by `½` twice is translating by `1`. -/
theorem weld_lifts : Cpx.Eqv (lineCover.f halfR).1 (cexpR halfR) ∧ Real.Eqv (Real.add halfR halfR) Real.one ∧
    Deck lineCover Real.one ∧ OpMediator Real.Eqv (Real.add Real.one) (Real.add halfR) :=
  ⟨Cpx.eqv_refl _, halfR_add_halfR, Cpx.eqv_trans (cexpR_congr (Real.eqv_symm intR_one)) (cexpR_intR _),
   ⟨fun h => Real.add_congr (Real.eqv_refl _) h, fun x => Real.eqv_trans
     (Ring.eqv_of_check Real.cring (Ring.env Real.cring [halfR, x]) (Ring.v 0 + (Ring.v 0 + Ring.v 1)) ((Ring.v 0 + Ring.v 0) + Ring.v 1) rfl)
     (Real.add_congr halfR_add_halfR (Real.eqv_refl x))⟩⟩

/-- **Over the half turn, for the doubling, lie exactly `±i`.** -/
theorem double_iff (m : Cpx) : Cpx.Eqv (Cover.sq m) (cexpR halfR) ↔ Cpx.Eqv m Cpx.i ∨ Cpx.Eqv m (Cpx.neg Cpx.i) :=
  Iff.trans ⟨fun h => Cpx.eqv_trans h cexpR_halfR, fun h => Cpx.eqv_trans h (Cpx.eqv_symm cexpR_halfR)⟩
    (Cpx.mul_self_eqv_neg_one_iff m)

/-- **The doubling over the half turn**: what lies over it squares to `−1`, not `1`. -/
theorem double_lift {m : {z : Cpx // Quat.OnCircle z}} (hm : Cpx.Eqv (Cover.sq m.1) (cexpR halfR)) :
    (Cpx.Eqv m.1 Cpx.i ∨ Cpx.Eqv m.1 (Cpx.neg Cpx.i)) ∧ ¬ Cpx.Eqv (Cover.sq m.1) Cpx.one :=
  ⟨(Cpx.mul_self_eqv_neg_one_iff m.1).1 (Cpx.eqv_trans hm cexpR_halfR),
   fun h => neg_one_ne_one (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.eqv_trans hm cexpR_halfR)) h).1⟩

/-- `q² = 1` for a unit quaternion only when `q = ±1`. -/
theorem sq_one {q : Quat} (hq : Quat.NormOne q)
    (h : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q q) NumberTheory.Quat.one) :
    NumberTheory.Quat.Eqv q NumberTheory.Quat.one ∨ NumberTheory.Quat.Eqv q (NumberTheory.Quat.neg NumberTheory.Quat.one) := by
  -- `q = q̄`, so the imaginary part is `0`
  have e : NumberTheory.Quat.Eqv q (Quat.conj q) :=
    NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.one_mul q))
      (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_symm (Vec3.conj_mul_self hq)) (NumberTheory.Quat.eqv_refl q))
        (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_assoc _ _ _)
          (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl _) h) (NumberTheory.Quat.mul_one _))))
  have hb := eqv_zero_of_neg_eqv (Real.eqv_symm e.2.1)
  have hc := eqv_zero_of_neg_eqv (Real.eqv_symm e.2.2.1)
  have hd := eqv_zero_of_neg_eqv (Real.eqv_symm e.2.2.2)
  have ha : Real.Eqv (Real.mul q.a q.a) Real.one :=
    Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.add_congr (Real.add_congr (Real.eqv_refl (Real.mul q.a q.a))
        (Real.mul_congr hb hb)) (Real.mul_congr hc hc)) (Real.mul_congr hd hd))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [q.a]) (Ring.v 0 * Ring.v 0 + 0 * 0 + 0 * 0 + 0 * 0) (Ring.v 0 * Ring.v 0) rfl))) hq
  have nz : ∀ {x : Real}, Real.Eqv x Real.zero → Real.Eqv x (Real.neg Real.zero) := fun hx =>
    Real.eqv_trans hx (Real.eqv_symm (Ring.CRing.neg_zero Real.cring))
  exact (Vec3.real_sq_one ha).elim (fun h => Or.inl ⟨h, hb, hc, hd⟩) (fun h => Or.inr ⟨h, nz hb, nz hc, nz hd⟩)

/-- **The rotation by `q` is an exchange iff `q² = −1`**: iff `q` is a mediator, a unit imaginary quaternion. -/
theorem spin_exchange_iff (q : {q : Quat // Quat.NormOne q}) :
    (Exchange rotGrp (spinCover.f q) ↔
      NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q.1 q.1) (NumberTheory.Quat.neg NumberTheory.Quat.one)) ∧
    (Exchange rotGrp (spinCover.f q) ↔ Quat.UnitImag q.1) := by
  have key : Exchange rotGrp (spinCover.f q) ↔
      NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q.1 q.1) (NumberTheory.Quat.neg NumberTheory.Quat.one) := by
    constructor
    · intro ⟨h, hn⟩
      have h2 : ∀ v, Vec3.Eqv (Vec3.rot (NumberTheory.Quat.mul q.1 q.1) v) v := fun v =>
        Vec3.eqv_trans (Vec3.rot_mul q.1 q.1 v) (h v)
      refine ((Vec3.rot_trivial_iff (Vec3.normOne_mul q.2 q.2)).1 h2).elim (fun e => ?_) id
      exact absurd (fun v => (Vec3.rot_trivial_iff q.2).2 (sq_one q.2 e) v) hn
    · intro h
      refine ⟨fun v => Vec3.eqv_trans (Vec3.eqv_symm (Vec3.rot_mul q.1 q.1 v))
        ((Vec3.rot_trivial_iff (Vec3.normOne_mul q.2 q.2)).2 (Or.inr h) v), fun hn => ?_⟩
      have h1 : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul q.1 q.1) NumberTheory.Quat.one :=
        ((Vec3.rot_trivial_iff q.2).1 hn).elim
          (fun e => NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr e e) (NumberTheory.Quat.mul_one _))
          (fun e => NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr e e) (NumberTheory.Quat.eqv_trans (Vec3.mul_neg_oneQ _)
            ⟨Ring.CRing.neg_neg Real.cring _, Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-(-0)) 0 rfl,
             Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-(-0)) 0 rfl, Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-(-0)) 0 rfl⟩))
      exact neg_one_ne_one (Real.eqv_trans (Real.eqv_symm h.1) h1.1)
  exact ⟨key, key.trans (Quat.mul_self_eqv_neg_one_iff q.1)⟩

/-- **The unit quaternions over an exchange of space** square to `−1`, not `1`. -/
theorem spin_lift {b : Rot} (hb : Exchange rotGrp b) {m : {q : Quat // Quat.NormOne q}} (hm : rotGrp.eqv (spinCover.f m) b) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul m.1 m.1) (NumberTheory.Quat.neg NumberTheory.Quat.one) ∧
      ¬ NumberTheory.Quat.Eqv (NumberTheory.Quat.mul m.1 m.1) NumberTheory.Quat.one := by
  have he : Exchange rotGrp (spinCover.f m) :=
    ⟨rotGrp.trans (rotGrp.add_congr hm hm) hb.1, fun h => hb.2 (rotGrp.trans (rotGrp.symm hm) h)⟩
  have h := (spin_exchange_iff m).1.1 he
  exact ⟨h, fun h' => neg_one_ne_one (Real.eqv_trans (Real.eqv_symm h.1) h'.1)⟩

/-- **One statement for the three covers**: over the line, the doubled circle and the unit quaternions, no exchange
downstairs has a lift that is an exchange. So (`lift_of_not_splits`) each of its lifts goes halfway around a deck motion that
is not nothing. -/
theorem covers_mediate :
    (∀ b, Exchange circleGrp b → ¬ Splits lineCover b) ∧
    (∀ b, Exchange circleGrp b → ¬ Splits doubleCover b) ∧
    (∀ b, Exchange rotGrp b → ¬ Splits spinCover b) :=
  ⟨fun b hb ⟨_, hm, h⟩ =>
      let ⟨_, _, _, hn⟩ := line_lift (Cpx.eqv_trans hm ((circle_exchange_iff b).1 hb)); hn h,
   fun b hb ⟨_, hm, h⟩ => (double_lift (Cpx.eqv_trans hm ((circle_exchange_iff b).1 hb))).2 h,
   fun _ hb ⟨_, hm, h⟩ => (spin_lift hb hm).2 h⟩

/-- **The tripling is different**: the half turn lies over itself, an exchange over an exchange. -/
theorem triple_splits : Splits (powCover 3) ⟨cexpR halfR, cexpR_onCircle halfR⟩ := by
  have h2 : Cpx.Eqv (Cpx.mul (cexpR halfR) (cexpR halfR)) Cpx.one :=
    Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _)) (Cpx.eqv_trans (Cpx.mul_assoc _ _ _) (halfTurn_halfTurn Cpx.one))
  refine ⟨⟨cexpR halfR, cexpR_onCircle halfR⟩, ?_, h2⟩
  show Cpx.Eqv (Cpx.mul (Cpx.mul (Cpx.mul Cpx.one (cexpR halfR)) (cexpR halfR)) (cexpR halfR)) (cexpR halfR)
  exact Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [cexpR halfR]) (1 * Ring.v 0 * Ring.v 0 * Ring.v 0)
    ((Ring.v 0 * Ring.v 0) * Ring.v 0) rfl) (Cpx.eqv_trans (Cpx.mul_congr h2 (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _))

/-- For the tripling the half turn is the only lift of the half turn that is, done twice, nothing. -/
theorem triple_only {m : {z : Cpx // Quat.OnCircle z}} (hm : Cpx.Eqv (pow m.1 3) (cexpR halfR))
    (h : Cpx.Eqv (Cpx.mul m.1 m.1) Cpx.one) : Cpx.Eqv m.1 (cexpR halfR) :=
  (circle_exchange_iff m).1 ⟨h, (lift_mediates (powCover 3) (b := ⟨cexpR halfR, cexpR_onCircle _⟩)
    ((circle_exchange_iff _).2 (Cpx.eqv_refl _)) (m := m) hm).2.2 ∘ fun h1 =>
      Cpx.eqv_trans (pow_congr h1 3) (by
        show Cpx.Eqv (Cpx.mul (Cpx.mul (Cpx.mul Cpx.one Cpx.one) Cpx.one) Cpx.one) Cpx.one
        exact Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring []) (1*1*1*1) 1 rfl)⟩

end Lift

end Geometry
