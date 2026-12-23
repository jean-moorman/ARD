import Geometry.«72_AQuaternionRotatesSpaceByTwiceItsAngle»

/-!
# 73 — The twist mediates the two registers

(Title and the reading of section 4 approved by the author 2026-12-23: half a twist exchanges the two registers, and the
quarter twists `±i` are their mediators. The registers are the outward order and the refinement order of 04 and 07.) No axioms.

**1. The criterion** (`Lift.splits_iff`). Module 71: a lift `m` of an exchange, done twice, is a deck motion `m + m`. When the
deck motions commute with every motion upstairs, some lift is itself an exchange (`Lift.Splits`,
`Lift.splits_exchange`) iff `m + m` is
twice a deck motion. It is enough to look at one lift. The hypothesis holds for commutative covers and for the unit quaternions
over the rotations of space, whose deck motions are `±1` (`Lift.spin_deck_iff`, `Lift.spin_central`).

* **The `n`-th power of the circle** lifts the half turn to an exchange iff `n` is odd (`Lift.pow_splits_iff`; `n = 0` included,
  where nothing lies over the half turn, `Lift.pow_zero_empty`).

**2. The plane over the complex numbers apart from zero** (`Exp.E`): `(x, y) ↦ bˣ e(y)` for a base `b > 1`, from 41 and 49; onto by 42 and 53,
kernel by 50.
* It turns sums into products, never meets zero, and reaches everything apart from zero (`Exp.E_add`, `Exp.E_pos`,
  `Exp.E_onto`). Its deck motions are the whole turns `(0, K)` (`Exp.E_kernel`).
* The complex numbers have one exchange, `−1` (`Exp.exchange_iff`). Over it lie the `(0, ½ + K)`, over `i` the `(0, ¼ + K)`
  (`Exp.E_half`, `Exp.E_quarter`), and no lift of `−1` is an exchange (`Exp.not_splits`).

**3. What the two orders see of a size.** The refinement order and the outward order are those of module 04, applied to the
nonnegative rationals below a size (`Exp.Below`), as module 19 applies them to the naturals below a cover.
* **Refinement** sees exactly the first coordinate (`Exp.refines_iff`).
* **The outward order** sees only whether a point is apart from zero: any two values of the map are outward-equivalent
  (`Exp.outward_all`), and a point is a value of the map iff its size is outward-below that of `1` (`Exp.outward_iff_value`).
Here the outward order is taken on the whole potential. A size has no angle, so this section says nothing about the angle, and a
twist changes nothing in it (`Exp.twist_keeps_size`).

**4. The twist carries one order into the other.** The line is now the real axis of the complex numbers, not the first coordinate, and
the outward order is taken at each rational, not on the whole potential (where all reals are alike, `Exp.outward_cuts`). A real is given by the rationals below it (`Exp.Cut`): at each rational, one
truth value, and there the outward order is refinement reversed (04). So the line carries both orders, and a map of the line can
*keep* refinement (`Exp.Keeps`) or *carry it into the outward order* (`Exp.Crosses`, the analogue for the line of
module 07's `ReversalCrossing`; the same as reversing `≤`, `Exp.crosses_iff`).
* The half twist exchanges the two orders, each carried exactly onto the other (`Exp.half_exchanges`).
* Among the twists by an angle `θ` that turn the line into itself, those that keep refinement are the whole turns, and those that
  cross into the outward order are the half turns `½ + K` (`Exp.twist_keeps_iff`, `Exp.twist_crosses_iff`).
* No map of the line that keeps or crosses the orders is halfway to the half twist (67); the quarter twist is, and it leaves the
  line (`Exp.twist_mediates_orders`). Among twists, and among multiplications by any complex number, the maps halfway to it are
  exactly those by `±i` (`Exp.twist_mediates_iff`, `Exp.mul_mediates_iff`); among all maps of the plane there are others
  (`Exp.J_mediates`).
So the angle holds what no order-respecting map of the line can: at `0` the identity, at `½` the crossing, at `±¼` its mediators.
-/

namespace Geometry

open NumberTheory Potentiality
open Distinction (Weight Isometric)
open Circle

universe u v

namespace Lift

/-! ## 1. The criterion -/

/-- **The criterion**: when the deck motions commute with every motion, an exchange (any `b`) has a lift that done twice
is nothing iff twice one of its lifts is twice a deck motion. -/
theorem splits_iff {V : Type u} {W : Type v} {E : AddGrp V} {B : AddGrp W} (p : GrpHom E B)
    (central : ∀ d, Deck p d → ∀ a, E.eqv (E.add d a) (E.add a d)) {b : W} {m : V} (hm : B.eqv (p.f m) b) :
    Splits p b ↔ ∃ d, Deck p d ∧ E.eqv (E.add m m) (E.add d d) := by
  have dbl : ∀ a c, Deck p c → E.eqv (E.add (E.add a c) (E.add a c)) (E.add (E.add a a) (E.add c c)) := fun a c hc =>
    E.trans (E.add_assoc _ _ _) (E.trans (E.add_congr (E.refl a) (E.trans (E.symm (E.add_assoc _ _ _))
      (E.trans (E.add_congr (central c hc a) (E.refl c)) (E.add_assoc _ _ _)))) (E.symm (E.add_assoc _ _ _)))
  constructor
  · intro ⟨n, hn, h0⟩
    obtain ⟨d, hd, e⟩ := (fibre_iff p hn m).1 hm
    exact ⟨d, hd, E.trans (E.add_congr e e) (E.trans (dbl n d hd) (E.trans (E.add_congr h0 (E.refl _)) (E.zero_add _)))⟩
  · intro ⟨d, hd, e⟩
    have hk : B.eqv (p.f (E.neg d)) B.zero :=
      B.trans (B.symm (B.zero_add _)) (B.trans (B.add_congr (B.symm hd) (B.refl _))
        (B.trans (B.symm (p.add _ _)) (B.trans (p.congr (E.add_neg d)) (f_zero p))))
    refine ⟨E.add m (E.neg d), (fibre_iff p hm _).2 ⟨_, hk, E.refl _⟩, ?_⟩
    exact E.trans (dbl m (E.neg d) hk) (E.trans (E.add_congr e (E.refl _)) (E.trans (E.symm (dbl d (E.neg d) hk))
      (E.trans (E.add_congr (E.add_neg d) (E.add_neg d)) (E.zero_add _))))

/-- An even power of what squares to `1` is `1`. -/
theorem pow_two_mul {m : Cpx} (h : Cpx.Eqv (Cpx.mul m m) Cpx.one) : ∀ k, Cpx.Eqv (pow m (k + k)) Cpx.one
  | 0 => Cpx.eqv_refl _
  | k + 1 => by
    have e : k + 1 + (k + 1) = (k + k) + 1 + 1 := congrArg Nat.succ (Nat.succ_add k k)
    rw [e]
    show Cpx.Eqv (Cpx.mul (Cpx.mul (pow m (k + k)) m) m) Cpx.one
    exact Cpx.eqv_trans (Cpx.mul_assoc _ _ _) (Cpx.eqv_trans (Cpx.mul_congr (pow_two_mul h k) h) (Cpx.mul_one _))

/-- Every natural is even or odd. -/
theorem half_or : ∀ n : Nat, (∃ k, n = k + k) ∨ ∃ k, n = k + k + 1
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 => (half_or n).elim (fun ⟨k, h⟩ => Or.inr ⟨k, congrArg Nat.succ h⟩)
      (fun ⟨k, h⟩ => Or.inl ⟨k + 1, (congrArg Nat.succ h).trans (congrArg Nat.succ (Nat.succ_add k k)).symm⟩)

/-- **`z ↦ zⁿ` has a lift of the exchange that is an exchange iff `n` is odd.** -/
theorem pow_splits_iff (n : Nat) (b : {z : Cpx // Quat.OnCircle z}) (hb : Exchange circleGrp b) :
    Splits (powCover n) b ↔ ∃ k, n = k + k + 1 := by
  constructor
  · intro ⟨m, hm, h⟩
    refine (half_or n).elim (fun ⟨k, e⟩ => ?_) id
    subst e
    exact absurd (Cpx.eqv_trans (Cpx.eqv_symm hm) (pow_two_mul h k)) hb.2
  · intro ⟨k, e⟩
    subst e
    exact ⟨b, Cpx.eqv_trans (Cpx.mul_congr (pow_two_mul hb.1 k) (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _), hb.1⟩
/-- The deck motions of the unit quaternions over the rotations of space are `1` and `−1`. -/
theorem spin_deck_iff (d : {q : Quat // Quat.NormOne q}) : Deck spinCover d ↔
    NumberTheory.Quat.Eqv d.1 NumberTheory.Quat.one ∨ NumberTheory.Quat.Eqv d.1 (NumberTheory.Quat.neg NumberTheory.Quat.one) :=
  Vec3.rot_trivial_iff d.2

theorem neg_one_mulQ (q : Quat) : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (NumberTheory.Quat.neg NumberTheory.Quat.one) q)
    (NumberTheory.Quat.neg q) :=
  let ρ := Ring.env Real.cring [q.a, q.b, q.c, q.d]
  ⟨Ring.eqv_of_check Real.cring ρ (-1 * Ring.v 0 + -(-0 * Ring.v 1) + -(-0 * Ring.v 2) + -(-0 * Ring.v 3)) (-Ring.v 0) rfl,
   Ring.eqv_of_check Real.cring ρ (-1 * Ring.v 1 + -0 * Ring.v 0 + -0 * Ring.v 3 + -(-0 * Ring.v 2)) (-Ring.v 1) rfl,
   Ring.eqv_of_check Real.cring ρ (-1 * Ring.v 2 + -(-0 * Ring.v 3) + -0 * Ring.v 0 + -0 * Ring.v 1) (-Ring.v 2) rfl,
   Ring.eqv_of_check Real.cring ρ (-1 * Ring.v 3 + -0 * Ring.v 2 + -(-0 * Ring.v 1) + -0 * Ring.v 0) (-Ring.v 3) rfl⟩

theorem one_or_neg_one_comm {d : Quat} (h : NumberTheory.Quat.Eqv d NumberTheory.Quat.one ∨
    NumberTheory.Quat.Eqv d (NumberTheory.Quat.neg NumberTheory.Quat.one)) (a : Quat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul d a) (NumberTheory.Quat.mul a d) :=
  have key : ∀ c : Quat, NumberTheory.Quat.Eqv d c → NumberTheory.Quat.Eqv (NumberTheory.Quat.mul c a) (NumberTheory.Quat.mul a c) →
      NumberTheory.Quat.Eqv (NumberTheory.Quat.mul d a) (NumberTheory.Quat.mul a d) := fun _ hc e =>
    NumberTheory.Quat.eqv_trans (NumberTheory.Quat.mul_congr hc (NumberTheory.Quat.eqv_refl a)) (NumberTheory.Quat.eqv_trans e
      (NumberTheory.Quat.mul_congr (NumberTheory.Quat.eqv_refl a) (NumberTheory.Quat.eqv_symm hc)))
  h.elim
    (fun hc => key _ hc (NumberTheory.Quat.eqv_trans (NumberTheory.Quat.one_mul a) (NumberTheory.Quat.eqv_symm (NumberTheory.Quat.mul_one a))))
    (fun hc => key _ hc (NumberTheory.Quat.eqv_trans (neg_one_mulQ a) (NumberTheory.Quat.eqv_symm (Vec3.mul_neg_oneQ a))))

/-- They commute with every unit quaternion, so the criterion applies to space too, although its motions do not commute. -/
theorem spin_central (d : {q : Quat // Quat.NormOne q}) (hd : Deck spinCover d) (a : {q : Quat // Quat.NormOne q}) :
    unitGrp.eqv (unitGrp.add d a) (unitGrp.add a d) :=
  one_or_neg_one_comm ((spin_deck_iff d).1 hd) a.1

/-- **The criterion for space.** -/
theorem spin_splits_iff {b : Rot} {m : {q : Quat // Quat.NormOne q}} (hm : rotGrp.eqv (spinCover.f m) b) :
    Splits spinCover b ↔ ∃ d, Deck spinCover d ∧ unitGrp.eqv (unitGrp.add m m) (unitGrp.add d d) :=
  splits_iff spinCover spin_central hm

/-- At an exchange, `Splits` says that some lift is itself an exchange. -/
theorem splits_exchange {V : Type u} {W : Type v} {E : AddGrp V} {B : AddGrp W} (p : GrpHom E B) {b : W} (hb : Exchange B b) :
    Splits p b ↔ ∃ m, B.eqv (p.f m) b ∧ Exchange E m :=
  ⟨fun ⟨m, h, h0⟩ => ⟨m, h, h0, fun e => hb.2 (B.trans (B.symm h) (B.trans (p.congr e) (f_zero p)))⟩,
   fun ⟨m, h, h0⟩ => ⟨m, h, h0.1⟩⟩

/-- For `n = 0` nothing lies over an exchange. -/
theorem pow_zero_empty {b : {z : Cpx // Quat.OnCircle z}} (hb : Exchange circleGrp b) (m : {z : Cpx // Quat.OnCircle z}) :
    ¬ circleGrp.eqv ((powCover 0).f m) b := fun h => hb.2 (Cpx.eqv_symm h)

end Lift

namespace Exp

/-! ## 2. The plane over the complex numbers apart from zero -/

variable {b : Real} (hb : Real.Le Real.one b) (hb' : Real.Lt Real.one b)

/-- `bˣ e(y)`. -/
def E (x y : Real) : Cpx := Cpx.mul (Cpx.ofReal (Real.expR hb x)) (cexpR y)

theorem ofReal_congr' {r s : Real} (h : Real.Eqv r s) : Cpx.Eqv (Cpx.ofReal r) (Cpx.ofReal s) := ⟨h, Real.eqv_refl _⟩

theorem nsqC_scale (r : Real) (w : Cpx) : Real.Eqv (nsqC (Cpx.mul (Cpx.ofReal r) w)) (Real.mul (Real.mul r r) (nsqC w)) :=
  Real.eqv_trans (nsqC_mul (Cpx.ofReal r) w) (Real.mul_congr
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [r]) (Ring.v 0 * Ring.v 0 + 0 * 0) (Ring.v 0 * Ring.v 0) rfl) (Real.eqv_refl _))

theorem nsqC_E (x y : Real) : Real.Eqv (nsqC (E hb x y)) (Real.mul (Real.expR hb x) (Real.expR hb x)) :=
  Real.eqv_trans (nsqC_scale (Real.expR hb x) (cexpR y)) (Real.eqv_trans
    (Real.mul_congr (Real.eqv_refl _) (cexpR_onCircle y)) (Ring.CRing.mul_one Real.cring _))

/-- The map never meets zero. -/
theorem E_pos (x y : Real) : Real.Pos (nsqC (E hb x y)) :=
  Real.pos_congr (Real.eqv_symm (nsqC_E hb x y)) (Real.pos_mul (Real.expR_pos hb x) (Real.expR_pos hb x))

theorem shuffle (p q r s : Cpx) : Cpx.Eqv (Cpx.mul (Cpx.mul p q) (Cpx.mul r s)) (Cpx.mul (Cpx.mul p r) (Cpx.mul q s)) :=
  Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [p, q, r, s]) ((Ring.v 0 * Ring.v 1) * (Ring.v 2 * Ring.v 3))
    ((Ring.v 0 * Ring.v 2) * (Ring.v 1 * Ring.v 3)) rfl

/-- **Sums go to products.** -/
theorem E_add (x y x' y' : Real) : Cpx.Eqv (E hb (Real.add x x') (Real.add y y')) (Cpx.mul (E hb x y) (E hb x' y')) :=
  Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_trans (ofReal_congr' (Real.expR_add hb x x')) (Cpx.ofReal_mul (Real.expR hb x) (Real.expR hb x')))
    (cexpR_add y y')) (shuffle (Cpx.ofReal (Real.expR hb x)) (Cpx.ofReal (Real.expR hb x')) (cexpR y) (cexpR y'))

include hb' in
theorem expR_one {x : Real} (h : Real.Eqv (Real.expR hb x) Real.one) : Real.Eqv x Real.zero :=
  Real.eqv_trans (Real.eqv_symm (Real.logR_expR hb hb' x)) (Real.eqv_trans
    (Real.logR_congr hb hb' (Real.expR_pos hb x) (Real.expR_pos hb Real.zero) (Real.eqv_trans h (Real.eqv_symm (Real.expR_zero hb))))
    (Real.logR_expR hb hb' Real.zero))

theorem one_scale (w : Cpx) {r : Real} (h : Real.Eqv r Real.one) : Cpx.Eqv (Cpx.mul (Cpx.ofReal r) w) w :=
  Cpx.eqv_trans (Cpx.mul_congr (ofReal_congr' h) (Cpx.eqv_refl w)) (Ring.CRing.one_mul Cpx.cring w)

include hb' in
/-- Over a point of the circle lie its angles, at first coordinate `0`. -/
theorem E_circle_iff (x y : Real) {w : Cpx} (hw : Quat.OnCircle w) :
    Cpx.Eqv (E hb x y) w ↔ Real.Eqv x Real.zero ∧ Cpx.Eqv (cexpR y) w := by
  constructor
  · intro h
    have h2 : Real.Eqv (Real.mul (Real.expR hb x) (Real.expR hb x)) (Real.mul Real.one Real.one) :=
      Real.eqv_trans (Real.eqv_symm (nsqC_E hb x y)) (Real.eqv_trans (nsqC_congr h)
        (Real.eqv_trans hw (Real.eqv_symm (Ring.CRing.mul_one Real.cring _))))
    have h1 := Real.eqv_of_mul_self_eqv (Real.nonNeg_of_pos (Real.expR_pos hb x)) Real.nonNeg_one h2
    exact ⟨expR_one hb hb' h1, Cpx.eqv_trans (Cpx.eqv_symm (one_scale (cexpR y) h1)) h⟩
  · intro ⟨hx, hy⟩
    exact Cpx.eqv_trans (one_scale (cexpR y) (Real.eqv_trans (Real.expR_congr hb hx) (Real.expR_zero hb))) hy

include hb' in
/-- **The deck motions are the whole turns** `(0, K)`. -/
theorem E_kernel (x y : Real) : Cpx.Eqv (E hb x y) Cpx.one ↔ Real.Eqv x Real.zero ∧ ∃ K : Weight, Real.Eqv y (intR K) :=
  (E_circle_iff hb hb' x y onCircle_one).trans (and_congr Iff.rfl (cexpR_eqv_one_iff y))

include hb' in
/-- **Over the exchange `−1` lie exactly the `(0, ½ + K)`.** -/
theorem E_half (x y : Real) : Cpx.Eqv (E hb x y) (cexpR halfR) ↔
    Real.Eqv x Real.zero ∧ ∃ K : Weight, Real.Eqv y (Real.add halfR (intR K)) :=
  (E_circle_iff hb hb' x y (cexpR_onCircle halfR)).trans (and_congr Iff.rfl (Lift.line_iff y))

theorem E_def (x y : Real) : E hb x y = Cpx.mul (Cpx.ofReal (Real.expR hb x)) (cexpR y) := rfl

/-- A quarter of a turn. -/
def quarterR : Real := Real.ofRat (SFrac.dyad (zofNat 2) (1 + 2))

/-- It is half of `½`. -/
theorem quarterR_add : Real.Eqv (Real.add quarterR quarterR) halfR :=
  Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ((Real.ofRat_eqv_iff _ _).2 rfl)

include hb' in
/-- **Over `i` lie exactly the `(0, ¼ + K)`.** -/
theorem E_quarter (x y : Real) : Cpx.Eqv (E hb x y) Cpx.i ↔
    Real.Eqv x Real.zero ∧ ∃ K : Weight, Real.Eqv y (Real.add quarterR (intR K)) := by
  refine (E_circle_iff hb hb' x y i_onCircle).trans (and_congr Iff.rfl ?_)
  refine Iff.trans ⟨fun h => Cpx.eqv_trans h (Cpx.eqv_symm cexpR_quarter), fun h => Cpx.eqv_trans h cexpR_quarter⟩
    ((cexpR_eqv_iff y quarterR).trans ⟨fun ⟨K, h⟩ => ⟨K, ?_⟩, fun ⟨K, h⟩ => ⟨K, ?_⟩⟩)
  · exact Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [y, quarterR]) (Ring.v 0) (Ring.v 1 + (Ring.v 0 + -Ring.v 1)) rfl)
      (Real.add_congr (Real.eqv_refl quarterR) h)
  · exact Real.eqv_trans (Real.add_congr h (Real.eqv_refl (Real.neg quarterR)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [quarterR, intR K]) ((Ring.v 0 + Ring.v 1) + -Ring.v 0) (Ring.v 1) rfl)

/-- What is apart from zero has positive size. -/
theorem pos_absC {z : Cpx} (hz : Real.Pos (nsqC z)) : Real.Pos (absC z) := by
  have h := Real.pos_congr (Real.eqv_symm (absC_mul_self z)) hz
  obtain ⟨c, hc⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 h))
  have ha : Real.Apart (absC z) Real.zero := Real.apart_zero_of_mul_eqv_one (y := Real.mul (absC z) c)
    (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _)) hc)
  exact ha.elim (fun hl => absurd (Real.pos_congr (Ring.CRing.zero_add Real.cring _) hl)
    ((Real.nonNeg_iff_not_pos_neg _).1 (absC_nonneg z))) (Real.pos_iff_lt _).2

include hb' in
/-- **Everything apart from zero is reached.** -/
theorem E_onto {z : Cpx} (hz : Real.Pos (nsqC z)) : ∃ x y, Cpx.Eqv (E hb x y) z := by
  have hr := pos_absC hz
  obtain ⟨c, hc⟩ := Real.exists_inv_of_apart_zero (Or.inr ((Real.pos_iff_lt _).1 hr))
  have hw : Quat.OnCircle (Cpx.mul (Cpx.ofReal c) z) := by
    refine Real.eqv_trans (nsqC_scale c z) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.eqv_symm (absC_mul_self z))) ?_)
    refine Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [c, absC z])
      ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1)) ((Ring.v 1 * Ring.v 0) * (Ring.v 1 * Ring.v 0)) rfl) ?_
    exact Real.eqv_trans (Real.mul_congr hc hc) (Ring.CRing.mul_one Real.cring _)
  obtain ⟨y, hy⟩ := cexpR_onto hw
  refine ⟨Real.logR hb hb' (absC z) hr, y, ?_⟩
  refine Cpx.eqv_trans (Cpx.mul_congr (ofReal_congr' (Real.expR_logR hb hb' (absC z) hr)) hy) ?_
  refine Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc _ _ _)) ?_
  exact Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.ofReal_mul (absC z) c)) (ofReal_congr' hc)) (Cpx.eqv_refl z))
    (Ring.CRing.one_mul Cpx.cring z)

/-! ### The plane as a cover, and its one exchange -/

/-- The plane under addition. -/
def planeGrp : AddGrp (Real × Real) where
  eqv p q := Real.Eqv p.1 q.1 ∧ Real.Eqv p.2 q.2
  zero := (Real.zero, Real.zero)
  add p q := (Real.add p.1 q.1, Real.add p.2 q.2)
  neg p := (Real.neg p.1, Real.neg p.2)
  refl _ := ⟨Real.eqv_refl _, Real.eqv_refl _⟩
  symm h := ⟨Real.eqv_symm h.1, Real.eqv_symm h.2⟩
  trans h h' := ⟨Real.eqv_trans h.1 h'.1, Real.eqv_trans h.2 h'.2⟩
  add_congr h h' := ⟨Real.add_congr h.1 h'.1, Real.add_congr h.2 h'.2⟩
  neg_congr h := ⟨Real.neg_congr h.1, Real.neg_congr h.2⟩
  add_assoc _ _ _ := ⟨Real.add_assoc _ _ _, Real.add_assoc _ _ _⟩
  zero_add _ := ⟨Ring.CRing.zero_add Real.cring _, Ring.CRing.zero_add Real.cring _⟩
  add_zero _ := ⟨Real.add_zero _, Real.add_zero _⟩
  neg_add p := ⟨Real.eqv_trans (Real.add_comm _ _) (Real.add_neg p.1), Real.eqv_trans (Real.add_comm _ _) (Real.add_neg p.2)⟩
  add_neg p := ⟨Real.add_neg p.1, Real.add_neg p.2⟩

/-- The inverse of a positive real, computed through the logarithm of 42 at its normalization `φ²`. -/
def invP (r : Real) (hr : Real.Pos r) : Real :=
  Real.expR Real.one_le_phi_sq (Real.neg (Real.logR Real.one_le_phi_sq Real.one_lt_phi_sq r hr))

theorem mul_invP (r : Real) (hr : Real.Pos r) : Real.Eqv (Real.mul r (invP r hr)) Real.one := by
  let l := Real.logR Real.one_le_phi_sq Real.one_lt_phi_sq r hr
  exact Real.eqv_trans (Real.mul_congr (Real.eqv_symm (Real.expR_logR Real.one_le_phi_sq Real.one_lt_phi_sq r hr)) (Real.eqv_refl (invP r hr)))
    (Real.eqv_trans (Real.eqv_symm (Real.expR_add Real.one_le_phi_sq l (Real.neg l)))
      (Real.eqv_trans (Real.expR_congr Real.one_le_phi_sq (Real.add_neg l)) (Real.expR_zero Real.one_le_phi_sq)))

theorem invP_congr {r s : Real} (hr : Real.Pos r) (hs : Real.Pos s) (h : Real.Eqv r s) : Real.Eqv (invP r hr) (invP s hs) :=
  Real.expR_congr Real.one_le_phi_sq (Real.neg_congr (Real.logR_congr Real.one_le_phi_sq Real.one_lt_phi_sq hr hs h))

/-- `z⁻¹ = z̄ / |z|²`. -/
def invC (z : Cpx) (hz : Real.Pos (nsqC z)) : Cpx := Cpx.mul (Cpx.ofReal (invP (nsqC z) hz)) (conj z)

/-- `z z̄ = |z|²`. -/
theorem mul_conj_eqv (z : Cpx) : Cpx.Eqv (Cpx.mul z (conj z)) (Cpx.ofReal (nsqC z)) :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (Ring.v 0 * Ring.v 0 + -(Ring.v 1 * -Ring.v 1))
      (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im]) (Ring.v 0 * -Ring.v 1 + Ring.v 1 * Ring.v 0) 0 rfl⟩

theorem mul_invC (z : Cpx) (hz : Real.Pos (nsqC z)) : Cpx.Eqv (Cpx.mul z (invC z hz)) Cpx.one := by
  let r := Cpx.ofReal (invP (nsqC z) hz)
  have e : Cpx.Eqv (Cpx.mul z (Cpx.mul r (conj z))) (Cpx.mul (Cpx.mul z (conj z)) r) :=
    Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [z, r, conj z]) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) ((Ring.v 0 * Ring.v 2) * Ring.v 1) rfl
  exact Cpx.eqv_trans e (Cpx.eqv_trans (Cpx.mul_congr (mul_conj_eqv z) (Cpx.eqv_refl r))
    (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.ofReal_mul (nsqC z) (invP (nsqC z) hz))) (ofReal_congr' (mul_invP (nsqC z) hz))))

theorem pos_nsqC_mul {z w : Cpx} (hz : Real.Pos (nsqC z)) (hw : Real.Pos (nsqC w)) : Real.Pos (nsqC (Cpx.mul z w)) :=
  Real.pos_congr (Real.eqv_symm (nsqC_mul z w)) (Real.pos_mul hz hw)

theorem pos_nsqC_invC (z : Cpx) (hz : Real.Pos (nsqC z)) : Real.Pos (nsqC (invC z hz)) :=
  Real.pos_of_mul_pos_of_pos (b := nsqC z) (Real.pos_congr (Real.eqv_symm (Real.eqv_trans (Real.mul_comm _ _)
    (Real.eqv_trans (Real.eqv_symm (nsqC_mul z (invC z hz))) (Real.eqv_trans (nsqC_congr (mul_invC z hz)) onCircle_one)))) Real.pos_one) hz

/-- The complex numbers apart from zero, under multiplication. -/
def cstarGrp : AddGrp {z : Cpx // Real.Pos (nsqC z)} where
  eqv z w := Cpx.Eqv z.1 w.1
  zero := ⟨Cpx.one, Real.pos_congr (Real.eqv_symm onCircle_one) Real.pos_one⟩
  add z w := ⟨Cpx.mul z.1 w.1, pos_nsqC_mul z.2 w.2⟩
  neg z := ⟨invC z.1 z.2, pos_nsqC_invC z.1 z.2⟩
  refl z := Cpx.eqv_refl z.1
  symm := Cpx.eqv_symm
  trans := Cpx.eqv_trans
  add_congr := Cpx.mul_congr
  neg_congr {a a'} h := Cpx.mul_congr (ofReal_congr' (invP_congr a.2 a'.2 (nsqC_congr h))) (conj_congr h)
  add_assoc _ _ _ := Cpx.mul_assoc _ _ _
  zero_add z := Ring.CRing.one_mul Cpx.cring z.1
  add_zero z := Cpx.mul_one z.1
  neg_add z := Cpx.eqv_trans (Cpx.mul_comm _ _) (mul_invC z.1 z.2)
  add_neg z := mul_invC z.1 z.2

/-- **The plane over the complex numbers apart from zero.** -/
def planeCover : Lift.GrpHom planeGrp cstarGrp where
  f p := ⟨E hb p.1 p.2, E_pos hb p.1 p.2⟩
  congr h := Cpx.mul_congr (ofReal_congr' (Real.expR_congr hb h.1)) (cexpR_congr h.2)
  add p q := E_add hb p.1 p.2 q.1 q.2

/-- **The complex numbers apart from zero have one exchange, `−1`.** -/
theorem exchange_iff (b : {z : Cpx // Real.Pos (nsqC z)}) : Lift.Exchange cstarGrp b ↔ Cpx.Eqv b.1 (cexpR halfR) := by
  constructor
  · intro ⟨h, hn⟩
    -- `b² = 1` gives `(i b)² = −1`, so `i b = ±i`
    have h1 : Cpx.Eqv (Cpx.mul (Cpx.mul Cpx.i b.1) (Cpx.mul Cpx.i b.1)) (Cpx.ofReal (Real.neg Real.one)) :=
      Cpx.eqv_trans (shuffle Cpx.i b.1 Cpx.i b.1) (Cpx.eqv_trans (Cpx.mul_congr Cpx.i_mul_i h) (Cpx.mul_one _))
    refine ((Cpx.mul_self_eqv_neg_one_iff _).1 h1).elim (fun e => ?_) (fun e => ?_)
    · exact absurd (Cover.cancel_left i_onCircle (Cpx.eqv_trans e (Cpx.eqv_symm (Cpx.mul_one Cpx.i)))) hn
    · refine Cover.cancel_left i_onCircle (Cpx.eqv_trans e (Cpx.eqv_symm ?_))
      exact Cpx.eqv_trans (Cpx.mul_comm _ _) (halfTurn_eqv_neg Cpx.i)
  · intro h
    have hc := (Lift.circle_exchange_iff ⟨cexpR halfR, cexpR_onCircle halfR⟩).2 (Cpx.eqv_refl _)
    exact ⟨Cpx.eqv_trans (Cpx.mul_congr h h) hc.1, fun e => hc.2 (Cpx.eqv_trans (Cpx.eqv_symm h) e)⟩

include hb' in
/-- **No lift of the exchange to the plane is an exchange**: twice `(0, ½ + K)` is an odd whole turn. -/
theorem not_splits (b : {z : Cpx // Real.Pos (nsqC z)}) (h : Lift.Exchange cstarGrp b) : ¬ Lift.Splits (planeCover hb) b :=
  fun ⟨m, hm, h0⟩ =>
    have hm' : Cpx.Eqv (E hb m.1 m.2) (cexpR halfR) := Cpx.eqv_trans hm ((exchange_iff b).1 h)
    let ⟨_, _, _, hn⟩ := Lift.line_lift ((E_circle_iff hb hb' m.1 m.2 (cexpR_onCircle halfR)).1 hm').2
    hn h0.2

include hb' in
/-- **`½` and `i` in one cover**: `(0, ½)` lies over the exchange `−1` and twice it is the deck motion `(0, 1)`; its half
`(0, ¼)` lies over `i`, which twice is the exchange. -/
theorem half_and_i :
    Cpx.Eqv (E hb Real.zero halfR) (cexpR halfR) ∧ Lift.Deck (planeCover hb) (Real.zero, Real.one) ∧
    planeGrp.eqv (planeGrp.add (Real.zero, halfR) (Real.zero, halfR)) (Real.zero, Real.one) ∧
    Cpx.Eqv (E hb Real.zero quarterR) Cpx.i ∧
    planeGrp.eqv (planeGrp.add (Real.zero, quarterR) (Real.zero, quarterR)) (Real.zero, halfR) ∧
    Cpx.Eqv (Cpx.mul Cpx.i Cpx.i) (cexpR halfR) :=
  ⟨(E_circle_iff hb hb' _ _ (cexpR_onCircle halfR)).2 ⟨Real.eqv_refl _, Cpx.eqv_refl _⟩,
   (E_kernel hb hb' _ _).2 ⟨Real.eqv_refl _, zofNat 1, Real.eqv_symm intR_one⟩,
   ⟨Real.add_zero _, halfR_add_halfR⟩,
   (E_circle_iff hb hb' _ _ i_onCircle).2 ⟨Real.eqv_refl _, cexpR_quarter⟩,
   ⟨Real.add_zero _, quarterR_add⟩, Cpx.eqv_trans Cpx.i_mul_i (Cpx.eqv_symm cexpR_halfR)⟩

/-! ## 3. What the refinement order and the outward order see of a size -/

/-- The nonnegative rationals below `r`: the analogue of the naturals below a cover (19). -/
def Below (r : Real) (q : SFrac) : Prop := Real.Le Real.zero (Real.ofRat q) ∧ Real.Lt (Real.ofRat q) r

theorem below_def (r : Real) (q : SFrac) : Below r q = (Real.Le Real.zero (Real.ofRat q) ∧ Real.Lt (Real.ofRat q) r) := rfl

/-- For `s ≥ 0`, refinement of what lies below is `≤` (`refines_lt_iff`, 19, for reals). -/
theorem refines_below_iff {r s : Real} (hs : Real.Le Real.zero s) : Refines (Below r) (Below s) ↔ Real.Le r s :=
  ⟨fun h => Real.le_of_not_lt fun hlt =>
      let ⟨q, h1, h2⟩ := Real.exists_ofRat_between hlt
      Real.lt_irrefl' s (Real.lt_trans' h1 (h q ⟨Real.le_of_lt' (Real.lt_of_le_of_lt' hs h1), h2⟩).2),
   fun h _ hq => ⟨hq.1, Real.lt_of_lt_of_le' hq.2 h⟩⟩

theorem exists_below_iff (r : Real) : (∃ q, Below r q) ↔ Real.Pos r :=
  ⟨fun ⟨_, h0, h1⟩ => (Real.pos_iff_lt r).2 (Real.lt_of_le_of_lt' h0 h1),
   fun h => let ⟨q, h1, h2⟩ := Real.exists_ofRat_between ((Real.pos_iff_lt r).1 h); ⟨q, Real.le_of_lt' h1, h2⟩⟩

/-- The outward order sees only whether anything lies below (`outward_lt_iff`, 19, for reals). -/
theorem outward_below_iff (r s : Real) : Outward (Potential (Below r)) (Potential (Below s)) ↔ (Real.Pos r → Real.Pos s) :=
  (outward_potential_iff _ _).trans ⟨fun h hr => (exists_below_iff s).1 (h ((exists_below_iff r).2 hr)),
    fun h hr => (exists_below_iff s).2 (h ((exists_below_iff r).1 hr))⟩

/-- The size of `bˣ e(y)` is `bˣ`. -/
theorem absC_E (x y : Real) : Real.Eqv (absC (E hb x y)) (Real.expR hb x) :=
  Real.eqv_trans (Real.sqrt_congr (nsqC_E hb x y)) (Real.sqrt_mul_self_eqv (Real.nonNeg_of_pos (Real.expR_pos hb x)))

theorem zero_le_absC (z : Cpx) : Real.Le Real.zero (absC z) :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [absC z]) (Ring.v 0) (Ring.v 0 + -0) rfl) (absC_nonneg z)

include hb' in
/-- **Refinement sees exactly the first coordinate.** -/
theorem refines_iff (x y x' y' : Real) :
    Refines (Below (absC (E hb x y))) (Below (absC (E hb x' y'))) ↔ Real.Le x x' :=
  (refines_below_iff (zero_le_absC _)).trans
    ⟨fun h => Real.le_of_not_lt fun hlt => Real.not_lt_of_le (Real.le_congr' (absC_E hb x y) (absC_E hb x' y') h) (Real.expR_lt hb hb' hlt),
     fun h => Real.le_congr' (Real.eqv_symm (absC_E hb x y)) (Real.eqv_symm (absC_E hb x' y')) (Real.expR_le hb hb' h)⟩

/-- **The outward order does not tell the values of the map apart.** -/
theorem outward_all (x y x' y' : Real) :
    Outward (Potential (Below (absC (E hb x y)))) (Potential (Below (absC (E hb x' y')))) :=
  (outward_below_iff _ _).2 fun _ => pos_absC (E_pos hb x' y')

include hb' in
/-- **What the outward order does see is being a value of the map**, that is, being apart from zero. -/
theorem outward_iff_value (z : Cpx) :
    Outward (Potential (Below (absC Cpx.one))) (Potential (Below (absC z))) ↔ ∃ x y, Cpx.Eqv (E hb x y) z := by
  refine (outward_below_iff _ _).trans ⟨fun h => ?_, fun ⟨x, y, h⟩ _ => ?_⟩
  · have hp := h (Real.pos_congr (Real.eqv_symm (absC_of_onCircle onCircle_one)) Real.pos_one)
    exact E_onto hb hb' (Real.pos_congr (absC_mul_self z) (Real.pos_mul hp hp))
  · exact Real.pos_congr (absC_congr h) (pos_absC (E_pos hb x y))

/-! ## 4. The twist carries one order into the other -/

/-- The rationals below `x`, a predicate that determines `x`. At each rational it is one truth value. -/
def Cut (x : Real) (q : SFrac) : Prop := Real.Lt (Real.ofRat q) x

theorem cut_def (x : Real) (q : SFrac) : Cut x q = Real.Lt (Real.ofRat q) x := rfl

/-- Refinement of the rationals below is `≤`. -/
theorem refines_cut_iff (x y : Real) : Refines (Cut x) (Cut y) ↔ Real.Le x y :=
  ⟨fun h => Real.le_of_not_lt fun hlt =>
      let ⟨q, h1, h2⟩ := Real.exists_ofRat_between hlt
      Real.lt_irrefl' y (Real.lt_trans' h1 (h q h2)),
   fun h _ hq => Real.lt_of_lt_of_le' hq h⟩

/-- `f` keeps the refinement order of the line. -/
def Keeps (f : Real → Real) : Prop := ∀ x y, Refines (Cut x) (Cut y) → Refines (Cut (f x)) (Cut (f y))

theorem keeps_def (f : Real → Real) :
    Keeps f = ∀ x y, Refines (Cut x) (Cut y) → Refines (Cut (f x)) (Cut (f y)) := rfl

/-- `f` carries the refinement order of the line into the outward order, at every truth value: the analogue for the
line of module 07's `ReversalCrossing`. -/
def Crosses (f : Real → Real) : Prop := ∀ x y, Refines (Cut x) (Cut y) → ∀ q, Outward (Cut (f y) q) (Cut (f x) q)

theorem crosses_def (f : Real → Real) :
    Crosses f = ∀ x y, Refines (Cut x) (Cut y) → ∀ q, Outward (Cut (f y) q) (Cut (f x) q) := rfl

theorem keeps_iff (f : Real → Real) : Keeps f ↔ ∀ x y, Real.Le x y → Real.Le (f x) (f y) :=
  ⟨fun h x y e => (refines_cut_iff _ _).1 (h x y ((refines_cut_iff _ _).2 e)),
   fun h x y e => (refines_cut_iff _ _).2 (h x y ((refines_cut_iff _ _).1 e))⟩

/-- Crossing into the outward order is reversing `≤` (07's `reversalCrossing_iff`, for the line). -/
theorem crosses_iff (f : Real → Real) : Crosses f ↔ ∀ x y, Real.Le x y → Real.Le (f y) (f x) :=
  ⟨fun h x y e => (refines_cut_iff _ _).1 fun q => (outward_prop_iff _ _).1 (h x y ((refines_cut_iff _ _).2 e) q),
   fun h x y e q => (outward_prop_iff _ _).2 ((refines_cut_iff _ _).2 (h x y ((refines_cut_iff _ _).1 e)) q)⟩

/-- The twist by `θ` turns the real line into itself, acting there as `f`. -/
def TwistsLine (θ : Real) (f : Real → Real) : Prop :=
  ∀ x, Cpx.Eqv (Cpx.mul (cexpR θ) (Cpx.ofReal x)) (Cpx.ofReal (f x))

theorem twistsLine_def (θ : Real) (f : Real → Real) :
    TwistsLine θ f = ∀ x, Cpx.Eqv (Cpx.mul (cexpR θ) (Cpx.ofReal x)) (Cpx.ofReal (f x)) := rfl

theorem mul_ofReal (w : Cpx) (x : Real) : Cpx.Eqv (Cpx.mul w (Cpx.ofReal x)) ⟨Real.mul w.re x, Real.mul w.im x⟩ :=
  ⟨Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im, x]) (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * 0)) (Ring.v 0 * Ring.v 2) rfl,
   Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re, w.im, x]) (Ring.v 0 * 0 + Ring.v 1 * Ring.v 2) (Ring.v 1 * Ring.v 2) rfl⟩

/-- A twist that turns the line into itself is the turn by `1` or by `−1`. -/
theorem twist_cases {θ : Real} {f : Real → Real} (h : TwistsLine θ f) :
    (Real.Eqv (cexpR θ).re Real.one ∧ Cpx.Eqv (cexpR θ) Cpx.one) ∨
      (Real.Eqv (cexpR θ).re (Real.neg Real.one) ∧ Cpx.Eqv (cexpR θ) (cexpR halfR)) := by
  have him : Real.Eqv (cexpR θ).im Real.zero :=
    Real.eqv_trans (Real.eqv_symm (Ring.CRing.mul_one Real.cring _))
      (Real.eqv_trans (Real.eqv_symm (mul_ofReal (cexpR θ) Real.one).2) (h Real.one).2)
  have hsq : Real.Eqv (Real.mul (cexpR θ).re (cexpR θ).re) Real.one :=
    Real.eqv_trans (Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.eqv_trans (Real.mul_congr him him)
      (Ring.CRing.mul_zero Real.cring _))) (Real.add_zero _))) (cexpR_onCircle θ)
  exact (Vec3.real_sq_one hsq).imp (fun e => ⟨e, e, him⟩)
    (fun e => ⟨e, Cpx.eqv_trans (show Cpx.Eqv (cexpR θ) (Cpx.ofReal (Real.neg Real.one)) from ⟨e, him⟩) (Cpx.eqv_symm cexpR_halfR)⟩)

theorem twist_acts {θ : Real} {f : Real → Real} (h : TwistsLine θ f) (x : Real) :
    Real.Eqv (f x) (Real.mul (cexpR θ).re x) :=
  Real.eqv_trans (Real.eqv_symm (h x).1) (mul_ofReal (cexpR θ) x).1

theorem one_ne_half : ¬ Cpx.Eqv Cpx.one (cexpR halfR) := fun h =>
  halfTurn_no_fixed onCircle_one (Cpx.eqv_trans (Cpx.mul_one _) (Cpx.eqv_symm h))

theorem acts_one {θ : Real} {f : Real → Real} (h : TwistsLine θ f) (e : Real.Eqv (cexpR θ).re Real.one) (x : Real) :
    Real.Eqv (f x) x :=
  Real.eqv_trans (twist_acts h x) (Real.eqv_trans (Real.mul_congr e (Real.eqv_refl x)) (Ring.CRing.one_mul Real.cring x))

theorem acts_neg {θ : Real} {f : Real → Real} (h : TwistsLine θ f) (e : Real.Eqv (cexpR θ).re (Real.neg Real.one)) (x : Real) :
    Real.Eqv (f x) (Real.neg x) :=
  Real.eqv_trans (twist_acts h x) (Real.eqv_trans (Real.mul_congr e (Real.eqv_refl x))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (-1 * Ring.v 0) (-Ring.v 0) rfl))

theorem neg_le_neg' {x y : Real} (h : Real.Le x y) : Real.Le (Real.neg y) (Real.neg x) :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x, y]) (Ring.v 1 + -Ring.v 0)
    (-Ring.v 0 + -(-Ring.v 1)) rfl) h

/-- **The whole turns are the twists that keep the refinement order.** -/
theorem twist_keeps_iff {θ : Real} {f : Real → Real} (h : TwistsLine θ f) :
    Keeps f ↔ ∃ K : Weight, Real.Eqv θ (intR K) := by
  refine Iff.trans ⟨fun hk => ?_, fun e => ?_⟩ (cexpR_eqv_one_iff θ)
  · refine (twist_cases h).elim (fun c => c.2) (fun c => ?_)
    exact absurd (Middle.real_neg_reflects (Real.le_congr' (acts_neg h c.1 _) (acts_neg h c.1 _)
      ((keeps_iff f).1 hk _ _ Middle.real_zero_le_one))) Middle.real_not_one_le_zero
  · exact (keeps_iff f).2 fun x y hxy => Real.le_congr' (Real.eqv_symm (acts_one h e.1 x)) (Real.eqv_symm (acts_one h e.1 y)) hxy

/-- **The half turns are the twists that carry the refinement order into the outward order.** -/
theorem twist_crosses_iff {θ : Real} {f : Real → Real} (h : TwistsLine θ f) :
    Crosses f ↔ ∃ K : Weight, Real.Eqv θ (Real.add halfR (intR K)) := by
  refine Iff.trans ⟨fun hk => ?_, fun e => ?_⟩ (Lift.line_iff θ)
  · refine (twist_cases h).elim (fun c => ?_) (fun c => c.2)
    exact absurd (Real.le_congr' (acts_one h c.1 _) (acts_one h c.1 _)
      ((crosses_iff f).1 hk _ _ Middle.real_zero_le_one)) Middle.real_not_one_le_zero
  · have e1 : Real.Eqv (cexpR θ).re (Real.neg Real.one) := (Cpx.eqv_trans e cexpR_halfR).1
    exact (crosses_iff f).2 fun x y hxy => Real.le_congr' (Real.eqv_symm (acts_neg h e1 y)) (Real.eqv_symm (acts_neg h e1 x)) (neg_le_neg' hxy)

/-- Every whole turn turns the line into itself, as the identity; every half turn does, as `−1` (`half_twists_all`). -/
theorem whole_twists (K : Weight) : TwistsLine (intR K) (fun x => x) := fun _ =>
  Cpx.eqv_trans (Cpx.mul_congr (cexpR_intR K) (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _)

theorem half_twists : TwistsLine halfR Real.neg := fun x =>
  Cpx.eqv_trans (halfTurn_eqv_neg (Cpx.ofReal x)) ⟨Real.eqv_refl _, Ring.CRing.neg_zero Real.cring⟩

/-- **The twists halfway to the crossing**: twice `θ` is a half turn, up to whole turns, iff the twist by `θ` done twice is
the crossing, iff it is the turn by `i` or `−i`. -/
theorem twist_mediates_iff (θ : Real) :
    (OpMediator Cpx.Eqv (Cpx.mul (cexpR halfR)) (Cpx.mul (cexpR θ)) ↔
      ∃ K : Weight, Real.Eqv (Real.add θ θ) (Real.add halfR (intR K))) ∧
    (OpMediator Cpx.Eqv (Cpx.mul (cexpR halfR)) (Cpx.mul (cexpR θ)) ↔ Cpx.Eqv (cexpR θ) Cpx.i ∨ Cpx.Eqv (cexpR θ) (Cpx.neg Cpx.i)) :=
  ⟨(Cover.mediators_are_fibre _ _).trans (Iff.trans
      ⟨fun h => Cpx.eqv_trans (cexpR_add θ θ) h, fun h => Cpx.eqv_trans (Cpx.eqv_symm (cexpR_add θ θ)) h⟩ (Lift.line_iff _)),
   (Cover.mediators_are_fibre _ _).trans (Lift.double_iff _)⟩

/-- A twist halfway to the crossing leaves the line. -/
theorem mediator_leaves_line {θ : Real} (h : OpMediator Cpx.Eqv (Cpx.mul (cexpR halfR)) (Cpx.mul (cexpR θ))) (f : Real → Real) :
    ¬ TwistsLine θ f := fun hf => by
  have h2 : Cpx.Eqv (Cover.sq (cexpR θ)) (cexpR halfR) := (Cover.mediators_are_fibre _ _).1 h
  refine (twist_cases hf).elim (fun c => ?_) (fun c => ?_)
  · exact one_ne_half (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.eqv_trans (Cpx.mul_congr c.2 c.2) (Cpx.mul_one _))) h2)
  · exact one_ne_half (Cpx.eqv_trans (Cpx.eqv_symm ((Lift.circle_exchange_iff ⟨cexpR halfR, cexpR_onCircle halfR⟩).2 (Cpx.eqv_refl _)).1)
      (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_congr c.2 c.2)) h2))

/-- **The twist mediates the two orders**, the outward order taken at each rational (`Cut`). The half twist acts on the line as `−1` and carries the refinement order into the
outward order; no map of the line that keeps or crosses the orders is halfway to it; the quarter twist is, and it leaves
the line. -/
theorem twist_mediates_orders :
    (TwistsLine halfR Real.neg ∧ Crosses Real.neg) ∧
    (∀ m : Real → Real, (Keeps m ∨ Crosses m) → ¬ OpMediator Real.Eqv Real.neg m) ∧
    OpMediator Cpx.Eqv (Cpx.mul (cexpR halfR)) (Cpx.mul (cexpR quarterR)) ∧
    ∀ f, ¬ TwistsLine quarterR f :=
  have hq := (twist_mediates_iff quarterR).2.2 (Or.inl cexpR_quarter)
  ⟨⟨half_twists, (crosses_iff _).2 fun _ _ h => neg_le_neg' h⟩,
   fun m hm h => Middle.no_order_act_real m ⟨hm.imp (keeps_iff m).1 (crosses_iff m).1, h⟩,
   hq, mediator_leaves_line hq⟩

/-- **The half twist exchanges the two orders**, taken at each rational: each is carried exactly onto the other. -/
theorem half_exchanges (x y : Real) :
    (Refines (Cut x) (Cut y) ↔ ∀ q, Outward (Cut (Real.neg y) q) (Cut (Real.neg x) q)) ∧
    ((∀ q, Outward (Cut y q) (Cut x q)) ↔ Refines (Cut (Real.neg x)) (Cut (Real.neg y))) := by
  have o : ∀ u v, (∀ q, Outward (Cut u q) (Cut v q)) ↔ Real.Le u v := fun u v =>
    Iff.trans ⟨fun h q => (outward_prop_iff _ _).1 (h q), fun h q => (outward_prop_iff _ _).2 (h q)⟩ (refines_cut_iff u v)
  have n : ∀ u v, Real.Le u v ↔ Real.Le (Real.neg v) (Real.neg u) := fun _ _ => ⟨neg_le_neg', Middle.real_neg_reflects⟩
  exact ⟨(refines_cut_iff x y).trans ((n x y).trans (o _ _).symm), (o y x).trans ((n y x).trans (refines_cut_iff _ _).symm)⟩

/-- Every half turn `½ + K` acts on the line as `−1`. -/
theorem half_twists_all (K : Weight) : TwistsLine (Real.add halfR (intR K)) Real.neg := fun x =>
  Cpx.eqv_trans (Cpx.mul_congr ((Lift.line_iff _).2 ⟨K, Real.eqv_refl _⟩) (Cpx.eqv_refl _)) (half_twists x)

/-- **Among multiplications by complex numbers, of any size, the mediators of the half twist are exactly `±i`.** -/
theorem mul_mediates_iff (m : Cpx) :
    OpMediator Cpx.Eqv (Cpx.mul (cexpR halfR)) (Cpx.mul m) ↔ Cpx.Eqv m Cpx.i ∨ Cpx.Eqv m (Cpx.neg Cpx.i) :=
  (Cover.mediators_are_fibre _ _).trans (Lift.double_iff m)

/-- `J (x, y) = (x − 2y, x − y)`, a linear map of the plane that is no multiplication. -/
def J (z : Cpx) : Cpx := ⟨Real.add z.re (Real.neg (Real.add z.im z.im)), Real.add z.re (Real.neg z.im)⟩
theorem J1 (a b : Real) : Real.Eqv (Real.add (Real.add a (Real.neg (Real.add b b))) (Real.neg (Real.add (Real.add a (Real.neg b)) (Real.add a (Real.neg b))))) (Real.neg a) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) ((Ring.v 0 + -(Ring.v 1 + Ring.v 1)) + -((Ring.v 0 + -Ring.v 1) + (Ring.v 0 + -Ring.v 1))) (-Ring.v 0) rfl
theorem J2 (a b : Real) : Real.Eqv (Real.add (Real.add a (Real.neg (Real.add b b))) (Real.neg (Real.add a (Real.neg b)))) (Real.neg b) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [a, b]) ((Ring.v 0 + -(Ring.v 1 + Ring.v 1)) + -(Ring.v 0 + -Ring.v 1)) (-Ring.v 1) rfl
theorem JJ (z : Cpx) : Cpx.Eqv (J (J z)) (Cpx.neg z) := ⟨J1 z.re z.im, J2 z.re z.im⟩
theorem J_congr {z w : Cpx} (h : Cpx.Eqv z w) : Cpx.Eqv (J z) (J w) :=
  ⟨Real.add_congr h.1 (Real.neg_congr (Real.add_congr h.2 h.2)), Real.add_congr h.1 (Real.neg_congr h.2)⟩
/-- **The class of maps must be named**: `J` too is halfway to the half turn of the plane. -/
theorem J_mediates : OpMediator Cpx.Eqv (Cpx.mul (cexpR halfR)) J :=
  ⟨J_congr, fun z => Cpx.eqv_trans (JJ z) (Cpx.eqv_symm (halfTurn_eqv_neg z))⟩
/-- It is multiplication by no complex number. -/
theorem J_not_twist (w : Cpx) : ¬ ∀ z, Cpx.Eqv (J z) (Cpx.mul w z) := fun h => by
  have a := (h Cpx.one).1; have b := (h Cpx.one).2; have c := (h Cpx.i).1
  have wi : Real.Eqv w.im Real.one := Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re,w.im]) (Ring.v 1) (Ring.v 0 * 0 + Ring.v 1 * 1) rfl)
    (Real.eqv_trans (Real.eqv_symm b) (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 + -0) 1 rfl))
  have c' : Real.Eqv (Real.neg (Real.add Real.one Real.one)) (Real.neg Real.one) :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-(1+1)) (0 + -(1+1)) rfl) (Real.eqv_trans c
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [w.re,w.im]) (Ring.v 0 * 0 + -(Ring.v 1 * 1)) (-Ring.v 1) rfl) (Real.neg_congr wi)))
  exact Real.zero_ne_one (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) 0 ((1+1) + -(1+1)) rfl)
    (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) c') (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) ((1+1) + -1) 1 rfl)))

/-! ### The outward order on whole potentials does not see the twist

Section 3 applies the outward order to whole potentials, section 4 at each rational. The difference matters. -/

/-- A twist changes no size, so in the sense of section 3 it changes nothing either order sees. -/
theorem twist_keeps_size (θ : Real) (z : Cpx) : Real.Eqv (absC (Cpx.mul (cexpR θ) z)) (absC z) :=
  Real.sqrt_congr (Real.eqv_trans (nsqC_mul _ _) (Real.eqv_trans (Real.mul_congr (cexpR_onCircle θ) (Real.eqv_refl _))
    (Ring.CRing.one_mul Real.cring _)))

theorem cut_inhabited (x : Real) : ∃ q, Cut x q :=
  have h : Real.Lt (Real.add x (Real.neg Real.one)) x :=
    Real.pos_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) 1 (Ring.v 0 + -(Ring.v 0 + -1)) rfl) Real.pos_one
  let ⟨q, _, h2⟩ := Real.exists_ofRat_between h
  ⟨q, h2⟩

/-- On whole potentials all cuts are outward-equivalent, so there every map of the line would cross. -/
theorem outward_cuts (x y : Real) : Outward (Potential (Cut x)) (Potential (Cut y)) :=
  (outward_potential_iff _ _).2 fun _ => cut_inhabited y

end Exp

end Geometry
