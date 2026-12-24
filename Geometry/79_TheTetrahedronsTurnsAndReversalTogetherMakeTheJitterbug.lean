import Geometry.«76_TurningOnePointByTheTetrahedronsRotationsMakesTheJitterbug»
import Geometry.«78_EveryTurnOfSpaceReversesOneDirectionAndThenAnother»

/-!
# 79 — The tetrahedron's turns and reversal together make the jitterbug

(Title and readings approved by the author 2026-12-23.) No axioms.

Module 76 turns one point by the tetrahedron's rotations. From any point this makes a figure of twelve labelled points, which may coincide. This module says when the figure is the jitterbug: the turns make it, and
reversal, asked to keep it, decides. (The title is to be read so. Adding to a figure the negatives of its points is something else, and need not give a jitterbug: `Orbit.both_not_jitterbug`.)

* **Reversal keeps the figure exactly when a coordinate of the point is `0`** (`Orbit.reversible_iff`): *keeps* means that with each point the figure has the opposite one (`Orbit.Reversible`). That one of the three
  coordinates is `0` is proved outright, not doubly refuted.
* **Then, and only then, the figure is a jitterbug** (`Orbit.reversible_iff_jitterbug`), the twelve labelled points of 58 for some real weights `a, b`; and every pair of real weights arises (`Orbit.jitterbug_reversible`). So, up to a turn of the
  tetrahedron, the starting point `(0, a, b)` is not a choice: it is what asking for reversal leaves.
* **Up to scale it is a moment of 58**, whose weights are nonnegative with `a² − ab + b² = 1`, when the point is apart from `0`; doubly refuted (`Orbit.to_flex`). Nonnegative weights cannot be had outright without a decision about signs
  (`Orbit.no_sign`), and the point `0` gives no moment (`Orbit.zero_point`).
* A figure may be started from any of its points (`Orbit.made_iff_of_made`).
-/

namespace Geometry
open NumberTheory
open Jitter Hurwitz
namespace Orbit

/-- The point `v` is one of the places to which the rotations of the tetrahedron take `p`. -/
def Made (p v : Vec3) : Prop := ∃ f, Keeps f ∧ Vec3.Eqv v (f p)

theorem made_def (p v : Vec3) : Made p v = ∃ f, Keeps f ∧ Vec3.Eqv v (f p) := rfl

/-- The figure made from `p` is kept by reversal: with each point it has the opposite one. -/
def Reversible (p : Vec3) : Prop := ∀ v, Made p v → Made p (Vec3.neg v)

theorem reversible_def (p : Vec3) : Reversible p = ∀ v, Made p v → Made p (Vec3.neg v) := rfl

theorem neg_congr {v w : Vec3} (h : Vec3.Eqv v w) : Vec3.Eqv (Vec3.neg v) (Vec3.neg w) :=
  ⟨Real.neg_congr h.1, Real.neg_congr h.2.1, Real.neg_congr h.2.2⟩

theorem neg_smul_one (v : Vec3) : Vec3.Eqv (Vec3.neg v) (Vec3.smul (Real.neg Real.one) v) :=
  have e : ∀ x : Real, Real.Eqv (Real.neg x) (Real.mul (Real.neg Real.one) x) := fun x =>
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (-Ring.v 0) (-1 * Ring.v 0) rfl
  ⟨e _, e _, e _⟩

theorem keeps_neg {f : Vec3 → Vec3} (hf : Vec3.IsRotation f) (v : Vec3) : Vec3.Eqv (Vec3.neg (f v)) (f (Vec3.neg v)) :=
  Vec3.eqv_trans (neg_smul_one _) (Vec3.eqv_trans (Vec3.eqv_symm (hf.smul _ v)) (hf.congr (Vec3.eqv_symm (neg_smul_one v))))

theorem zero_of_neg {x : Real} (h : Real.Eqv (Real.neg x) x) : Real.Eqv x Real.zero :=
  Circle.eqv_zero_of_neg_eqv h

theorem chain {x y z : Real} (h1 : Real.Eqv (Real.neg x) y) (h2 : Real.Eqv (Real.neg y) z) (h3 : Real.Eqv (Real.neg z) x) :
    Real.Eqv x Real.zero :=
  zero_of_neg (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [x]) (-Ring.v 0) (-(-(-Ring.v 0))) rfl)
    (Real.eqv_trans (Real.neg_congr (Real.eqv_trans (Real.neg_congr h1) h2)) h3))

/-- A turn that reverses `p` leaves some coordinate of `p` no choice but `0`. -/
theorem zero_of_reversed {p : Vec3} : ∀ l : Lbl, Vec3.Eqv (Vec3.neg p) (turn l p) →
    Real.Eqv p.x Real.zero ∨ Real.Eqv p.y Real.zero ∨ Real.Eqv p.z Real.zero := by
  have n : ∀ {u v : Real}, Real.Eqv (Real.neg u) (Real.neg v) → Real.Eqv u v := fun {u v} h =>
    Real.eqv_trans (Real.eqv_symm (Ring.CRing.neg_neg Real.cring u)) (Real.eqv_trans (Real.neg_congr h) (Ring.CRing.neg_neg Real.cring v))
  have two : ∀ {x y z : Real}, Real.Eqv x y → Real.Eqv y z → Real.Eqv (Real.neg z) x → Real.Eqv x Real.zero := fun h1 h2 h3 =>
    zero_of_neg (Real.eqv_trans (Real.neg_congr (Real.eqv_trans h1 h2)) h3)
  intro ⟨c, s, t⟩ h
  cases c <;> cases s <;> cases t
  · exact Or.inl (zero_of_neg h.1)
  · exact Or.inr (Or.inr (zero_of_neg h.2.2))
  · exact Or.inr (Or.inl (zero_of_neg h.2.1))
  · exact Or.inl (zero_of_neg h.1)
  -- −x = ±z, −y = ±x, −z = ±y, with an even number of minus signs
  · exact Or.inl (two (n h.1) (n h.2.2) h.2.1)
  · exact Or.inr (Or.inr (two (n h.2.2) (n h.2.1) h.1))
  · exact Or.inr (Or.inl (two (n h.2.1) (n h.1) h.2.2))
  · exact Or.inl (chain h.1 h.2.2 h.2.1)
  -- −x = ±y, −y = ±z, −z = ±x
  · exact Or.inl (two (n h.1) (n h.2.1) h.2.2)
  · exact Or.inr (Or.inr (two (n h.2.2) (n h.1) h.2.1))
  · exact Or.inr (Or.inl (two (n h.2.1) (n h.2.2) h.1))
  · exact Or.inl (chain h.1 h.2.1 h.2.2)

theorem made_self (p : Vec3) : Made p p := ⟨fun v => v, ⟨Vec3.id_isRotation, fun _ h => h⟩, Vec3.eqv_refl p⟩

/-- A half turn about an axis across `p` reverses `p`. -/
theorem reversed_of_zero {p : Vec3} (h : Real.Eqv p.x Real.zero ∨ Real.Eqv p.y Real.zero ∨ Real.Eqv p.z Real.zero) :
    ∃ l, Vec3.Eqv (Vec3.neg p) (turn l p) := by
  have z : ∀ {u : Real}, Real.Eqv u Real.zero → Real.Eqv (Real.neg u) u := fun h =>
    Real.eqv_trans (Real.neg_congr h) (Real.eqv_trans (Ring.CRing.neg_zero Real.cring) (Real.eqv_symm h))
  have r := Real.eqv_refl
  rcases h with h | h | h
  · exact ⟨(.x, false, false), z h, r _, r _⟩
  · exact ⟨(.x, true, false), r _, z h, r _⟩
  · exact ⟨(.x, false, true), r _, r _, z h⟩

/-- **Reversal keeps the figure exactly when the point lies across one of the three axes.** -/
theorem reversible_iff (p : Vec3) : Reversible p ↔ (Real.Eqv p.x Real.zero ∨ Real.Eqv p.y Real.zero ∨ Real.Eqv p.z Real.zero) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := h p (made_self p)
    obtain ⟨l, el⟩ := keeps_turn hf
    exact zero_of_reversed l (Vec3.eqv_trans e (el p))
  · intro h v ⟨f, hf, e⟩
    obtain ⟨l, el⟩ := reversed_of_zero h
    exact ⟨_, keeps_comp hf (turn_keeps l), Vec3.eqv_trans (neg_congr e) (Vec3.eqv_trans (keeps_neg hf.1 p) (hf.1.congr el))⟩

/-- A figure may be started from any of its points. -/
theorem made_iff_of_made {p q : Vec3} (h : Made p q) (v : Vec3) : Made p v ↔ Made q v := by
  obtain ⟨f, hf, e⟩ := h
  have push : ∀ {p q : Vec3} {f : Vec3 → Vec3}, Keeps f → Vec3.Eqv q (f p) → Made q v → Made p v := fun hf e ⟨g, hg, e'⟩ =>
    ⟨_, keeps_comp hg hf, Vec3.eqv_trans e' (hg.1.congr e)⟩
  obtain ⟨g, hg, i⟩ := keeps_inv hf
  obtain ⟨k, hk, j⟩ := keeps_inv hg
  -- `g` undoes `f` on both sides: `f = k` everywhere
  have fk : ∀ w, Vec3.Eqv (f w) (k w) := fun w =>
    Vec3.eqv_trans (hf.1.congr (Vec3.eqv_symm (j w))) (i (k w))
  have gf : Vec3.Eqv p (g q) := Vec3.eqv_symm (Vec3.eqv_trans (hg.1.congr (Vec3.eqv_trans e (fk p))) (j p))
  exact ⟨push hg gf, push hf e⟩

/-- **The jitterbug is what the tetrahedron's rotations make from one point and reversal keeps**: the figure made from `p` is kept by reversal
exactly when it is a jitterbug, the twelve labelled points of module 58 for some real weights. -/
theorem reversible_iff_jitterbug (p : Vec3) : Reversible p ↔
    ∃ a b, ∀ v, Made p v ↔ ∃ l, Vec3.Eqv v (vec (pt Real.cring a b l)) := by
  have J : ∀ {a b : Real} {p : Vec3}, Made p (start a b) → ∀ v, Made p v ↔ ∃ l, Vec3.Eqv v (vec (pt Real.cring a b l)) :=
    fun {a b _} h v => (made_iff_of_made h v).trans (orbit_rotations a b v).symm
  constructor
  · intro h
    have r := Real.eqv_refl
    have s := fun {u : Real} (h : Real.Eqv u Real.zero) => Real.eqv_symm h
    rcases (reversible_iff p).1 h with h | h | h
    · exact ⟨p.y, p.z, J ⟨_, (turn_keeps (.x, true, true)), s h, r _, r _⟩⟩
    · exact ⟨p.z, p.x, J ⟨_, (turn_keeps (.z, true, true)), s h, r _, r _⟩⟩
    · exact ⟨p.x, p.y, J ⟨_, (turn_keeps (.y, true, true)), s h, r _, r _⟩⟩
  · intro ⟨a, b, h⟩ v hv
    have hs : Made p (start a b) := (h _).2 ((orbit_rotations a b _).2 (made_self _))
    exact (made_iff_of_made hs _).2 ((reversible_iff (start a b)).2 (Or.inl (Real.eqv_refl _)) v ((made_iff_of_made hs v).1 hv))

/-! ## Which jitterbug -/

open Ring (v)
/-- An identity of real polynomials, checked by the normalizer. -/
abbrev ck' (l : List Real) (e f : Ring.Expr) (h : Ring.check e f = true) := Ring.eqv_of_check Real.cring (Ring.env Real.cring l) e f h

/-- `x` is one of the twelve labelled points of the jitterbug with weights `a, b`. -/
def Fig (a b : Real) (x : Vec3) : Prop := ∃ l, Vec3.Eqv x (vec (pt Real.cring a b l))

/-- **Every jitterbug arises**: for all real weights some point, `(0, a, b)`, makes it, and reversal keeps it. -/
theorem jitterbug_reversible (a b : Real) : ∃ p, Reversible p ∧ ∀ x, Made p x ↔ Fig a b x :=
  ⟨start a b, (reversible_iff _).2 (Or.inl (Real.eqv_refl _)), fun x => (orbit_rotations a b x).symm⟩

theorem zero_sg_iff {t : Bool} {u : Real} (h : Real.Eqv u Real.zero) : Real.Eqv (sg Real.cring t u) Real.zero := by
  cases t
  · exact Real.eqv_trans (Real.neg_congr h) (Ring.CRing.neg_zero Real.cring)
  · exact h

/-- The point `0` is kept by reversal, and at no scale is its figure a moment of 58. -/
theorem zero_point : Reversible Vec3.zero ∧ ¬ ∃ k a b, Flex a b ∧ ∀ x, Made (Vec3.smul k Vec3.zero) x ↔ Fig a b x := by
  refine ⟨(reversible_iff _).2 (Or.inl (Real.eqv_refl _)), fun ⟨k, a, b, hf, h⟩ => ?_⟩
  have z : Vec3.Eqv (Vec3.smul k Vec3.zero) Vec3.zero := have e := Ring.CRing.mul_zero Real.cring k; ⟨e, e, e⟩
  obtain ⟨g, hg, e⟩ := (h _).2 ⟨(.x, true, true), Vec3.eqv_refl _⟩
  have d := Real.eqv_trans (Vec3.dot_congr e e) (Real.eqv_trans (hg.1.dot _ _) (Vec3.dot_congr z z))
  have d' : Real.Eqv (Real.add (Real.mul a a) (Real.mul b b)) Real.zero := Real.eqv_trans (ck' [a, b] (v 0 * v 0 + v 1 * v 1) (0 * 0 + v 0 * v 0 + v 1 * v 1) rfl)
    (Real.eqv_trans d (ck' [] (0 * 0 + 0 * 0 + 0 * 0) 0 rfl))
  have q : ∀ {s t : Real}, Real.Eqv (Real.add (Real.mul s s) (Real.mul t t)) Real.zero → Real.Eqv s Real.zero := fun {s t} h =>
    Real.eqv_of_not_apart fun ap => Real.not_pos_zero (Real.pos_congr h (Real.pos_add_nonneg (Mirror.pos_sq ap) (Real.nonNeg_mul_self t)))
  exact flex_not_both hf (q d') (q (Real.eqv_trans (Real.add_comm _ _) d'))

/-- Nonnegative weights cannot be had outright without deciding, for every real, that it or its negative is nonnegative. -/
theorem no_sign (H : ∀ p, Reversible p → ∃ a b, Real.NonNeg a ∧ Real.NonNeg b ∧ ∀ x, Made p x ↔ Fig a b x) (a : Real) :
    Real.NonNeg a ∨ Real.NonNeg (Real.neg a) := by
  obtain ⟨a', b', ha, hb, h⟩ := H (start a Real.one) ((reversible_iff _).2 (Or.inl (Real.eqv_refl _)))
  obtain ⟨⟨c, s, t⟩, e⟩ := (h _).1 (made_self _)
  cases c
  · cases s
    · exact Or.inr (Real.nonNeg_congr (Real.eqv_symm (Real.eqv_trans (Real.neg_congr e.2.1) (Ring.CRing.neg_neg Real.cring a'))) ha)
    · exact Or.inl (Real.nonNeg_congr (Real.eqv_symm e.2.1) ha)
  · exact Or.inl (Real.nonNeg_congr (Real.eqv_symm e.2.1) Real.nonNeg_zero)
  · exact (not_one_zero e.2.2).elim

theorem flip_a (a b : Real) : Made (start a b) (start (Real.neg a) b) :=
  ⟨_, turn_keeps (.x, false, true), Real.eqv_symm (zero_sg_iff (t := false) (Real.eqv_refl _)), Real.eqv_refl _, Real.eqv_refl _⟩
theorem flip_b (a b : Real) : Made (start a b) (start a (Real.neg b)) :=
  ⟨_, turn_keeps (.x, true, false), Real.eqv_symm (zero_sg_iff (t := false) (Real.eqv_refl _)), Real.eqv_refl _, Real.eqv_refl _⟩
theorem made_trans {p q x : Vec3} (h : Made p q) (h' : Made q x) : Made p x := (made_iff_of_made h x).2 h'

theorem nfpos {a b : Real} (d : Real.Pos (Real.add (Real.mul a a) (Real.mul b b))) : Real.Pos (nf Real.cring a b) :=
  have d2 : Real.Pos (Real.add (nf Real.cring a b) (nf Real.cring a b)) :=
    Real.pos_congr (ck' [a, b] ((v 0 * v 0 + v 1 * v 1) + (v 0 + -v 1) * (v 0 + -v 1)) ((v 0 * v 0 + -(v 0 * v 1) + v 1 * v 1) + (v 0 * v 0 + -(v 0 * v 1) + v 1 * v 1)) rfl)
      (Real.pos_add_nonneg d (Real.nonNeg_mul_self (Real.add a (Real.neg b))))
  (Corners.pos_split d2).elim id id
theorem dpos {p : Vec3} (hp : Real.Pos (Vec3.dot p p)) {a b : Real} (h : Made p (start a b)) : Real.Pos (Real.add (Real.mul a a) (Real.mul b b)) :=
  let ⟨_, hf, e⟩ := h
  have e1 := Vec3.dot_congr e e
  have e2 := hf.1.dot p p
  have e0 : Real.Eqv (Real.add (Real.mul a a) (Real.mul b b)) (Vec3.dot (start a b) (start a b)) := ck' [a, b] (v 0 * v 0 + v 1 * v 1) (0 * 0 + v 0 * v 0 + v 1 * v 1) rfl
  Real.pos_congr (Real.eqv_symm (Real.eqv_trans e0 (Real.eqv_trans e1 e2))) hp
theorem flexk {k a b : Real} (hk : Real.Pos k) (ha : Real.NonNeg a) (hb : Real.NonNeg b) (ek : Real.Eqv (Real.mul (Real.mul k k) (nf Real.cring a b)) Real.one) :
    Flex (Real.mul k a) (Real.mul k b) :=
  have e : Real.Eqv (nf Real.cring (Real.mul k a) (Real.mul k b)) (Real.mul (Real.mul k k) (nf Real.cring a b)) :=
    ck' [k, a, b] (v 0 * v 1 * (v 0 * v 1) + -(v 0 * v 1 * (v 0 * v 2)) + v 0 * v 2 * (v 0 * v 2)) (v 0 * v 0 * (v 1 * v 1 + -(v 1 * v 2) + v 2 * v 2)) rfl
  ⟨Real.nonNeg_mul (Real.nonNeg_of_pos hk) ha, Real.nonNeg_mul (Real.nonNeg_of_pos hk) hb, Real.eqv_trans e ek⟩
theorem madek {p : Vec3} (k : Real) {a b : Real} (h : Made p (start a b)) : Made (Vec3.smul k p) (start (Real.mul k a) (Real.mul k b)) :=
  let ⟨f, hf, e⟩ := h
  have e0 : Vec3.Eqv (start (Real.mul k a) (Real.mul k b)) (Vec3.smul k (start a b)) := ⟨Real.eqv_symm (Ring.CRing.mul_zero Real.cring k), Real.eqv_refl _, Real.eqv_refl _⟩
  ⟨f, hf, Vec3.eqv_trans e0 (Vec3.eqv_trans (Vec3.smul_congr k e) (Vec3.eqv_symm (hf.1.smul k p)))⟩
theorem to_flex_of_signs {p : Vec3} (hp : Real.Pos (Vec3.dot p p)) {a b : Real} (ha : Real.NonNeg a) (hb : Real.NonNeg b) (h : Made p (start a b)) :
    ∃ k a b, Real.Pos k ∧ Flex a b ∧ ∀ x, Made (Vec3.smul k p) x ↔ Fig a b x :=
  let ⟨k, hk, ek⟩ := Mirror.scale (nfpos (dpos hp h))
  ⟨k, Real.mul k a, Real.mul k b, hk, flexk hk ha hb ek, fun x => (made_iff_of_made (madek k h) x).trans (orbit_rotations _ _ x).symm⟩

/-- **A figure kept by reversal, made from a point apart from `0`, is at some positive scale a moment of 58's jitterbug**, with nonnegative weights and `a² − ab + b² = 1`; doubly refuted. -/
theorem to_flex {p : Vec3} (hr : Reversible p) (hp : Real.Pos (Vec3.dot p p)) :
    ¬¬ ∃ k a b, Real.Pos k ∧ Flex a b ∧ ∀ x, Made (Vec3.smul k p) x ↔ Fig a b x := fun no => by
  obtain ⟨a, b, h⟩ := (reversible_iff_jitterbug p).1 hr
  have h : Made p (start a b) := (h _).2 ((orbit_rotations a b _).2 (made_self _))
  have sgn : ∀ {a : Real} {C : Prop}, (Real.NonNeg a → ¬ C) → (Real.NonNeg (Real.neg a) → ¬ C) → ¬ C := fun {a C} f g c => by
    have n : ¬ Real.Pos (Real.neg a) := fun q => g (Real.nonNeg_of_pos q) c
    exact f ((Real.nonNeg_iff_not_pos_neg a).2 n) c
  refine sgn (a := a) (C := True) (fun ha _ => ?_) (fun ha _ => ?_) trivial
  · exact sgn (a := b) (C := True) (fun hb _ => no (to_flex_of_signs hp ha hb h)) (fun hb _ => no (to_flex_of_signs hp ha hb (made_trans h (flip_b _ _)))) trivial
  · have h' := made_trans h (flip_a a b)
    exact sgn (a := b) (C := True) (fun hb _ => no (to_flex_of_signs hp ha hb h')) (fun hb _ => no (to_flex_of_signs hp ha hb (made_trans h' (flip_b _ _)))) trivial

/-- `x` or its negative is one of the places to which the rotations of the tetrahedron take `p`. -/
def Both (p x : Vec3) : Prop := Made p x ∨ Made p (Vec3.neg x)
/-- Adding the negatives of the points to a figure does not make a jitterbug of it: from `(1, 1, 1)` one gets no jitterbug. -/
theorem both_not_jitterbug : ¬ ∃ a b, ∀ x, Both ⟨Real.one, Real.one, Real.one⟩ x ↔ Fig a b x := fun ⟨a, b, h⟩ => by
  have no : ∀ x, Made ⟨Real.one, Real.one, Real.one⟩ x → ¬ Real.Eqv x.x Real.zero := fun x ⟨f, hf, e⟩ hx => by
    obtain ⟨⟨c, s, t⟩, el⟩ := keeps_turn hf
    have e := Vec3.eqv_trans e (el _)
    have g : ∀ t, ¬ Real.Eqv (sg Real.cring t Real.one) Real.zero := fun t => by
      cases t
      · exact fun h => not_one_zero (Real.eqv_trans (Real.eqv_symm (Ring.CRing.neg_neg Real.cring _)) (Real.eqv_trans (Real.neg_congr h) (Ring.CRing.neg_zero Real.cring)))
      · exact not_one_zero
    cases c <;> exact g _ (Real.eqv_trans (Real.eqv_symm e.1) hx)
  have s := (h (start a b)).2 ⟨(.x, true, true), Vec3.eqv_refl _⟩
  exact s.elim (fun s => no _ s (Real.eqv_refl _)) (fun s => no _ s (Ring.CRing.neg_zero Real.cring))

end Orbit
end Geometry
