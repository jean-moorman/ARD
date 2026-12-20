import Distinction.«07_TheExchangeOfPotentialityIsMediation»
import Distinction.Counting

/-!
# 08 — The fixed point of the exchange: ½ radially, 0 isometrically

* Negation, the exchange of the two registers, has no fixed truth value (`not_iff_not_self`,
  06). Its unique fixed arrow is `False → True` (`Potentiality.swapped_with_arrow_iff`, 04).
* The ends of that arrow are indexed by `Bool` (`endProp`); negation acts on the ends as `!`
  (`not_endProp_iff`).
* A `Weight` assigns a natural number to each end. The exchange acts on weights through `!` on
  the ends (`xch`).
* Two views of weights:
  - radial, `Radial w v`: same ratio, `w false * v true = w true * v false`; invariant under
    scaling (`radial_scale`);
  - isometric, `Isometric w v`: same difference, `w false + v true = w true + v false`;
    invariant under translation (`isometric_translate`).
  The exchange preserves both views (`radial_xch`, `isometric_xch`).
* The weights fixed by the exchange are exactly those with equal ends, in both views
  (`radial_fixed_iff`, `isometric_fixed_iff`, `radial_fixed_iff_isometric_fixed`). Radially
  this is the ray of ratio ½ (`radial_fixed_iff_half`, `radial_fixed_iff_one`);
  isometrically it is the class of zero (`isometric_fixed_iff_zero`). Each view has exactly one
  fixed class (`radial_fixed_unique`, `isometric_fixed_unique`).
* The zero weight lies on every ray (`radial_zero`): radially degenerate, isometrically the
  fixed class itself.

**Bridge to the registers.** An end with weight `a` hosts `Potential (· < a)`, the indices below
`a`.
* The refinement order sees how much: `Refines (· < a) (· < b) ↔ a ≤ b` (`refines_lt_iff`).
* The outward order sees only whether: `Outward … ↔ (0 < a → 0 < b)` (`outward_lt_iff`). It is
  unchanged by scaling (`outward_lt_scale`), and it identifies amounts that refinement separates
  (`outward_two_one`, `not_refines_two_one`).
* A ray determines which ends carry weight (`radial_pos_iff`): this support is all the outward
  order sees of a ray.
* At the fixed point: the isometric collapse is exactly the two ends being
  refinement-equivalent (`isometric_fixed_iff_refines`). A radially fixed weight has
  outward-equivalent ends (`outward_ends_of_radial_fixed`), but not conversely: weight `1, 2`
  has outward-equivalent ends and is not fixed (`outward_ends_w12`, `not_radial_fixed_w12`).

**Comparing the ends through maps.** Write `Seg a` for the potential of an end of weight `a`.
* Maps are strictly finer than the outward order: `Iso → Embeds → Outward`
  (`embeds_of_iso`, `outward_of_embeds`); weights `2` and `1` are outward-equivalent but
  `Seg 2` does not embed in `Seg 1` (`not_embeds_seg_two_one`, by pigeonhole).
* Embedding is exactly the refinement register (`embeds_iff_refines`).
* The radial collapse is exactly the two ends' potentials being isomorphic
  (`radial_fixed_iff_iso_ends`); the isometric collapse is exactly mutual embedding
  (`isometric_fixed_iff_embeds_ends`). For segments these coincide.
* Weight `1, 2` has outward-equivalent ends that are not isomorphic (`not_iso_ends_w12`).

Core's `Nat.mul_self_inj` depends on `Classical.choice`, so the arithmetic is proved here.
-/

namespace Distinction

universe u v

/-! ## Ends of the fixed arrow -/

/-- The ends of `False → True`, indexed by `Bool`. -/
def endProp : Bool → Prop
  | false => False
  | true => True

/-- Negation acts on the ends as `!`. No axioms. -/
theorem not_endProp_iff : ∀ b : Bool, (¬ endProp b) ↔ endProp (!b)
  | false => ⟨fun _ => trivial, fun _ h => h⟩
  | true => ⟨fun h => h trivial, False.elim⟩

/-! ## Arithmetic, proved without axioms -/

theorem mul_self_inj' {a b : Nat} (h : a * a = b * b) : a = b :=
  match Nat.lt_trichotomy a b with
  | Or.inl hab => absurd h (Nat.ne_of_lt
      (Nat.mul_lt_mul_of_lt_of_le hab (Nat.le_of_lt hab) (Nat.zero_lt_of_lt hab)))
  | Or.inr (Or.inl e) => e
  | Or.inr (Or.inr hba) => absurd h.symm (Nat.ne_of_lt
      (Nat.mul_lt_mul_of_lt_of_le hba (Nat.le_of_lt hba) (Nat.zero_lt_of_lt hba)))

theorem add_self_inj' {a b : Nat} (h : a + a = b + b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1)
    ((Nat.two_mul a).trans (h.trans (Nat.two_mul b).symm))

theorem add_left_cancel' : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | a + 1, b, c, h =>
    add_left_cancel' a b c (Nat.succ.inj ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

theorem mul_assoc' (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (mul_assoc' a b c)).trans (Nat.mul_add a (b * c) b).symm

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) :=
  (mul_assoc' a b c).symm.trans ((congrArg (· * c) (Nat.mul_comm a b)).trans (mul_assoc' b a c))

/-! ## Weights and the exchange -/

/-- A natural-number weight on each end of the arrow. -/
abbrev Weight : Type := Bool → Nat

/-- The exchange on weights: swap the ends. -/
def xch (w : Weight) : Weight := fun b => w (!b)

/-- The zero weight. -/
def zeroW : Weight := fun _ => 0

/-- Weight `1` on each end. -/
def oneW : Weight := fun _ => 1

/-- Same ratio. -/
def Radial (w v : Weight) : Prop := w false * v true = w true * v false

/-- Same difference. -/
def Isometric (w v : Weight) : Prop := w false + v true = w true + v false

/-- `Radial w v` unfolds to its defining equation. -/
theorem radial_def (w v : Weight) : Radial w v = (w false * v true = w true * v false) := rfl

/-- `Isometric w v` unfolds to its defining equation. -/
theorem isometric_def (w v : Weight) :
    Isometric w v = (w false + v true = w true + v false) := rfl

/-- Scaling stays on the ray. -/
theorem radial_scale (w : Weight) (k : Nat) : Radial w (fun b => k * w b) :=
  mul_left_comm' (w false) k (w true) |>.trans
    ((congrArg (k * ·) (Nat.mul_comm (w false) (w true))).trans
      (mul_left_comm' k (w true) (w false)))

/-- Translation keeps the difference. -/
theorem isometric_translate (w : Weight) (k : Nat) : Isometric w (fun b => w b + k) :=
  Nat.add_left_comm (w false) (w true) k

/-- The exchange preserves the radial view. -/
theorem radial_xch {w v : Weight} (h : Radial w v) : Radial (xch w) (xch v) := h.symm

/-- The exchange preserves the isometric view. -/
theorem isometric_xch {w v : Weight} (h : Isometric w v) : Isometric (xch w) (xch v) := h.symm

/-! ## The fixed point -/

/-- Radially, the exchange fixes exactly the weights with equal ends. -/
theorem radial_fixed_iff (w : Weight) : Radial w (xch w) ↔ w false = w true :=
  ⟨mul_self_inj', fun e => congrArg (fun n => n * n) e⟩

/-- Isometrically, the exchange fixes exactly the weights with equal ends. -/
theorem isometric_fixed_iff (w : Weight) : Isometric w (xch w) ↔ w false = w true :=
  ⟨add_self_inj', fun e => congrArg (fun n => n + n) e⟩

/-- The two collapses are the same content. -/
theorem radial_fixed_iff_isometric_fixed (w : Weight) :
    Radial w (xch w) ↔ Isometric w (xch w) :=
  (radial_fixed_iff w).trans (isometric_fixed_iff w).symm

/-- Radially, the fixed weights are those whose prior share is one half of the total. -/
theorem radial_fixed_iff_half (w : Weight) :
    Radial w (xch w) ↔ w false * 2 = w false + w true :=
  (radial_fixed_iff w).trans
    ⟨fun e => (Nat.mul_two _).trans (congrArg (w false + ·) e),
     fun h => add_left_cancel' _ _ _ ((Nat.mul_two _).symm.trans h)⟩

/-- Radially, the fixed weights are those on the ray of `oneW`. -/
theorem radial_fixed_iff_one (w : Weight) : Radial w (xch w) ↔ Radial w oneW :=
  (radial_fixed_iff w).trans
    ⟨fun e => (Nat.mul_one _).trans (e.trans (Nat.mul_one _).symm),
     fun h => (Nat.mul_one _).symm.trans (h.trans (Nat.mul_one _))⟩

/-- Isometrically, the fixed weights are those in the class of zero. -/
theorem isometric_fixed_iff_zero (w : Weight) : Isometric w (xch w) ↔ Isometric w zeroW :=
  (isometric_fixed_iff w).trans Iff.rfl

/-- Radially there is exactly one fixed class. -/
theorem radial_fixed_unique {w v : Weight} (hw : Radial w (xch w)) (hv : Radial v (xch v)) :
    Radial w v :=
  (congrArg (w false * ·) ((radial_fixed_iff v).1 hv).symm).trans
    (congrArg (· * v false) ((radial_fixed_iff w).1 hw))

/-- Isometrically there is exactly one fixed class. -/
theorem isometric_fixed_unique {w v : Weight} (hw : Isometric w (xch w))
    (hv : Isometric v (xch v)) : Isometric w v :=
  (congrArg (w false + ·) ((isometric_fixed_iff v).1 hv).symm).trans
    (congrArg (· + v false) ((isometric_fixed_iff w).1 hw))

/-- The zero weight lies on every ray. -/
theorem radial_zero (v : Weight) : Radial zeroW v :=
  (Nat.zero_mul _).trans (Nat.zero_mul _).symm

/-! ## Bridge to the registers -/

section Bridge

open Potentiality

/-- The refinement order sees how much weight an end carries. -/
theorem refines_lt_iff (a b : Nat) : Refines (· < a) (· < b) ↔ a ≤ b :=
  ⟨fun h => match Nat.lt_or_ge b a with
    | Or.inl hba => absurd (h b hba) (Nat.lt_irrefl b)
    | Or.inr hab => hab,
   fun hab _ hi => Nat.lt_of_lt_of_le hi hab⟩

theorem exists_lt_iff (a : Nat) : (∃ i, i < a) ↔ 0 < a :=
  ⟨fun ⟨i, h⟩ => Nat.lt_of_le_of_lt (Nat.zero_le i) h, fun h => ⟨0, h⟩⟩

/-- The outward order sees only whether an end carries weight. -/
theorem outward_lt_iff (a b : Nat) :
    Outward (Potential (· < a)) (Potential (· < b)) ↔ (0 < a → 0 < b) :=
  (outward_potential_iff _ _).trans
    ⟨fun h ha => (exists_lt_iff b).1 (h ((exists_lt_iff a).2 ha)),
     fun h hx => (exists_lt_iff b).2 (h ((exists_lt_iff a).1 hx))⟩

theorem pos_of_pos_mul : ∀ {k a : Nat}, 0 < k * a → 0 < a
  | _, 0, h => absurd h (Nat.lt_irrefl 0)
  | _, _ + 1, _ => Nat.zero_lt_succ _

theorem pos_left_of_pos_mul {a k : Nat} (h : 0 < a * k) : 0 < a :=
  pos_of_pos_mul (Eq.subst (motive := fun n => 0 < n) (Nat.mul_comm a k) h)

theorem pos_mul_iff {k : Nat} (hk : 0 < k) (a : Nat) : 0 < k * a ↔ 0 < a :=
  ⟨pos_of_pos_mul, fun ha => Nat.mul_pos hk ha⟩

/-- The outward order is unchanged by scaling. -/
theorem outward_lt_scale {k : Nat} (hk : 0 < k) (a b : Nat) :
    Outward (Potential (· < k * a)) (Potential (· < k * b)) ↔
      Outward (Potential (· < a)) (Potential (· < b)) :=
  (outward_lt_iff _ _).trans
    ((⟨fun h ha => (pos_mul_iff hk b).1 (h ((pos_mul_iff hk a).2 ha)),
       fun h hka => (pos_mul_iff hk b).2 (h ((pos_mul_iff hk a).1 hka))⟩ :
      (0 < k * a → 0 < k * b) ↔ (0 < a → 0 < b)).trans (outward_lt_iff a b).symm)

/-- The outward order identifies weight `2` with weight `1` … -/
theorem outward_two_one : Outward (Potential (· < 2)) (Potential (· < 1)) :=
  (outward_lt_iff 2 1).2 fun _ => Nat.zero_lt_succ 0

/-- … in both directions … -/
theorem outward_one_two : Outward (Potential (· < 1)) (Potential (· < 2)) :=
  (outward_lt_iff 1 2).2 fun _ => Nat.zero_lt_succ 1

/-- … which the refinement order separates. -/
theorem not_refines_two_one : ¬ Refines (· < 2) (· < 1) :=
  fun h => Nat.lt_irrefl 1 (h 1 (Nat.lt_succ_self 1))

/-- A ray determines which ends carry weight. -/
theorem radial_pos_iff {w v : Weight} (h : Radial w v) (hw : 0 < w true) (hv : 0 < v true) :
    0 < w false ↔ 0 < v false :=
  have e : w false * v true = w true * v false := h
  ⟨fun h0 => pos_of_pos_mul (Eq.subst (motive := fun n => 0 < n) e (Nat.mul_pos h0 hv)),
   fun h0 => pos_left_of_pos_mul
     (Eq.subst (motive := fun n => 0 < n) e.symm (Nat.mul_pos hw h0))⟩

/-- The isometric collapse is exactly the two ends being refinement-equivalent. -/
theorem isometric_fixed_iff_refines (w : Weight) :
    Isometric w (xch w) ↔
      (Refines (· < w false) (· < w true) ∧ Refines (· < w true) (· < w false)) :=
  (isometric_fixed_iff w).trans
    ⟨fun e => ⟨(refines_lt_iff _ _).2 (Nat.le_of_eq e), (refines_lt_iff _ _).2 (Nat.le_of_eq e.symm)⟩,
     fun ⟨h₁, h₂⟩ => Nat.le_antisymm ((refines_lt_iff _ _).1 h₁) ((refines_lt_iff _ _).1 h₂)⟩

/-- A radially fixed weight has outward-equivalent ends. -/
theorem outward_ends_of_radial_fixed (w : Weight) (h : Radial w (xch w)) :
    Outward (Potential (· < w false)) (Potential (· < w true)) ∧
      Outward (Potential (· < w true)) (Potential (· < w false)) :=
  have e := (radial_fixed_iff w).1 h
  ⟨(outward_lt_iff _ _).2 fun hp => Eq.subst (motive := fun n => 0 < n) e hp,
   (outward_lt_iff _ _).2 fun hp => Eq.subst (motive := fun n => 0 < n) e.symm hp⟩

/-- Weight `1` on the prior end and `2` on the posterior end. -/
def w12 : Weight
  | false => 1
  | true => 2

/-- `w12` has outward-equivalent ends … -/
theorem outward_ends_w12 :
    Outward (Potential (· < w12 false)) (Potential (· < w12 true)) ∧
      Outward (Potential (· < w12 true)) (Potential (· < w12 false)) :=
  ⟨(outward_lt_iff _ _).2 fun _ => Nat.zero_lt_succ 1,
   (outward_lt_iff _ _).2 fun _ => Nat.zero_lt_succ 0⟩

/-- … but is not fixed by the exchange. -/
theorem not_radial_fixed_w12 : ¬ Radial w12 (xch w12) :=
  fun h => Nat.ne_of_lt (Nat.lt_succ_self 1) ((radial_fixed_iff w12).1 h)

end Bridge

/-! ## Comparing the ends through maps -/

section Maps

open Potentiality

/-- An isomorphism gives an embedding. -/
theorem embeds_of_iso {A : Sort u} {B : Sort v} (i : Iso A B) : Embeds A B :=
  ⟨i.toFun, i.toFun_injective⟩

/-- An embedding gives the outward order. -/
theorem outward_of_embeds {A : Sort u} {B : Sort v} (h : Embeds A B) : Outward A B :=
  let ⟨f, _⟩ := h
  (outward_iff A B).2 fun a => ⟨f a⟩

/-- Pigeonhole: `Seg 2` does not embed in `Seg 1`, although they are outward-equivalent. -/
theorem not_embeds_seg_two_one : ¬ Embeds (Seg 2) (Seg 1) :=
  fun h => Nat.lt_irrefl 1 (le_of_embeds_seg h)

/-- Embedding of the ends is exactly the refinement register. -/
theorem embeds_iff_refines (a b : Nat) : Embeds (Seg a) (Seg b) ↔ Refines (· < a) (· < b) :=
  (embeds_seg_iff a b).trans (refines_lt_iff a b).symm

/-- The radial collapse is exactly the two ends' potentials being isomorphic. -/
theorem radial_fixed_iff_iso_ends (w : Weight) :
    Radial w (xch w) ↔ Nonempty (Iso (Seg (w false)) (Seg (w true))) :=
  (radial_fixed_iff w).trans (nonempty_iso_seg_iff _ _).symm

/-- The isometric collapse is exactly mutual embedding of the ends. -/
theorem isometric_fixed_iff_embeds_ends (w : Weight) :
    Isometric w (xch w) ↔
      Embeds (Seg (w false)) (Seg (w true)) ∧ Embeds (Seg (w true)) (Seg (w false)) :=
  (isometric_fixed_iff w).trans
    ((nonempty_iso_seg_iff _ _).symm.trans (nonempty_iso_seg_iff_embeds _ _))

/-- Weight `1, 2` has outward-equivalent ends that are not isomorphic. -/
theorem not_iso_ends_w12 : ¬ Nonempty (Iso (Seg (w12 false)) (Seg (w12 true))) :=
  fun h => not_radial_fixed_w12 ((radial_fixed_iff_iso_ends w12).2 h)

end Maps

end Distinction
