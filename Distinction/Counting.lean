import Potentiality

/-!
# Counting segments by maps

`Seg a` is `Potential (· < a)`, the naturals below `a`. Three comparisons by maps:
* `Outward (Seg a) (Seg b)` sees only whether: `0 < a → 0 < b` (in 08).
* `Embeds (Seg a) (Seg b)`, an injective map, sees how much: `a ≤ b` (`embeds_seg_iff`). The
  forward direction is the pigeonhole principle (`le_of_embeds_seg`).
* `Nonempty (Iso (Seg a) (Seg b))` sees exactly: `a = b` (`nonempty_iso_seg_iff`). Mutual
  embedding already gives an isomorphism (`nonempty_iso_seg_iff_embeds`).

The pigeonhole principle is proved directly: core's `div`/`mod` and some order lemmas carry
axioms, and none are needed here.
-/

namespace Distinction

open Potentiality

universe u v

/-- The naturals below `a`. -/
abbrev Seg (a : Nat) : Type := Potential (fun i : Nat => i < a)

/-- Some injective map `A → B` exists. -/
def Embeds (A : Sort u) (B : Sort v) : Prop := ∃ f : A → B, ∀ x y, f x = f y → x = y

/-- `Embeds A B` unfolds to its defining statement. -/
theorem embeds_def (A : Sort u) (B : Sort v) :
    Embeds A B = ∃ f : A → B, ∀ x y, f x = f y → x = y := rfl

/-- Pigeonhole, for `Nat`-valued maps on `{i // i < a}`. -/
theorem le_of_inj_nat : ∀ (a b : Nat) (F : Nat → Nat), (∀ i, i < a → F i < b) →
    (∀ i j, i < a → j < a → F i = F j → i = j) → a ≤ b
  | 0, _, _, _, _ => Nat.zero_le _
  | a + 1, 0, _, hb, _ => absurd (hb 0 (Nat.zero_lt_succ a)) (Nat.not_lt_zero _)
  | a + 1, b + 1, F, hb, hinj => by
    have ha : a < a + 1 := Nat.lt_succ_self a
    have hFa : F a < b + 1 := hb a ha
    let G : Nat → Nat := fun i => if F i = b then F a else F i
    have hG_lt : ∀ i, i < a → G i < b := by
      intro i hi
      have hi' : i < a + 1 := Nat.lt_succ_of_lt hi
      show (if F i = b then F a else F i) < b
      cases Nat.decEq (F i) b with
      | isTrue h =>
        rw [ite_eq_left h]
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hFa)
          (fun e => Nat.ne_of_lt hi (hinj i a hi' ha (h.trans e.symm)))
      | isFalse h =>
        rw [ite_eq_right h]
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hb i hi')) h
    have hG_inj : ∀ i j, i < a → j < a → G i = G j → i = j := by
      intro i j hi hj e
      have hi' : i < a + 1 := Nat.lt_succ_of_lt hi
      have hj' : j < a + 1 := Nat.lt_succ_of_lt hj
      change (if F i = b then F a else F i) = (if F j = b then F a else F j) at e
      cases Nat.decEq (F i) b with
      | isTrue h₁ =>
        cases Nat.decEq (F j) b with
        | isTrue h₂ => exact hinj i j hi' hj' (h₁.trans h₂.symm)
        | isFalse h₂ =>
          rw [ite_eq_left h₁, ite_eq_right h₂] at e
          exact absurd (hinj a j ha hj' e) (Nat.ne_of_gt hj)
      | isFalse h₁ =>
        cases Nat.decEq (F j) b with
        | isTrue h₂ =>
          rw [ite_eq_right h₁, ite_eq_left h₂] at e
          exact absurd (hinj i a hi' ha e) (Nat.ne_of_lt hi)
        | isFalse h₂ =>
          rw [ite_eq_right h₁, ite_eq_right h₂] at e
          exact hinj i j hi' hj' e
    exact Nat.succ_le_succ (le_of_inj_nat a b G hG_lt hG_inj)

/-- Pigeonhole: an injective map `Seg a → Seg b` forces `a ≤ b`. -/
theorem le_of_embeds_seg {a b : Nat} (h : Embeds (Seg a) (Seg b)) : a ≤ b :=
  let ⟨f, hf⟩ := h
  le_of_inj_nat a b (fun i => if hi : i < a then (f ⟨i, hi⟩).val else 0)
    (fun i hi => by rw [dite_eq_left hi]; exact (f ⟨i, hi⟩).property)
    (fun i j hi hj e => by
      rw [dite_eq_left hi, dite_eq_left hj] at e
      exact congrArg Subtype.val (hf ⟨i, hi⟩ ⟨j, hj⟩ (Subtype.ext e)))

/-- Embedding of segments is `≤`. -/
theorem embeds_seg_iff (a b : Nat) : Embeds (Seg a) (Seg b) ↔ a ≤ b :=
  ⟨le_of_embeds_seg, fun h =>
    ⟨fun x => ⟨x.val, Nat.lt_of_lt_of_le x.property h⟩,
     fun _ _ e => Subtype.ext (congrArg (fun s : Seg b => s.val) e)⟩⟩

/-- The forward map of an isomorphism is injective. -/
theorem _root_.Potentiality.Iso.toFun_injective {A : Sort u} {B : Sort v} (i : Iso A B) (x y : A)
    (h : i.toFun x = i.toFun y) : x = y :=
  (i.left_inv x).symm.trans ((congrArg i.invFun h).trans (i.left_inv y))

/-- The inverse of an isomorphism. -/
def _root_.Potentiality.Iso.symm {A : Sort u} {B : Sort v} (i : Iso A B) : Iso B A :=
  ⟨i.invFun, i.toFun, i.right_inv, i.left_inv⟩

/-- Isomorphism of segments is equality. -/
theorem nonempty_iso_seg_iff (a b : Nat) : Nonempty (Iso (Seg a) (Seg b)) ↔ a = b :=
  ⟨fun ⟨i⟩ => Nat.le_antisymm (le_of_embeds_seg ⟨i.toFun, i.toFun_injective⟩)
      (le_of_embeds_seg ⟨i.symm.toFun, i.symm.toFun_injective⟩),
   fun e => e ▸ ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- Mutual embedding of segments already gives an isomorphism. -/
theorem nonempty_iso_seg_iff_embeds (a b : Nat) :
    Nonempty (Iso (Seg a) (Seg b)) ↔ Embeds (Seg a) (Seg b) ∧ Embeds (Seg b) (Seg a) :=
  (nonempty_iso_seg_iff a b).trans
    ⟨fun e => ⟨(embeds_seg_iff a b).2 (Nat.le_of_eq e), (embeds_seg_iff b a).2 (Nat.le_of_eq e.symm)⟩,
     fun ⟨h₁, h₂⟩ => Nat.le_antisymm (le_of_embeds_seg h₁) (le_of_embeds_seg h₂)⟩

end Distinction
