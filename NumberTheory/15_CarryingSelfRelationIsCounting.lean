import NumberTheory.«14_TheCarryFromEmptinessReachesTheNumbers»

/-!
# 15 — Carrying self-relation is counting

* `carry X := X ⊕ Unit` adjoins one point to `X`. The granular coupling `carry X → Unit` has a
  section, the adjoined point (`carry_coupling_section`). The section and the passage
  `X → carry X` are both faithful (`carry_section_injective`, `carry_passage_injective`), and
  the adjoined point is new (`carry_passage_ne_section`).
* `Nat` is a fixed point of the carry: `Nat ≅ carry Nat` (`natIsoCarry`); every natural is
  either the adjoined point (`0`) or the carry of another natural. It is the initial one: for
  every `A` with `a : carry A → A`, `foldCarry a : Nat → A` commutes with the carry
  (`foldCarry_hom`), and every map that commutes with the carry agrees with it pointwise
  (`foldCarry_unique`). Nothing before this point uses `Nat`.
* `count n` is the fold of the carry on types that starts from `Empty`: `count 0 = Empty` and
  `count (n + 1) = carry (count n)`, both by `rfl` (`count_zero`, `count_succ`).
* `Seg n` is `Potential (· < n)`, the naturals below `n`. An injective map `Seg a → Seg b` exists
  iff `a ≤ b` (`embeds_seg_iff`; the forward direction is the pigeonhole principle,
  `le_of_embeds_seg`), and `Seg a ≅ Seg b` iff `a = b` (`nonempty_iso_seg_iff`).
* `count n ≅ Seg n` (`countIsoSeg`), and `count m ≅ count n` iff `m = n`
  (`nonempty_iso_count_iff`). Carrying once more is one more: `Seg (n + 1) ≅ carry (Seg n)`
  (`segSuccIso`).

* `Nat` is an initial carry-algebra in the sense of 14 (`natInitialCarry`). Counting lands in the
  canonical numbers of 14 and is a bijection onto them, as a proposition (`countC_injective`,
  `countC_surjective`). The inverse as data, reading off the count (`CountOf`), is exactly an
  initial carry-algebra structure on `Canon` (`countOf_of_initialCarry`,
  `initialCarry_of_countOf`); unique choice supplies it (`countOf_of_uniqueChoice`), and with it
  `Nat ≅ Canon` (`natIsoCanon`).

The pigeonhole principle is proved directly: core's `div`/`mod` and some order lemmas carry
axioms, and none are needed here. No axioms.
-/

namespace NumberTheory

open Potentiality

universe u v

/-! ## The carry -/

/-- Adjoin one point. -/
abbrev carry (X : Type u) : Type u := X ⊕ Unit

/-- The granular coupling `carry X → Unit`. -/
def coupling (X : Type u) : carry X → Unit := fun _ => ()

/-- The adjoined point: a section of the coupling. -/
def carrySection (X : Type u) : Unit → carry X := Sum.inr

/-- The passage of content into the carry. -/
def passage (X : Type u) : X → carry X := Sum.inl

/-- The adjoined point is a section of the granular coupling. -/
theorem carry_coupling_section (X : Type u) (t : Unit) :
    coupling X (carrySection X t) = t := rfl

/-- The section is faithful. -/
theorem carry_section_injective (X : Type u) (s t : Unit)
    (_ : carrySection X s = carrySection X t) : s = t := rfl

/-- The passage is faithful. -/
theorem carry_passage_injective (X : Type u) (x y : X) (h : passage X x = passage X y) :
    x = y :=
  Sum.inl.inj h

/-- The adjoined point is new: no content passes to it. -/
theorem carry_passage_ne_section (X : Type u) (x : X) (t : Unit) :
    passage X x ≠ carrySection X t :=
  fun h => inl_ne_inr h

/-! ## `Nat` is the initial fixed point of the carry -/

/-- `Nat` is a fixed point of the carry. -/
def natIsoCarry : Iso Nat (carry Nat) :=
  ⟨fun | 0 => .inr () | n + 1 => .inl n,
   fun | .inl n => n + 1 | .inr () => 0,
   fun | 0 => rfl | _ + 1 => rfl,
   fun | .inl _ => rfl | .inr () => rfl⟩

/-- The carry acts on maps. -/
def carryMap {X : Type u} {Y : Type v} (h : X → Y) : carry X → carry Y
  | .inl x => .inl (h x)
  | .inr t => .inr t

/-- The map out of `Nat` determined by a carry-structure `a : carry A → A`. -/
def foldCarry {A : Type u} (a : carry A → A) : Nat → A
  | 0 => a (.inr ())
  | n + 1 => a (.inl (foldCarry a n))

/-- `foldCarry a` commutes with the carry. -/
theorem foldCarry_hom {A : Type u} (a : carry A → A) :
    ∀ c : carry Nat, foldCarry a (natIsoCarry.invFun c) = a (carryMap (foldCarry a) c)
  | .inl _ => rfl
  | .inr () => rfl

/-- Every map that commutes with the carry agrees with `foldCarry a` pointwise. -/
theorem foldCarry_unique {A : Type u} (a : carry A → A) (h : Nat → A)
    (hh : ∀ c : carry Nat, h (natIsoCarry.invFun c) = a (carryMap h c)) :
    ∀ n, h n = foldCarry a n
  | 0 => hh (.inr ())
  | n + 1 => (hh (.inl n)).trans (congrArg (fun x => a (.inl x)) (foldCarry_unique a h hh n))

/-! ## Counting: the fold of the carry on types -/

/-- The carry on types, starting from `Empty`. -/
def carryType : carry Type → Type
  | .inl X => carry X
  | .inr _ => Empty

/-- Carry `n` times, starting from `Empty`: the fold of `carryType`. -/
def count (n : Nat) : Type := foldCarry carryType n

/-- Carrying no times gives `Empty`. -/
theorem count_zero : count 0 = Empty := rfl

/-- Carrying once more is the carry of the count. -/
theorem count_succ (n : Nat) : count (n + 1) = carry (count n) := rfl

end NumberTheory

/-! ## Segments of `Nat` compared by maps -/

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

/-! ## Counts are segments -/

namespace NumberTheory

open Potentiality Distinction

/-- `Seg 0` is empty. -/
theorem seg_zero_imp_false : Seg 0 → False := fun x => Nat.not_lt_zero _ x.property

/-- Carrying once more is one more. -/
def segSuccIso (n : Nat) : Iso (Seg (n + 1)) (carry (Seg n)) where
  toFun x := if h : x.val < n then .inl ⟨x.val, h⟩ else .inr ()
  invFun
    | .inl y => ⟨y.val, Nat.lt_succ_of_lt y.property⟩
    | .inr _ => ⟨n, Nat.lt_succ_self n⟩
  left_inv x := by
    cases Nat.lt_or_ge x.val n with
    | inl h => rw [dite_eq_left h]
    | inr h =>
      rw [dite_eq_right (Nat.not_lt_of_le h)]
      exact Subtype.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.property) h).symm
  right_inv
    | .inl y => by
      show (if h : y.val < n then (Sum.inl (⟨y.val, h⟩ : Seg n) : carry (Seg n))
        else Sum.inr ()) = Sum.inl y
      rw [dite_eq_left y.property]
    | .inr () => by
      show (if h : n < n then (Sum.inl (⟨n, h⟩ : Seg n) : carry (Seg n))
        else Sum.inr ()) = Sum.inr ()
      rw [dite_eq_right (Nat.lt_irrefl n)]

/-- Counting by carrying gives the segments. -/
def countIsoSeg : (n : Nat) → Iso (count n) (Seg n)
  | 0 => Iso.ofEmpty (fun e => nomatch e) seg_zero_imp_false
  | n + 1 => (Iso.sumCongr (countIsoSeg n) (Iso.refl Unit)).trans (segSuccIso n).symm

/-- Two counts are isomorphic iff they carried the same number of times. -/
theorem nonempty_iso_count_iff (m n : Nat) : Nonempty (Iso (count m) (count n)) ↔ m = n :=
  ⟨fun ⟨i⟩ => (nonempty_iso_seg_iff m n).1
      ⟨((countIsoSeg m).symm.trans i).trans (countIsoSeg n)⟩,
   fun e => e ▸ ⟨Iso.refl _⟩⟩

/-! ## `Nat` and the canonical numbers (14)

`Nat` is an initial carry-algebra (`natInitialCarry`), so by the uniqueness of initial algebras
(14) it is, up to isomorphism, the initial carry-algebra in `Type`. Counting lands in the canonical numbers of 14 and
is a bijection onto them as a proposition (`countC_injective`, `countC_surjective`), with no
further hypothesis. The inverse as data is one function, reading off the count of a canonical
type (`CountOf`); it is exactly what an initial carry-algebra structure on `Canon` provides
(`countOf_of_initialCarry`, `initialCarry_of_countOf`), and unique choice provides it
(`countOf_of_uniqueChoice`).
-/

universe w

/-- `carryMap` agrees with module 14's `carryMapT`. -/
theorem carryMap_eq_carryMapT {X : Type u} {Y : Type v} (h : X → Y) :
    ∀ c, carryMap h c = carryMapT h c
  | .inl _ => rfl
  | .inr _ => rfl

/-- `Nat`, with `0` and `· + 1`, is an initial carry-algebra. -/
def natInitialCarry : InitialCarry.{0, w} Nat where
  alg := natIsoCarry.invFun
  fold := fun b => foldCarry b
  fold_hom := fun b c => (foldCarry_hom b c).trans (congrArg b (carryMap_eq_carryMapT _ c))
  fold_unique := fun b h hh =>
    foldCarry_unique b h fun c => (hh c).trans (congrArg b (carryMap_eq_carryMapT h c).symm)

/-- Every count is canonical. -/
theorem isCanon_count : ∀ n, IsCanon (count n)
  | 0 => isCanon_empty
  | n + 1 => isCanon_carry (isCanon_count n)

/-- Counting, into the canonical numbers. -/
def countC (n : Nat) : Canon := ⟨count n, isCanon_count n⟩

/-- `countC` is the fold of `Nat` into `Canon`. -/
theorem countC_eq_foldCarry : ∀ n, countC n = foldCarry Canon.alg n
  | 0 => rfl
  | n + 1 => congrArg Canon.succ (countC_eq_foldCarry n)

/-- Different naturals count different canonical numbers. -/
theorem countC_injective {m n : Nat} (h : countC m = countC n) : m = n :=
  (nonempty_iso_count_iff m n).1 ⟨isoOfEq (congrArg Subtype.val h)⟩

/-- Every canonical number is a count. -/
theorem countC_surjective (c : Canon) : ∃ n, countC n = c :=
  Canon.induction (fun c => ∃ n, countC n = c) ⟨0, rfl⟩
    (fun _ ⟨n, e⟩ => ⟨n + 1, congrArg Canon.succ e⟩) c

/-- Reading off the count of a canonical number, as data. -/
def CountOf : Type 1 := (c : Canon) → {n : Nat // countC n = c}

/-- `CountOf` unfolds to its defining type. -/
theorem countOf_def : CountOf = ((c : Canon) → {n : Nat // countC n = c}) := rfl

/-- Unique choice reads off the count. -/
def countOf_of_uniqueChoice (uc : UniqueChoice.{0}) : CountOf := fun c =>
  uc (fun n => countC n = c) ((countC_surjective c).elim fun n e =>
    ⟨n, e, fun _ e' => countC_injective (e'.trans e.symm)⟩)

/-- Given the counts as data, `Nat` and the canonical numbers are isomorphic. -/
def natIsoCanon (r : CountOf) : Iso Nat Canon :=
  ⟨countC, fun c => (r c).1, fun n => countC_injective (r (countC n)).2, fun c => (r c).2⟩

/-- An initial carry-algebra structure on `Canon` extending zero and the successor reads off the
count. -/
def countOf_of_initialCarry (I : InitialCarry.{1, 0} Canon) (hI : ∀ c, I.alg c = Canon.alg c) :
    CountOf := fun c =>
  ⟨I.fold natIsoCarry.invFun c,
   Canon.induction (fun c => countC (I.fold natIsoCarry.invFun c) = c)
     (by
       have e : I.fold natIsoCarry.invFun Canon.zero = 0 :=
         (congrArg (I.fold natIsoCarry.invFun) (hI (Sum.inr ()))).symm.trans
           (I.fold_hom natIsoCarry.invFun (Sum.inr ()))
       rw [e]; rfl)
     (fun d ih => by
       have e : I.fold natIsoCarry.invFun (Canon.succ d) = I.fold natIsoCarry.invFun d + 1 :=
         (congrArg (I.fold natIsoCarry.invFun) (hI (Sum.inl d))).symm.trans
           (I.fold_hom natIsoCarry.invFun (Sum.inl d))
       rw [e]; exact congrArg Canon.succ ih)
     c⟩

/-- The count of zero is `0`, and of a successor one more. -/
theorem countOf_zero (r : CountOf) : (r Canon.zero).1 = 0 :=
  countC_injective (r Canon.zero).2

theorem countOf_succ (r : CountOf) (c : Canon) : (r (Canon.succ c)).1 = (r c).1 + 1 :=
  countC_injective ((r (Canon.succ c)).2.trans (congrArg Canon.succ (r c).2).symm)

/-- Folding the count commutes with the carry. -/
theorem foldCarry_countOf_hom (r : CountOf) {B : Type w} (b : carry B → B) :
    ∀ c, foldCarry b (r (Canon.alg c)).1 = b (carryMapT (fun c => foldCarry b (r c).1) c)
  | .inl d => by
    show foldCarry b (r (Canon.succ d)).1 = b (.inl (foldCarry b (r d).1))
    rw [countOf_succ]; rfl
  | .inr () => by
    show foldCarry b (r Canon.zero).1 = b (.inr ())
    rw [countOf_zero]; rfl

/-- The counts as data make `Canon` an initial carry-algebra, for folds into every universe. -/
def initialCarry_of_countOf (r : CountOf) : InitialCarry.{1, w} Canon where
  alg := Canon.alg
  fold := fun b c => foldCarry b (r c).1
  fold_hom := foldCarry_countOf_hom r
  fold_unique := fun b h hh =>
    Canon.hom_unique b h (fun c => foldCarry b (r c).1) hh (foldCarry_countOf_hom r b)

theorem initialCarry_of_countOf_alg (r : CountOf) :
    (initialCarry_of_countOf.{w} r).alg = Canon.alg := rfl

end NumberTheory
