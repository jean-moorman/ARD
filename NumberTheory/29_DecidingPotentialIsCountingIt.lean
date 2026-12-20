import NumberTheory.«28_RelatingCoversIsExponentiation»

/-!
# 29 — Deciding potential is counting it

Predicates are compared **pointwise by `↔`** (`PredEqv`): equality of predicates would need
`funext` and `propext`.

* **Decided predicates are counted.** A decided predicate on `X` is a predicate together with a
  decision at every point (`Decided X`). Up to pointwise `↔`, these correspond to the maps
  `X → Bool` (`decidedBool`), and for `X = Seg n` to `Seg (2 ^ n)` (`decidedSeg`); `2 ^ n` is
  the only size for which this holds (`decided_size_unique`).
* **Counting all predicates gives excluded middle.** If the predicates of an inhabited type
  correspond, up to pointwise `↔`, to a type with decidable equality, then every proposition is
  either true or refuted (`em_of_siso_pred`). In particular, for `0 < n` no segment counts the
  predicates of `Seg n` without excluded middle (`em_of_count_pred`), and none counts `Prop`
  itself up to `↔` (`em_of_count_prop`).
* **Decisions, as data.** The same argument produces a decision for every proposition as data
  (`decOfSIsoPred`, `decOfCountPred`); conversely, given a decision for every proposition, the
  predicates of `Seg n` correspond to `Seg (2 ^ n)` (`predCountOfDecidable`). So for `0 < n`,
  counting the predicates of `Seg n` and deciding every proposition are interchangeable as data
  (`decOfSomeCountPred`, `countPredOfDecidable`). The predicates of the empty segment are
  counted outright: they correspond to `Seg 1` (`predCountZero`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v

/-! ## Decisions as Booleans -/

/-- The Boolean read off a decision. -/
def toBool {p : Prop} : Decidable p → Bool
  | isTrue _ => true
  | isFalse _ => false

theorem toBool_of {p : Prop} (d : Decidable p) (h : p) : toBool d = true :=
  match d with
  | isTrue _ => rfl
  | isFalse hn => absurd h hn

theorem toBool_of_not {p : Prop} (d : Decidable p) (h : ¬ p) : toBool d = false :=
  match d with
  | isTrue hp => absurd hp h
  | isFalse _ => rfl

theorem of_toBool {p : Prop} (d : Decidable p) (h : toBool d = true) : p :=
  match d, h with
  | isTrue hp, _ => hp

/-- Equivalent propositions read off the same Boolean. -/
theorem toBool_congr {p q : Prop} (d : Decidable p) (d' : Decidable q) (h : p ↔ q) :
    toBool d = toBool d' :=
  match d with
  | isTrue hp => (toBool_of d' (h.1 hp)).symm
  | isFalse hn => (toBool_of_not d' (fun hq => hn (h.2 hq))).symm

theorem toBool_decEq_true : (v : Bool) → toBool (Bool.decEq v true) = v
  | true => rfl
  | false => rfl

/-! ## Decided predicates -/

/-- Pointwise equivalence of predicates. -/
def PredEqv {X : Sort u} (P Q : X → Prop) : Prop := ∀ x, P x ↔ Q x

/-- `PredEqv P Q` unfolds to `↔` at every point. -/
theorem predEqv_def {X : Sort u} (P Q : X → Prop) : PredEqv P Q = ∀ x, P x ↔ Q x := rfl

theorem predEqv_refl {X : Sort u} (P : X → Prop) : PredEqv P P := fun _ => Iff.rfl

theorem predEqv_trans {X : Sort u} {P Q R : X → Prop} (h₁ : PredEqv P Q) (h₂ : PredEqv Q R) :
    PredEqv P R := fun x => (h₁ x).trans (h₂ x)

/-- A decided predicate on `X`: a predicate together with a decision at every point. -/
def Decided (X : Sort u) := (P : X → Prop) ×' ((x : X) → Decidable (P x))

/-- `Decided X` unfolds to a predicate paired with decisions. -/
theorem decided_def (X : Sort u) :
    Decided X = ((P : X → Prop) ×' ((x : X) → Decidable (P x))) := rfl

/-- Decided predicates compared by their predicates, pointwise by `↔`. -/
def DecidedEqv {X : Sort u} (a b : Decided X) : Prop := PredEqv a.1 b.1

/-- Decided predicates, up to pointwise `↔`, correspond to maps into `Bool`, up to pointwise
agreement. -/
def decidedBool (X : Sort u) : SIso (@DecidedEqv X) (@FunAgree X Bool) :=
  ⟨fun a x => toBool (a.2 x), fun b => ⟨fun x => b x = true, fun x => Bool.decEq (b x) true⟩,
   fun h x => toBool_congr _ _ (h x),
   fun h x => ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩,
   fun a x => ⟨of_toBool (a.2 x), toBool_of (a.2 x)⟩,
   fun b x => toBool_decEq_true (b x)⟩

/-- `Bool` has two points. -/
def boolIsoSeg2 : Iso Bool (Seg 2) where
  toFun
    | false => ⟨0, Nat.zero_lt_succ 1⟩
    | true => ⟨1, Nat.lt_succ_self 1⟩
  invFun
    | ⟨0, _⟩ => false
    | ⟨_ + 1, _⟩ => true
  left_inv
    | false => rfl
    | true => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-- The decided predicates of `Seg n`, up to pointwise `↔`, correspond to `Seg (2 ^ n)`. -/
def decidedSeg (n : Nat) : SIso (@DecidedEqv (Seg n)) (@Eq (Seg (2 ^ n))) :=
  SIso.comp (fun h₁ h₂ => predEqv_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂) (decidedBool (Seg n))
    (SIso.comp (fun h₁ h₂ => funAgree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂)
      (SIso.postcomp (Seg n) boolIsoSeg2) (mapsSeg n 2))

/-- `2 ^ n` is the only size for which the decided predicates of `Seg n` correspond to a
segment. -/
theorem decided_size_unique (n k : Nat) (f : SIso (@DecidedEqv (Seg n)) (@Eq (Seg k))) :
    k = 2 ^ n :=
  (nonempty_iso_seg_iff _ _).1
    ⟨(SIso.comp (fun h₁ h₂ => h₁.trans h₂) (fun h₁ h₂ => h₁.trans h₂) f.symm
      (decidedSeg n)).toIso⟩

/-! ## All predicates: counting them is excluded middle -/

/-- If the predicates of an inhabited type correspond, up to pointwise `↔`, to a type with
decidable equality, then every proposition is decided, as data. -/
def decOfSIsoPred {X : Sort u} {Y : Sort v} (d : DecidableEq Y)
    (f : SIso (@PredEqv X) (@Eq Y)) (x₀ : X) (p : Prop) : Decidable p :=
  match d (f.toFun (fun _ => p)) (f.toFun (fun _ => True)) with
  | isTrue e =>
    isTrue (((f.left_inv (fun _ => p) x₀).symm.trans
      ((f.invFun_resp e x₀).trans (f.left_inv (fun _ => True) x₀))).2 trivial)
  | isFalse ne => isFalse fun hp => ne (f.toFun_resp fun _ => ⟨fun _ => trivial, fun _ => hp⟩)

/-- If the predicates of an inhabited type correspond, up to pointwise `↔`, to a type with
decidable equality, then every proposition is either true or refuted. -/
theorem em_of_siso_pred {X : Sort u} {Y : Sort v} (d : DecidableEq Y)
    (f : SIso (@PredEqv X) (@Eq Y)) (x₀ : X) (p : Prop) : p ∨ ¬ p :=
  match d (f.toFun (fun _ => p)) (f.toFun (fun _ => True)) with
  | isTrue e =>
    Or.inl (((f.left_inv (fun _ => p) x₀).symm.trans
      ((f.invFun_resp e x₀).trans (f.left_inv (fun _ => True) x₀))).2 trivial)
  | isFalse ne => Or.inr fun hp => ne (f.toFun_resp fun _ => ⟨fun _ => trivial, fun _ => hp⟩)

/-- Equality on a segment is decidable. -/
def decEqSeg (k : Nat) : DecidableEq (Seg k) := fun a b =>
  match Nat.decEq a.val b.val with
  | isTrue h => isTrue (Subtype.ext h)
  | isFalse h => isFalse fun e => h (congrArg Subtype.val e)

/-- For `0 < n`, a segment that counts the predicates of `Seg n` up to pointwise `↔` gives
excluded middle. -/
theorem em_of_count_pred {n k : Nat} (hn : 0 < n) (f : SIso (@PredEqv (Seg n)) (@Eq (Seg k)))
    (p : Prop) : p ∨ ¬ p :=
  em_of_siso_pred (decEqSeg k) f ⟨0, hn⟩ p

/-- For `0 < n`, a segment that counts the predicates of `Seg n` up to pointwise `↔` gives a
decision for every proposition, as data. -/
def decOfCountPred {n k : Nat} (hn : 0 < n) (f : SIso (@PredEqv (Seg n)) (@Eq (Seg k))) :
    (p : Prop) → Decidable p :=
  decOfSIsoPred (decEqSeg k) f ⟨0, hn⟩

/-- A segment that counts `Prop` up to `↔` gives excluded middle. -/
theorem em_of_count_prop {k : Nat} (f : SIso Iff (@Eq (Seg k))) (p : Prop) : p ∨ ¬ p :=
  match decEqSeg k (f.toFun p) (f.toFun True) with
  | isTrue e =>
    Or.inl (((f.left_inv p).symm.trans ((f.invFun_resp e).trans (f.left_inv True))).2 trivial)
  | isFalse ne => Or.inr fun hp => ne (f.toFun_resp ⟨fun _ => trivial, fun _ => hp⟩)

/-- Given a decision for every proposition, the predicates of `Seg n`, up to pointwise `↔`,
correspond to `Seg (2 ^ n)`. -/
def predCountOfDecidable (dec : (p : Prop) → Decidable p) (n : Nat) :
    SIso (@PredEqv (Seg n)) (@Eq (Seg (2 ^ n))) :=
  SIso.comp (fun h₁ h₂ => predEqv_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂)
    (⟨fun P => ⟨P, fun x => dec (P x)⟩, fun a => a.1, fun h => h, fun h => h,
      fun P => predEqv_refl P, fun a => predEqv_refl a.1⟩ :
      SIso (@PredEqv (Seg n)) (@DecidedEqv (Seg n)))
    (decidedSeg n)

/-- For `0 < n`, counting the predicates of `Seg n` by some segment and deciding every
proposition are interchangeable, both as data: a count gives decisions (`decOfCountPred`), and
decisions give the count `Seg (2 ^ n)` (`predCountOfDecidable`). -/
def countPredOfDecidable (n : Nat) (dec : (p : Prop) → Decidable p) :
    (k : Nat) ×' SIso (@PredEqv (Seg n)) (@Eq (Seg k)) :=
  ⟨2 ^ n, predCountOfDecidable dec n⟩

/-- The other direction, packaged the same way. -/
def decOfSomeCountPred {n : Nat} (hn : 0 < n) :
    ((k : Nat) ×' SIso (@PredEqv (Seg n)) (@Eq (Seg k))) → ((p : Prop) → Decidable p) :=
  fun ⟨_, f⟩ => decOfCountPred hn f

/-- The predicates of the empty segment are counted outright: up to pointwise `↔`, they
correspond to `Seg 1`. -/
def predCountZero : SIso (@PredEqv (Seg 0)) (@Eq (Seg 1)) :=
  ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, (fun _ _ => True), fun _ => rfl,
   (fun _ x => (seg_zero_imp_false x).elim), (fun _ x => (seg_zero_imp_false x).elim),
   fun (b : Seg 1) =>
     Subtype.ext (Nat.le_antisymm (Nat.zero_le _) (Nat.le_of_lt_succ b.property))⟩

end NumberTheory
