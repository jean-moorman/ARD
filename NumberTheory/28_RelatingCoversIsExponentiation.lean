import NumberTheory.«27_TheDoubledRegisterHasExactlyTwoScalarMediations»

/-!
# 28 — Relating covers is exponentiation

Maps are compared **pointwise** (`FunAgree`): equality of maps would need `funext`.

* **Out of `Empty`.** The maps `Empty → Y`, up to pointwise agreement, correspond to `Seg 1`
  (`mapsEmpty`). For `Y = Empty` this is the first reduction counted: `Seg (0 ^ 0)`
  (`mapsEmptyEmpty`).
* **Out of a carry.** A map `carry X → Y` amounts to a map `X → Y` and where the adjoined point
  goes (`mapsCarry`).
* **The count.** The maps `Seg m → Seg n`, up to pointwise agreement, correspond to
  `Seg (n ^ m)` (`mapsSeg`), and `n ^ m` is the only size for which this holds
  (`maps_size_unique`). Two such map types correspond iff their powers are equal
  (`nonempty_siso_maps_iff`).
* **The binary.** Every `Code` (types built from `Empty` by `→`), up to extensional equality,
  corresponds to `Seg (codeCard c)`, where `codeCard c` is `1` or `0` as its value is `true` or
  `false` (`codeCount`), and `codeCard (arrow a b) = codeCard b ^ codeCard a`
  (`codeCard_arrow`): Boolean implication is exponentiation on `{0, 1}`.

With 16 and 17: `⊕`, `×` and `→` on segments are `+`, `·` and `^`. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v w x

/-! ## Maps up to pointwise agreement -/

/-- Pointwise agreement of maps. -/
def FunAgree {X : Sort u} {Y : Sort v} (f g : X → Y) : Prop := ∀ x, f x = g x

/-- `FunAgree f g` unfolds to agreement at every input. -/
theorem funAgree_def {X : Sort u} {Y : Sort v} (f g : X → Y) :
    FunAgree f g = ∀ x, f x = g x := rfl

theorem funAgree_trans {X : Sort u} {Y : Sort v} {f g h : X → Y} (h₁ : FunAgree f g)
    (h₂ : FunAgree g h) : FunAgree f h := fun x => (h₁ x).trans (h₂ x)

/-- Precomposing with an isomorphism of sources. -/
def SIso.precomp {X : Sort u} {X' : Sort v} (Y : Sort w) (i : Iso X X') :
    SIso (@FunAgree X' Y) (@FunAgree X Y) :=
  ⟨fun f x => f (i.toFun x), fun g x' => g (i.invFun x'),
   fun h x => h (i.toFun x), fun h x' => h (i.invFun x'),
   fun f x' => congrArg f (i.right_inv x'), fun g x => congrArg g (i.left_inv x)⟩

/-- Postcomposing with an isomorphism of targets. -/
def SIso.postcomp (X : Sort u) {Y : Sort v} {Y' : Sort w} (j : Iso Y Y') :
    SIso (@FunAgree X Y) (@FunAgree X Y') :=
  ⟨fun f x => j.toFun (f x), fun g x => j.invFun (g x),
   fun h x => congrArg j.toFun (h x), fun h x => congrArg j.invFun (h x),
   fun f x => j.left_inv (f x), fun g x => j.right_inv (g x)⟩

/-- Pairing on the right with a fixed type. -/
def SIso.pairRight {A : Sort u} {B : Sort v} {RA : A → A → Prop} {RB : B → B → Prop}
    (Z : Sort w) (f : SIso RA RB) : SIso (PairRel RA (@Eq Z)) (PairRel RB (@Eq Z)) :=
  ⟨fun p => ⟨f.toFun p.1, p.2⟩, fun q => ⟨f.invFun q.1, q.2⟩,
   fun ⟨h₁, h₂⟩ => ⟨f.toFun_resp h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨f.invFun_resp h₁, h₂⟩,
   fun p => ⟨f.left_inv p.1, rfl⟩, fun q => ⟨f.right_inv q.1, rfl⟩⟩

/-! ## Out of `Empty` and out of a carry -/

/-- The maps out of `Empty`, up to pointwise agreement, correspond to `Seg 1`. -/
def mapsEmpty (Y : Sort v) : SIso (@FunAgree Empty Y) (@Eq (Seg 1)) :=
  ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, (fun _ e => nomatch e), fun _ => rfl,
   (fun _ e => nomatch e), (fun _ e => nomatch e),
   fun (b : Seg 1) =>
     Subtype.ext (Nat.le_antisymm (Nat.zero_le _) (Nat.le_of_lt_succ b.property))⟩

/-- The first reduction counted: the maps `Empty → Empty`, up to pointwise agreement,
correspond to `Seg (0 ^ 0)`. -/
def mapsEmptyEmpty : SIso (@FunAgree Empty Empty) (@Eq (Seg (0 ^ 0))) := mapsEmpty Empty

/-- Extend a map `X → Y` to `carry X`, sending the adjoined point to `y`. -/
def extendAt {X : Type u} {Y : Sort v} (g : X → Y) (y : Y) : carry X → Y
  | .inl x => g x
  | .inr () => y

/-- A map out of `carry X` amounts to a map out of `X` and where the adjoined point goes. -/
def mapsCarry (X : Type u) (Y : Sort v) :
    SIso (@FunAgree (carry X) Y) (PairRel (@FunAgree X Y) (@Eq Y)) :=
  ⟨fun f => ⟨fun x => f (.inl x), f (.inr ())⟩, fun p => extendAt p.1 p.2,
   fun h => ⟨fun x => h (.inl x), h (.inr ())⟩,
   fun ⟨h₁, h₂⟩ z => match z with
     | .inl x => h₁ x
     | .inr () => h₂,
   fun _ z => match z with
     | .inl _ => rfl
     | .inr () => rfl,
   fun _ => ⟨fun _ => rfl, rfl⟩⟩

/-! ## The count -/

/-- The maps `count m → Seg n`, up to pointwise agreement, correspond to `Seg (n ^ m)`. -/
def mapsCount (n : Nat) : (m : Nat) → SIso (@FunAgree (count m) (Seg n)) (@Eq (Seg (n ^ m)))
  | 0 => mapsEmpty (Seg n)
  | m + 1 =>
    SIso.comp (fun h₁ h₂ => funAgree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂)
      (mapsCarry (count m) (Seg n))
      (SIso.comp
        (fun h₁ h₂ => ⟨funAgree_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩)
        (fun h₁ h₂ => h₁.trans h₂)
        (SIso.pairRight (Seg n) (mapsCount n m))
        (SIso.ofIsoPair (segMulIso (n ^ m) n).symm))

/-- The maps `Seg m → Seg n`, up to pointwise agreement, correspond to `Seg (n ^ m)`. -/
def mapsSeg (m n : Nat) : SIso (@FunAgree (Seg m) (Seg n)) (@Eq (Seg (n ^ m))) :=
  SIso.comp (fun h₁ h₂ => funAgree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂)
    (SIso.precomp (Seg n) (countIsoSeg m)) (mapsCount n m)

/-- `n ^ m` is the only size for which the maps `Seg m → Seg n` correspond to a segment. -/
theorem maps_size_unique (m n k : Nat) (f : SIso (@FunAgree (Seg m) (Seg n)) (@Eq (Seg k))) :
    k = n ^ m :=
  (nonempty_iso_seg_iff _ _).1
    ⟨(SIso.comp (fun h₁ h₂ => h₁.trans h₂) (fun h₁ h₂ => h₁.trans h₂) f.symm (mapsSeg m n)).toIso⟩

/-- Two map types between segments correspond, up to pointwise agreement, iff their powers are
equal. -/
theorem nonempty_siso_maps_iff (a b c d : Nat) :
    Nonempty (SIso (@FunAgree (Seg a) (Seg b)) (@FunAgree (Seg c) (Seg d))) ↔ b ^ a = d ^ c :=
  ⟨fun ⟨f⟩ => (maps_size_unique a b _
      (SIso.comp (fun h₁ h₂ => funAgree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂) f
        (mapsSeg c d))).symm,
   fun e =>
    ((nonempty_iso_seg_iff _ _).2 e).elim fun j =>
      ⟨SIso.comp (fun h₁ h₂ => funAgree_trans h₁ h₂) (fun h₁ h₂ => funAgree_trans h₁ h₂)
        (SIso.comp (fun h₁ h₂ => funAgree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂)
          (mapsSeg a b) (SIso.ofIso j))
        (mapsSeg c d).symm⟩⟩

/-! ## The binary: Boolean implication is exponentiation on `{0, 1}` -/

/-- `false` is `0`, `true` is `1`. -/
def bit : Bool → Nat
  | false => 0
  | true => 1

open Distinction.Code

/-- The size of the type a code denotes: `1` if its value is `true`, `0` if `false`. -/
def codeCard (c : Code) : Nat := bit c.value

/-- `codeCard c` unfolds to the bit of its value. -/
theorem codeCard_def (c : Code) : codeCard c = bit c.value := rfl

/-- Implication is exponentiation: `codeCard (arrow a b) = codeCard b ^ codeCard a`. -/
theorem codeCard_arrow (a b : Code) : codeCard (arrow a b) = codeCard b ^ codeCard a := by
  show bit (!a.value || b.value) = bit b.value ^ bit a.value
  cases a.value <;> cases b.value <;> rfl

/-- A code of value `true`, up to extensional equality, corresponds to `Seg 1`. -/
def codeCountOfTrue {c : Code} (h : c.value = true) : SIso (ExtEq c) (@Eq (Seg 1)) :=
  ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => toEval h, fun _ => rfl,
   fun _ => eval_extEq c _ _, fun _ => eval_extEq c _ _,
   fun (b : Seg 1) =>
     Subtype.ext (Nat.le_antisymm (Nat.zero_le _) (Nat.le_of_lt_succ b.property))⟩

/-- A code of value `false`, up to extensional equality, corresponds to `Seg 0`. -/
def codeCountOfFalse {c : Code} (h : c.value = false) : SIso (ExtEq c) (@Eq (Seg 0)) :=
  ⟨fun x => (eval_imp_false h x).elim, fun b => (seg_zero_imp_false b).elim,
   fun {x} _ => (eval_imp_false h x).elim, fun {b} _ => (seg_zero_imp_false b).elim,
   fun x => (eval_imp_false h x).elim, fun b => (seg_zero_imp_false b).elim⟩

/-- Every code, up to extensional equality, corresponds to `Seg (codeCard c)`. -/
def codeCountAt (c : Code) : (v : Bool) → c.value = v → SIso (ExtEq c) (@Eq (Seg (bit v)))
  | true, h => codeCountOfTrue h
  | false, h => codeCountOfFalse h

/-- Every code, up to extensional equality, corresponds to `Seg (codeCard c)`. -/
def codeCount (c : Code) : SIso (ExtEq c) (@Eq (Seg (codeCard c))) := codeCountAt c c.value rfl

end NumberTheory
