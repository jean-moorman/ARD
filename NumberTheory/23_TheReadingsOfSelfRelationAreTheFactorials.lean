import NumberTheory.«22_TheIndecomposableSelfCoversOfSelfRelationAreThePrimes»

/-!
# 23 — The readings of self-relation are the factorials

Self-isomorphisms are compared **pointwise** (`Agree`): equality of isomorphisms would need
`funext`. `SIso RA RB` is an isomorphism between types carrying the relations `RA` and `RB`.

* **Adjoining a point.** A self-isomorphism of `carry X` amounts to where the adjoined point goes
  and a self-isomorphism of `X` (`autCarry`): removing the adjoined point closes the gap
  (`removePt`), and extending then swapping it back recovers the original (`extendSwap`).
* **The count.** The self-isomorphisms of `count n` (15), and of `Seg n`, up to pointwise
  agreement, correspond exactly to `Seg (fact n)` (`autCount`, `autSeg`), and `fact n` is the
  only size for which this holds (`aut_size_unique`).

No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

universe u v w

/-! ## Isomorphisms up to a relation -/

/-- Pointwise agreement of self-isomorphisms. -/
def Agree {X : Sort u} (σ τ : Iso X X) : Prop := ∀ x, σ.toFun x = τ.toFun x

/-- `Agree σ τ` unfolds to agreement at every point. -/
theorem agree_def {X : Sort u} (σ τ : Iso X X) : Agree σ τ = ∀ x, σ.toFun x = τ.toFun x := rfl

theorem agree_refl {X : Sort u} (σ : Iso X X) : Agree σ σ := fun _ => rfl
theorem agree_trans {X : Sort u} {σ τ ρ : Iso X X} (h₁ : Agree σ τ) (h₂ : Agree τ ρ) :
    Agree σ ρ := fun x => (h₁ x).trans (h₂ x)

/-- Pairs compared componentwise. -/
def PairRel {A : Sort u} {B : Sort v} (RA : A → A → Prop) (RB : B → B → Prop)
    (p q : A ×' B) : Prop := RA p.1 q.1 ∧ RB p.2 q.2

/-- An isomorphism between types carrying relations: both maps respect the relations, and the
round trips are related to the identity. -/
structure SIso {A : Sort u} {B : Sort v} (RA : A → A → Prop) (RB : B → B → Prop) where
  toFun : A → B
  invFun : B → A
  toFun_resp : ∀ {a a'}, RA a a' → RB (toFun a) (toFun a')
  invFun_resp : ∀ {b b'}, RB b b' → RA (invFun b) (invFun b')
  left_inv : ∀ a, RA (invFun (toFun a)) a
  right_inv : ∀ b, RB (toFun (invFun b)) b

/-- Composition, given transitivity at the ends. -/
def SIso.comp {A : Sort u} {B : Sort v} {C : Sort w} {RA : A → A → Prop} {RB : B → B → Prop}
    {RC : C → C → Prop} (tA : ∀ {x y z}, RA x y → RA y z → RA x z)
    (tC : ∀ {x y z}, RC x y → RC y z → RC x z) (f : SIso RA RB) (g : SIso RB RC) : SIso RA RC :=
  ⟨fun a => g.toFun (f.toFun a), fun c => f.invFun (g.invFun c),
   fun h => g.toFun_resp (f.toFun_resp h), fun h => f.invFun_resp (g.invFun_resp h),
   fun a => tA (f.invFun_resp (g.left_inv (f.toFun a))) (f.left_inv a),
   fun c => tC (g.toFun_resp (f.right_inv (g.invFun c))) (g.right_inv c)⟩

/-- Inverse. -/
def SIso.symm {A : Sort u} {B : Sort v} {RA : A → A → Prop} {RB : B → B → Prop}
    (f : SIso RA RB) : SIso RB RA :=
  ⟨f.invFun, f.toFun, f.invFun_resp, f.toFun_resp, f.right_inv, f.left_inv⟩

/-- An isomorphism of types is an isomorphism for equality. -/
def SIso.ofIso {A : Sort u} {B : Sort v} (i : Iso A B) : SIso (@Eq A) (@Eq B) :=
  ⟨i.toFun, i.invFun, fun h => congrArg _ h, fun h => congrArg _ h, i.left_inv, i.right_inv⟩

/-- An isomorphism for equality is an isomorphism of types. -/
def SIso.toIso {A : Sort u} {B : Sort v} (f : SIso (@Eq A) (@Eq B)) : Iso A B :=
  ⟨f.toFun, f.invFun, f.left_inv, f.right_inv⟩

theorem pprod_eq {A : Sort u} {B : Sort v} : ∀ {p q : A ×' B}, p.1 = q.1 → p.2 = q.2 → p = q
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- A product isomorphism for componentwise equality. -/
def SIso.ofIsoPair {A : Type u} {Z : Type v} {B : Sort w} (i : Iso (Z × A) B) :
    SIso (PairRel (@Eq Z) (@Eq A)) (@Eq B) :=
  ⟨fun p => i.toFun (p.1, p.2), fun b => ⟨(i.invFun b).1, (i.invFun b).2⟩,
   fun ⟨h₁, h₂⟩ => by rw [h₁, h₂],
   fun h => by subst h; exact ⟨rfl, rfl⟩,
   fun p => ⟨congrArg Prod.fst (i.left_inv (p.1, p.2)), congrArg Prod.snd (i.left_inv (p.1, p.2))⟩,
   fun b => (congrArg i.toFun (rfl : ((i.invFun b).1, (i.invFun b).2) = i.invFun b)).trans
     (i.right_inv b)⟩

/-- Pairing with a fixed type. -/
def SIso.pairLeft {A : Sort u} {B : Sort v} {RA : A → A → Prop} {RB : B → B → Prop} (Z : Sort w)
    (f : SIso RA RB) : SIso (PairRel (@Eq Z) RA) (PairRel (@Eq Z) RB) :=
  ⟨fun p => ⟨p.1, f.toFun p.2⟩, fun q => ⟨q.1, f.invFun q.2⟩,
   fun ⟨h₁, h₂⟩ => ⟨h₁, f.toFun_resp h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, f.invFun_resp h₂⟩,
   fun p => ⟨rfl, f.left_inv p.2⟩, fun q => ⟨rfl, f.right_inv q.2⟩⟩

/-! ## Self-isomorphisms of `carry X` -/

section Carry

variable {X : Type u}

/-- The image of `x` after removing the adjoined point: `v` is where `inl x` goes, `a` where the
adjoined point goes. -/
def pickV (v a : carry X) (x : X) : X :=
  match v with
  | .inl y => y
  | .inr () =>
    match a with
    | .inl y0 => y0
    | .inr () => x

/-- Remove the adjoined point from a map of `carry X`. -/
def pick (f : carry X → carry X) (x : X) : X := pickV (f (.inl x)) (f (.inr ())) x

theorem pickV_inl (y : X) (a : carry X) (x : X) : pickV (.inl y) a x = y := rfl
theorem pickV_inr_inl (y0 x : X) : pickV (.inr ()) (.inl y0) x = y0 := rfl

/-- If `g` undoes `f`, then `pick g` undoes `pick f`. -/
theorem pick_left (f g : carry X → carry X) (hgf : ∀ a, g (f a) = a) (x : X) :
    pick g (pick f x) = x := by
  show pickV (g (.inl (pickV (f (.inl x)) (f (.inr ())) x)))
    (g (.inr ())) (pickV (f (.inl x)) (f (.inr ())) x) = x
  have hx := hgf (.inl x)
  have hp := hgf (.inr ())
  cases h₁ : f (.inl x) with
  | inl y =>
    rw [h₁] at hx
    rw [pickV_inl, hx, pickV_inl]
  | inr t =>
    cases t
    rw [h₁] at hx
    cases h₂ : f (.inr ()) with
    | inl y0 =>
      rw [h₂] at hp
      rw [pickV_inr_inl, hp, hx, pickV_inr_inl]
    | inr t' =>
      cases t'
      exact absurd (hx.symm.trans ((congrArg g h₂.symm).trans hp)) (fun e => nomatch e)

/-- Remove the adjoined point from a self-isomorphism of `carry X`. -/
def removePt (σ : Iso (carry X) (carry X)) : Iso X X :=
  ⟨pick σ.toFun, pick σ.invFun, pick_left σ.toFun σ.invFun σ.left_inv,
   pick_left σ.invFun σ.toFun σ.right_inv⟩

variable (d : DecidableEq X)

/-- Extend `v` and swap it with the adjoined point if it is `a`. -/
def decStep : carry X → X → carry X
  | .inr (), v => .inl v
  | .inl y0, v => @ite _ (v = y0) (d v y0) (.inr ()) (.inl v)

theorem decStep_inr (v : X) : decStep d (.inr ()) v = .inl v := rfl

theorem decStep_eq (y0 v : X) (h : v = y0) : decStep d (.inl y0) v = .inr () :=
  show @ite (carry X) (v = y0) (d v y0) (Sum.inr ()) (Sum.inl v) = Sum.inr () from ite_eq_left h

theorem decStep_ne (y0 v : X) (h : v ≠ y0) : decStep d (.inl y0) v = .inl v :=
  show @ite (carry X) (v = y0) (d v y0) (Sum.inr ()) (Sum.inl v) = Sum.inl v from ite_eq_right h

/-- Extend `f` to `carry X`, sending the adjoined point to `a`. -/
def decFun (a : carry X) (f : X → X) : carry X → carry X
  | .inr () => a
  | .inl x => decStep d a (f x)

def decInvStep : carry X → X → X → carry X
  | .inr (), _, gy => .inl gy
  | .inl y0, y, gy => @ite _ (y = y0) (d y y0) (.inr ()) (.inl gy)

theorem decInvStep_eq (y0 y gy : X) (h : y = y0) : decInvStep d (.inl y0) y gy = .inr () :=
  show @ite (carry X) (y = y0) (d y y0) (Sum.inr ()) (Sum.inl gy) = Sum.inr () from ite_eq_left h

theorem decInvStep_ne (y0 y gy : X) (h : y ≠ y0) : decInvStep d (.inl y0) y gy = .inl gy :=
  show @ite (carry X) (y = y0) (d y y0) (Sum.inr ()) (Sum.inl gy) = Sum.inl gy from ite_eq_right h

/-- The inverse of `decFun a f`, given the inverse `g` of `f`. -/
def decInvFun (a : carry X) (g : X → X) : carry X → carry X
  | .inr () =>
    match a with
    | .inr () => .inr ()
    | .inl y0 => .inl (g y0)
  | .inl y => decInvStep d a y (g y)

theorem decInv_dec (a : carry X) (τ : Iso X X) :
    ∀ z, decInvFun d a τ.invFun (decFun d a τ.toFun z) = z
  | .inr () => by
    cases a with
    | inr t => cases t; rfl
    | inl y0 =>
      show decInvStep d (.inl y0) y0 (τ.invFun y0) = .inr ()
      exact decInvStep_eq d y0 y0 _ rfl
  | .inl x => by
    cases a with
    | inr t => cases t; exact congrArg Sum.inl (τ.left_inv x)
    | inl y0 =>
      show decInvFun d (.inl y0) τ.invFun (decStep d (.inl y0) (τ.toFun x)) = .inl x
      cases d (τ.toFun x) y0 with
      | isTrue h =>
        rw [decStep_eq d y0 _ h]
        show Sum.inl (τ.invFun y0) = _
        rw [← h, τ.left_inv]
      | isFalse h =>
        rw [decStep_ne d y0 _ h]
        show decInvStep d (.inl y0) (τ.toFun x) (τ.invFun (τ.toFun x)) = _
        rw [decInvStep_ne d y0 _ _ h, τ.left_inv]

theorem dec_decInv (a : carry X) (τ : Iso X X) :
    ∀ z, decFun d a τ.toFun (decInvFun d a τ.invFun z) = z
  | .inr () => by
    cases a with
    | inr t => cases t; rfl
    | inl y0 =>
      show decStep d (.inl y0) (τ.toFun (τ.invFun y0)) = .inr ()
      rw [τ.right_inv]
      exact decStep_eq d y0 y0 rfl
  | .inl y => by
    cases a with
    | inr t => cases t; exact congrArg Sum.inl (τ.right_inv y)
    | inl y0 =>
      show decFun d (.inl y0) τ.toFun (decInvStep d (.inl y0) y (τ.invFun y)) = .inl y
      cases d y y0 with
      | isTrue h =>
        rw [decInvStep_eq d y0 _ _ h]
        show Sum.inl y0 = _
        rw [h]
      | isFalse h =>
        rw [decInvStep_ne d y0 _ _ h]
        show decStep d (.inl y0) (τ.toFun (τ.invFun y)) = _
        rw [τ.right_inv, decStep_ne d y0 _ h]

/-- Extend a self-isomorphism of `X` and send the adjoined point to `a`. -/
def extendSwap (a : carry X) (τ : Iso X X) : Iso (carry X) (carry X) :=
  ⟨decFun d a τ.toFun, decInvFun d a τ.invFun, decInv_dec d a τ, dec_decInv d a τ⟩

theorem removePt_extendSwap (a : carry X) (τ : Iso X X) :
    Agree (removePt (extendSwap d a τ)) τ := fun x => by
  show pickV (decStep d a (τ.toFun x)) a x = τ.toFun x
  cases a with
  | inr t => cases t; rfl
  | inl y0 =>
    cases d (τ.toFun x) y0 with
    | isTrue h => rw [decStep_eq d y0 _ h, pickV_inr_inl, h]
    | isFalse h => rw [decStep_ne d y0 _ h, pickV_inl]

theorem extendSwap_removePt (σ : Iso (carry X) (carry X)) :
    Agree (extendSwap d (σ.toFun (.inr ())) (removePt σ)) σ
  | .inr () => rfl
  | .inl x => by
    show decStep d (σ.toFun (.inr ())) (pickV (σ.toFun (.inl x)) (σ.toFun (.inr ())) x) =
      σ.toFun (.inl x)
    have inj : σ.toFun (.inl x) = σ.toFun (.inr ()) → False :=
      fun e => nomatch (σ.toFun_injective _ _ e)
    cases h₁ : σ.toFun (.inl x) with
    | inl y =>
      rw [h₁] at inj
      rw [pickV_inl]
      cases h₂ : σ.toFun (.inr ()) with
      | inr t => cases t; rfl
      | inl y0 =>
        rw [h₂] at inj
        cases d y y0 with
        | isTrue h => exact absurd (congrArg Sum.inl h) inj
        | isFalse h => exact decStep_ne d y0 y h
    | inr t =>
      cases t
      rw [h₁] at inj
      cases h₂ : σ.toFun (.inr ()) with
      | inr t' => cases t'; exact absurd h₂.symm inj
      | inl y0 => rw [pickV_inr_inl]; exact decStep_eq d y0 y0 rfl

theorem removePt_resp {σ σ' : Iso (carry X) (carry X)} (h : Agree σ σ') :
    Agree (removePt σ) (removePt σ') := fun x => by
  show pickV (σ.toFun (.inl x)) (σ.toFun (.inr ())) x =
    pickV (σ'.toFun (.inl x)) (σ'.toFun (.inr ())) x
  rw [h (.inl x), h (.inr ())]

theorem extendSwap_resp {a a' : carry X} {τ τ' : Iso X X} (ha : a = a') (hτ : Agree τ τ') :
    Agree (extendSwap d a τ) (extendSwap d a' τ') := by
  subst ha
  intro z
  cases z with
  | inr t => cases t; rfl
  | inl x => show decStep d a (τ.toFun x) = decStep d a (τ'.toFun x); rw [hτ x]

/-- A self-isomorphism of `carry X` amounts to where the adjoined point goes and a
self-isomorphism of `X`. -/
def autCarry : SIso (@Agree (carry X)) (PairRel (@Eq (carry X)) (@Agree X)) :=
  ⟨fun σ => ⟨σ.toFun (.inr ()), removePt σ⟩, fun p => extendSwap d p.1 p.2,
   fun h => ⟨h (.inr ()), removePt_resp h⟩,
   fun ⟨h₁, h₂⟩ => extendSwap_resp d h₁ h₂,
   fun σ => extendSwap_removePt d σ,
   fun p => ⟨rfl, removePt_extendSwap d p.1 p.2⟩⟩

end Carry

/-! ## The count -/

/-- Equality on `count n` is decidable. -/
def decEqCount : (n : Nat) → DecidableEq (count n)
  | 0 => fun a => nomatch a
  | n + 1 => fun
    | .inl a, .inl b =>
      match decEqCount n a b with
      | isTrue h => isTrue (congrArg Sum.inl h)
      | isFalse h => isFalse fun e => h (Sum.inl.inj e)
    | .inr (), .inr () => isTrue rfl
    | .inl _, .inr _ => isFalse fun e => nomatch e
    | .inr _, .inl _ => isFalse fun e => nomatch e

theorem pairRel_trans {A : Sort u} {B : Sort v} {RB : B → B → Prop}
    (tB : ∀ {x y z}, RB x y → RB y z → RB x z) {p q r : A ×' B} :
    PairRel (@Eq A) RB p q → PairRel (@Eq A) RB q r → PairRel (@Eq A) RB p r :=
  fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ⟨a₁.trans a₂, tB b₁ b₂⟩

/-- `count (n+1) × Seg (fact n) ≅ Seg (fact (n+1))`. -/
def countFactIso (n : Nat) : Iso (count (n + 1) × Seg (fact n)) (Seg (fact (n + 1))) :=
  (Iso.prodCongr (countIsoSeg (n + 1)) (Iso.refl _)).trans (segMulIso (n + 1) (fact n)).symm

/-- The self-isomorphisms of `count n`, up to pointwise agreement, correspond to `Seg (fact n)`. -/
def autCount : (n : Nat) → SIso (@Agree (count n)) (@Eq (Seg (fact n)))
  | 0 => ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => Iso.refl _, fun _ => rfl,
      (fun _ x => nomatch x), (fun _ x => nomatch x),
      fun (b : Seg 1) => Subtype.ext (Nat.le_antisymm (Nat.zero_le _) (Nat.le_of_lt_succ b.property))⟩
  | n + 1 =>
    SIso.comp (fun h₁ h₂ => agree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂) (autCarry (decEqCount n))
      (SIso.comp (fun h₁ h₂ => pairRel_trans (A := count (n + 1)) (RB := @Agree (count n))
          (fun a b => agree_trans a b) h₁ h₂)
        (fun h₁ h₂ => h₁.trans h₂)
        (SIso.pairLeft (count (n + 1)) (autCount n))
        (SIso.ofIsoPair (countFactIso n)))

/-- Conjugating by an isomorphism carries self-isomorphisms across. -/
def autConj {X : Sort u} {Y : Sort v} (i : Iso X Y) : SIso (@Agree X) (@Agree Y) :=
  ⟨fun σ => (i.symm.trans σ).trans i, fun ρ => (i.trans ρ).trans i.symm,
   fun h y => congrArg i.toFun (h (i.invFun y)), fun h x => congrArg i.invFun (h (i.toFun x)),
   fun σ x => by
     show i.invFun (i.toFun (σ.toFun (i.invFun (i.toFun x)))) = σ.toFun x
     rw [i.left_inv, i.left_inv],
   fun ρ y => by
     show i.toFun (i.invFun (ρ.toFun (i.toFun (i.invFun y)))) = ρ.toFun y
     rw [i.right_inv, i.right_inv]⟩

/-- The self-isomorphisms of `Seg n`, up to pointwise agreement, correspond to `Seg (fact n)`. -/
def autSeg (n : Nat) : SIso (@Agree (Seg n)) (@Eq (Seg (fact n))) :=
  SIso.comp (fun h₁ h₂ => agree_trans h₁ h₂) (fun h₁ h₂ => h₁.trans h₂)
    (autConj (countIsoSeg n)).symm (autCount n)

/-- `fact n` is the only size for which the self-isomorphisms of `Seg n` correspond to a
segment. -/
theorem aut_size_unique (n m : Nat) (f : SIso (@Agree (Seg n)) (@Eq (Seg m))) : m = fact n :=
  (nonempty_iso_seg_iff _ _).1
    ⟨(SIso.comp (fun h₁ h₂ => h₁.trans h₂) (fun h₁ h₂ => h₁.trans h₂) f.symm (autSeg n)).toIso⟩

end NumberTheory
