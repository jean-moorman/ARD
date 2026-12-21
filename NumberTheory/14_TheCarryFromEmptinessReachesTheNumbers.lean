import NumberTheory.Isos

/-!
# 14 — The carry from emptiness reaches the numbers

(Title approved by the author 2026-12-21.)

The numbers are derived here from the encoding of properties and the universe of types, without
`Nat` (checked by `scripts/NatFree.lean`), in the manner of Frege and Dedekind. No axioms.

* **Numbers.** A type `X` is a *number* (`IsNumber`) when every isomorphism-invariant property
  of types that holds of `Empty` and is preserved by adjoining a point, `Y ↦ Y ⊕ Unit`, holds of
  `X`: Frege's ancestral of the carry, formed with impredicative `Prop`. Numbers are compared by
  isomorphism (`Number.Eqv`): Hume's principle, as the definition of equality of numbers.
* **Peano's axioms, as propositions** (`Number.peano`): `Empty` is a number; the carry of a
  number is a number; no carry is isomorphic to `Empty`; the carry is injective up to
  isomorphism (`iso_of_iso_carry`, constructive for all types: it cases only on the summand of
  a value, never on equality); induction holds for isomorphism-invariant properties
  (`number_induction`).
* **Infinity, derived from the ambient:** the carry is injective and not surjective on the
  numbers (`Number.dedekind_infinite`); the posit used is the universe of types with `⊕`, not
  an axiom of infinity.
* **Each number is finite:** no number `X` has an injection `X ⊕ Unit → X` (`number_finite`,
  the pigeonhole principle, by induction).
* **Arithmetic without recursion:** numbers are closed under `⊕` and `×`
  (`isNumber_sum`, `isNumber_prod`); the laws are the isomorphisms of `NumberTheory.Isos`.
* **Uniqueness of initial algebras**: an *initial carry-algebra* (`InitialCarry`: a type with
  `A ⊕ Unit → A`, a fold into every carry-algebra commuting with the carry, unique pointwise) is
  unique up to isomorphism (`InitialCarry.iso`). `Nat` is one (`natInitialCarry`, module 15).
* **Canonical numbers** (`Canon`): the types reached from `Empty` by adjoining points, compared
  by equality of types. Isomorphic canonical types are equal (`canon_eq_of_iso`), so Peano's
  axioms hold with equality (`Canon.peano`), and every number is isomorphic to exactly one
  canonical number (`Canon.exists_eqv_toNumber`, `Canon.eq_iff_eqv`): Hume's principle becomes
  equality.
* **The posit of data is unique choice.** The fold of a carry-algebra out of `Canon` exists as a
  relation (`Graph`) that is total and single-valued on canonical types (`exists_graph`,
  `graph_unique`), and every map commuting with the carry is contained in it
  (`Canon.hom_graph`, `Canon.hom_unique`), all without further hypotheses. Turning the relation
  into a function is unique choice (`UniqueChoice`), which Lean does not provide; taken as a
  hypothesis, it makes `Canon` an initial carry-algebra (`Canon.initialCarry`), one universe up
  from `Nat`. So naturals as data follow from the universe of types and unique choice.
-/

namespace NumberTheory

open Potentiality

universe u v w

/-! ## Numbers: Frege's ancestral of the carry -/

/-- A property of types that is carried along isomorphisms. -/
def IsoInvariant (P : Type → Prop) : Prop := ∀ X Y : Type, Iso X Y → P X → P Y

/-- `IsoInvariant P` unfolds to its defining statement. -/
theorem isoInvariant_def (P : Type → Prop) :
    IsoInvariant P = ∀ X Y : Type, Iso X Y → P X → P Y := rfl

/-- `X` is a number: every isomorphism-invariant property of types that holds of `Empty` and is
preserved by adjoining a point holds of `X`. -/
def IsNumber (X : Type) : Prop :=
  ∀ P : Type → Prop, IsoInvariant P → P Empty → (∀ Y, P Y → P (Y ⊕ Unit)) → P X

/-- `IsNumber X` unfolds to its defining statement. -/
theorem isNumber_def (X : Type) : IsNumber X =
    ∀ P : Type → Prop, IsoInvariant P → P Empty → (∀ Y, P Y → P (Y ⊕ Unit)) → P X := rfl

/-- `Empty` is a number. -/
theorem isNumber_empty : IsNumber Empty := fun _ _ h0 _ => h0

/-- The carry of a number is a number. -/
theorem isNumber_carry {X : Type} (h : IsNumber X) : IsNumber (X ⊕ Unit) :=
  fun P hP h0 hs => hs X (h P hP h0 hs)

/-- A type isomorphic to a number is a number. -/
theorem isNumber_iso {X Y : Type} (i : Iso X Y) (h : IsNumber X) : IsNumber Y :=
  fun P hP h0 hs => hP X Y i (h P hP h0 hs)

theorem isoInvariant_isNumber : IsoInvariant IsNumber := fun _ _ i h => isNumber_iso i h

/-- **Induction over the numbers**, for isomorphism-invariant properties. -/
theorem number_induction (Q : Type → Prop) (hQ : IsoInvariant Q) (h0 : Q Empty)
    (hs : ∀ Y, IsNumber Y → Q Y → Q (Y ⊕ Unit)) {X : Type} (hX : IsNumber X) : Q X :=
  (hX (fun Y => IsNumber Y ∧ Q Y) (fun Y Z i h => ⟨isNumber_iso i h.1, hQ Y Z i h.2⟩)
    ⟨isNumber_empty, h0⟩ (fun Y h => ⟨isNumber_carry h.1, hs Y h.1 h.2⟩)).2

/-! ## Reading back through the carry, without deciding equality -/

/-- The two summands are distinct. -/
theorem inl_ne_inr {α : Type u} {β : Type v} {a : α} {b : β} (h : (Sum.inl a : α ⊕ β) = Sum.inr b) :
    False :=
  Eq.mp (congrArg (fun s : α ⊕ β => Sum.casesOn (motive := fun _ => Prop) s (fun _ => True)
    (fun _ => False)) h) trivial

/-- The first value unless it is the adjoined point, else the second. -/
def pickLeft {Y : Type u} : Y ⊕ Unit → Y ⊕ Unit → Y ⊕ Unit
  | Sum.inl y, _ => Sum.inl y
  | Sum.inr _, t => t

theorem pickLeft_inl {Y : Type u} (y : Y) (t : Y ⊕ Unit) : pickLeft (Sum.inl y) t = Sum.inl y := rfl

theorem pickLeft_inr {Y : Type u} (s : Unit) (t : Y ⊕ Unit) : pickLeft (Sum.inr s) t = t := rfl

/-- A value of `Y ⊕ Unit` that is not the adjoined point, read as a value of `Y`. -/
def leftOf {Y : Type u} : (s : Y ⊕ Unit) → (∀ t, s ≠ Sum.inr t) → Y
  | Sum.inl y, _ => y
  | Sum.inr t, h => (h t rfl).elim

theorem inl_leftOf {Y : Type u} : ∀ (s : Y ⊕ Unit) (h : ∀ t, s ≠ Sum.inr t), Sum.inl (leftOf s h) = s
  | Sum.inl _, _ => rfl
  | Sum.inr t, h => (h t rfl).elim

/-- For an injective `f`, `pickLeft (f (inl x)) (f (inr ()))` is never the adjoined point. -/
theorem pickLeft_ne_inr {X : Type u} {Y : Type v} {f : X ⊕ Unit → Y ⊕ Unit}
    (hf : ∀ a b, f a = f b → a = b) (x : X) (t : Unit) :
    pickLeft (f (Sum.inl x)) (f (Sum.inr ())) ≠ Sum.inr t := by
  cases h : f (Sum.inl x) with
  | inl y => exact fun e => inl_ne_inr e
  | inr u =>
    intro e
    have e' : f (Sum.inr ()) = Sum.inr t := e
    have : f (Sum.inl x) = f (Sum.inr ()) := by rw [h, e']
    exact inl_ne_inr (hf _ _ this)

/-- Read an injective `f : X ⊕ Unit → Y ⊕ Unit` back as a map `X → Y`. -/
def back {X : Type u} {Y : Type v} (f : X ⊕ Unit → Y ⊕ Unit) (hf : ∀ a b, f a = f b → a = b)
    (x : X) : Y :=
  leftOf (pickLeft (f (Sum.inl x)) (f (Sum.inr ()))) (pickLeft_ne_inr hf x)

theorem inl_back {X : Type u} {Y : Type v} (f : X ⊕ Unit → Y ⊕ Unit)
    (hf : ∀ a b, f a = f b → a = b) (x : X) :
    Sum.inl (back f hf x) = pickLeft (f (Sum.inl x)) (f (Sum.inr ())) :=
  inl_leftOf _ _

/-- Reading back an injective map gives an injective map. -/
theorem back_injective {X : Type u} {Y : Type v} (f : X ⊕ Unit → Y ⊕ Unit)
    (hf : ∀ a b, f a = f b → a = b) (a b : X) (h : back f hf a = back f hf b) : a = b := by
  have e : pickLeft (f (Sum.inl a)) (f (Sum.inr ())) = pickLeft (f (Sum.inl b)) (f (Sum.inr ())) := by
    rw [← inl_back f hf a, ← inl_back f hf b, h]
  cases ha : f (Sum.inl a) with
  | inl ya =>
    cases hb : f (Sum.inl b) with
    | inl yb =>
      rw [ha, hb] at e
      exact Sum.inl.inj (hf _ _ (ha.trans (e.trans hb.symm)))
    | inr ub =>
      rw [ha, hb, pickLeft_inl, pickLeft_inr] at e
      exact (inl_ne_inr (hf _ _ (ha.trans e))).elim
  | inr ua =>
    cases hb : f (Sum.inl b) with
    | inl yb =>
      rw [ha, hb, pickLeft_inl, pickLeft_inr] at e
      exact (inl_ne_inr (hf _ _ (hb.trans e.symm))).elim
    | inr ub =>
      cases ua; cases ub
      exact Sum.inl.inj (hf _ _ (ha.trans hb.symm))

/-- The inverse of an isomorphism is injective. -/
theorem invFun_injective {A : Type u} {B : Type v} (i : Iso A B) :
    ∀ a b : B, i.invFun a = i.invFun b → a = b :=
  i.symm.toFun_injective

/-- Reading back is inverse to reading back the inverse. -/
theorem back_back {X : Type u} {Y : Type v} (i : Iso (X ⊕ Unit) (Y ⊕ Unit)) (x : X) :
    back i.invFun (invFun_injective i) (back i.toFun i.toFun_injective x) = x := by
  let f := i.toFun
  let g := i.invFun
  have hgf : ∀ s, g (f s) = s := i.left_inv
  have hfg : ∀ s, f (g s) = s := i.right_inv
  apply Sum.inl.inj (β := Unit)
  rw [inl_back]
  cases h : f (Sum.inl x) with
  | inl y =>
    have hy : back f i.toFun_injective x = y := by
      apply Sum.inl.inj (β := Unit); rw [inl_back]; show pickLeft (f (Sum.inl x)) _ = _; rw [h]; rfl
    show pickLeft (g (Sum.inl (back f i.toFun_injective x))) (g (Sum.inr ())) = Sum.inl x
    rw [hy, ← h, hgf]; rfl
  | inr u =>
    have hy : Sum.inl (back f i.toFun_injective x) = f (Sum.inr ()) := by
      rw [inl_back]; show pickLeft (f (Sum.inl x)) _ = _; rw [h]; rfl
    have hg : g (Sum.inl (back f i.toFun_injective x)) = Sum.inr () := by rw [hy, hgf]
    show pickLeft (g (Sum.inl (back f i.toFun_injective x))) (g (Sum.inr ())) = Sum.inl x
    rw [hg, pickLeft_inr]
    cases u
    rw [← h, hgf]

/-- **The carry is injective up to isomorphism:** `X ⊕ Unit ≅ Y ⊕ Unit` gives `X ≅ Y`, for all
types, constructively. -/
def iso_of_iso_carry {X : Type u} {Y : Type v} (i : Iso (X ⊕ Unit) (Y ⊕ Unit)) : Iso X Y :=
  ⟨back i.toFun i.toFun_injective, back i.invFun (invFun_injective i),
   back_back i, back_back i.symm⟩

/-! ## The numbers -/

/-- The numbers: types reachable from `Empty` by the carry. -/
def Number : Type 1 := {X : Type // IsNumber X}

namespace Number

/-- Equality of numbers is isomorphism of types (Hume's principle). -/
def Eqv (a b : Number) : Prop := Nonempty (Iso a.1 b.1)

theorem eqv_def (a b : Number) : Eqv a b = Nonempty (Iso a.1 b.1) := rfl

theorem eqv_refl (a : Number) : Eqv a a := ⟨Iso.refl _⟩
theorem eqv_symm {a b : Number} (h : Eqv a b) : Eqv b a := h.elim fun i => ⟨i.symm⟩
theorem eqv_trans {a b c : Number} (h₁ : Eqv a b) (h₂ : Eqv b c) : Eqv a c :=
  h₁.elim fun i => h₂.elim fun j => ⟨i.trans j⟩

/-- Zero: `Empty`. -/
def zero : Number := ⟨Empty, isNumber_empty⟩

/-- The successor: adjoin a point. -/
def succ (a : Number) : Number := ⟨a.1 ⊕ Unit, isNumber_carry a.2⟩

/-- No successor is zero. -/
theorem succ_ne_zero (a : Number) : ¬ Eqv (succ a) zero :=
  fun ⟨i⟩ => (i.toFun (Sum.inr ())).elim

/-- The successor is injective. -/
theorem succ_inj {a b : Number} (h : Eqv (succ a) (succ b)) : Eqv a b :=
  h.elim fun i => ⟨iso_of_iso_carry i⟩

/-- The successor respects equality. -/
theorem succ_congr {a b : Number} (h : Eqv a b) : Eqv (succ a) (succ b) :=
  h.elim fun i => ⟨Iso.sumCongr i (Iso.refl Unit)⟩

/-- Induction over the numbers, for properties respecting equality. -/
theorem induction (Q : Number → Prop) (hQ : ∀ a b, Eqv a b → Q a → Q b) (h0 : Q zero)
    (hs : ∀ a, Q a → Q (succ a)) (a : Number) : Q a :=
  number_induction (fun X => ∀ h : IsNumber X, Q ⟨X, h⟩)
    (fun X Y i hX hY => hQ ⟨X, isNumber_iso i.symm hY⟩ ⟨Y, hY⟩ ⟨i⟩ (hX _))
    (fun _ => h0) (fun Y hY hQY _ => hs ⟨Y, hY⟩ (hQY hY)) a.2 a.2

/-- **Peano's axioms**, as propositions about the numbers. -/
theorem peano :
    (∀ a, ¬ Eqv (succ a) zero) ∧ (∀ a b, Eqv (succ a) (succ b) → Eqv a b) ∧
    (∀ Q : Number → Prop, (∀ a b, Eqv a b → Q a → Q b) → Q zero → (∀ a, Q a → Q (succ a)) →
      ∀ a, Q a) :=
  ⟨succ_ne_zero, fun _ _ => succ_inj, induction⟩

/-- **Infinity, derived:** the successor is injective and misses zero, so the numbers are
Dedekind-infinite. -/
theorem dedekind_infinite :
    (∀ a b, Eqv (succ a) (succ b) → Eqv a b) ∧ ∃ z, ∀ a, ¬ Eqv (succ a) z :=
  ⟨fun _ _ => succ_inj, zero, succ_ne_zero⟩

end Number

/-! ## Each number is finite -/

/-- **Pigeonhole:** no number `X` has an injection `X ⊕ Unit → X`. -/
theorem number_finite {X : Type} (hX : IsNumber X) (f : X ⊕ Unit → X)
    (hf : ∀ a b, f a = f b → a = b) : False :=
  number_induction (fun X => ∀ f : X ⊕ Unit → X, (∀ a b, f a = f b → a = b) → False)
    (fun _ _ i hX g hg =>
      -- transport an injection on Y back to X
      hX (fun s => i.invFun (g ((Iso.sumCongr i (Iso.refl Unit)).toFun s)))
        (fun a b e => (Iso.sumCongr i (Iso.refl Unit)).toFun_injective a b
          (hg _ _ (i.symm.toFun_injective _ _ e))))
    (fun f _ => (f (Sum.inr ())).elim)
    (fun _ _ hY f hf => hY (back f hf) (back_injective f hf))
    hX f hf

/-! ## Arithmetic: sums and products of numbers -/

/-- Numbers are closed under `⊕`. -/
theorem isNumber_sum {X Y : Type} (hX : IsNumber X) (hY : IsNumber Y) : IsNumber (X ⊕ Y) :=
  number_induction (fun Y => IsNumber (X ⊕ Y))
    (fun _ _ i h => isNumber_iso (Iso.sumCongr (Iso.refl X) i) h)
    (isNumber_iso (Iso.sumEmptyRight X (fun e => nomatch e)).symm hX)
    (fun Y _ h => isNumber_iso (Iso.sumAssoc X Y Unit) (isNumber_carry h))
    hY

/-- Numbers are closed under `×`. -/
theorem isNumber_prod {X Y : Type} (hX : IsNumber X) (hY : IsNumber Y) : IsNumber (X × Y) :=
  number_induction (fun Y => IsNumber (X × Y))
    (fun _ _ i h => isNumber_iso (Iso.prodCongr (Iso.refl X) i) h)
    (isNumber_iso (Iso.ofEmpty (fun e => nomatch e) (fun p => nomatch p.2)) isNumber_empty)
    (fun Y _ h => isNumber_iso
      ((Iso.sumCongr (Iso.refl _) (Iso.prodUnit X)).symm.trans (Iso.prodSumDistrib X Y Unit).symm)
      (isNumber_sum h hX))
    hY

namespace Number

/-- The sum of numbers. -/
def add (a b : Number) : Number := ⟨a.1 ⊕ b.1, isNumber_sum a.2 b.2⟩

/-- The product of numbers. -/
def mul (a b : Number) : Number := ⟨a.1 × b.1, isNumber_prod a.2 b.2⟩

theorem add_comm (a b : Number) : Eqv (add a b) (add b a) := ⟨Iso.sumComm _ _⟩
theorem add_zero (a : Number) : Eqv (add a zero) a := ⟨Iso.sumEmptyRight _ (fun e => nomatch e)⟩
theorem add_succ (a b : Number) : Eqv (add a (succ b)) (succ (add a b)) :=
  ⟨(Iso.sumAssoc a.1 b.1 Unit).symm⟩
theorem mul_comm (a b : Number) : Eqv (mul a b) (mul b a) := ⟨Iso.prodComm _ _⟩

/-- `×` is associative. -/
def prodAssocIso (A : Type u) (B : Type v) (C : Type w) : Iso ((A × B) × C) (A × (B × C)) :=
  ⟨fun p => (p.1.1, (p.1.2, p.2)), fun q => ((q.1, q.2.1), q.2.2), fun _ => rfl, fun _ => rfl⟩

theorem add_congr {a a' b b' : Number} (h₁ : Eqv a a') (h₂ : Eqv b b') :
    Eqv (add a b) (add a' b') :=
  h₁.elim fun i => h₂.elim fun j => ⟨Iso.sumCongr i j⟩
theorem mul_congr {a a' b b' : Number} (h₁ : Eqv a a') (h₂ : Eqv b b') :
    Eqv (mul a b) (mul a' b') :=
  h₁.elim fun i => h₂.elim fun j => ⟨Iso.prodCongr i j⟩
theorem add_assoc (a b c : Number) : Eqv (add (add a b) c) (add a (add b c)) :=
  ⟨Iso.sumAssoc _ _ _⟩
theorem mul_assoc (a b c : Number) : Eqv (mul (mul a b) c) (mul a (mul b c)) :=
  ⟨prodAssocIso _ _ _⟩
theorem mul_zero (a : Number) : Eqv (mul a zero) zero :=
  ⟨Iso.ofEmpty (fun p => nomatch p.2) (fun e => nomatch e)⟩
theorem mul_succ (a b : Number) : Eqv (mul a (succ b)) (add (mul a b) a) :=
  ⟨(Iso.prodSumDistrib a.1 b.1 Unit).trans (Iso.sumCongr (Iso.refl _) (Iso.prodUnit a.1))⟩
theorem mul_add (a b c : Number) : Eqv (mul a (add b c)) (add (mul a b) (mul a c)) :=
  ⟨Iso.prodSumDistrib _ _ _⟩

end Number

/-! ## Uniqueness of initial carry-algebras -/

/-- The carry acts on maps. -/
def carryMapT {X : Type u} {Y : Type v} (h : X → Y) : X ⊕ Unit → Y ⊕ Unit
  | Sum.inl x => Sum.inl (h x)
  | Sum.inr t => Sum.inr t

theorem carryMapT_comp {X : Type u} {Y : Type v} {Z : Type w} (g : Y → Z) (f : X → Y) :
    ∀ c, carryMapT g (carryMapT f c) = carryMapT (fun x => g (f x)) c
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem carryMapT_id {X : Type u} : ∀ c : X ⊕ Unit, carryMapT (fun x => x) c = c
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

/-- An initial carry-algebra: a type with `A ⊕ Unit → A` and, for every carry-algebra in
`Type w`, a fold commuting with the carry and unique pointwise. -/
structure InitialCarry (A : Type u) where
  alg : A ⊕ Unit → A
  fold : {B : Type w} → (B ⊕ Unit → B) → A → B
  fold_hom : ∀ {B : Type w} (b : B ⊕ Unit → B) (c : A ⊕ Unit),
    fold b (alg c) = b (carryMapT (fold b) c)
  fold_unique : ∀ {B : Type w} (b : B ⊕ Unit → B) (h : A → B),
    (∀ c, h (alg c) = b (carryMapT h c)) → ∀ x, h x = fold b x

/-- The fold of an initial carry-algebra into itself is the identity. -/
theorem InitialCarry.fold_self {A : Type u} (I : InitialCarry.{u, u} A) (x : A) :
    x = I.fold I.alg x :=
  I.fold_unique I.alg (fun x => x) (fun c => congrArg I.alg (carryMapT_id c).symm) x

/-- **Uniqueness of initial algebras:** two initial carry-algebras in the same universe, with
folds into that universe, are isomorphic. -/
def InitialCarry.iso {A A' : Type u} (I : InitialCarry.{u, u} A) (J : InitialCarry.{u, u} A') :
    Iso A A' :=
  have comp : ∀ {A A' : Type u} (I : InitialCarry.{u, u} A) (J : InitialCarry.{u, u} A') (x : A),
      J.fold I.alg (I.fold J.alg x) = x := fun I J x =>
    (I.fold_unique I.alg (fun x => J.fold I.alg (I.fold J.alg x)) (fun c => by
        show J.fold I.alg (I.fold J.alg (I.alg c)) = I.alg (carryMapT _ c)
        rw [I.fold_hom J.alg c, J.fold_hom I.alg, carryMapT_comp]) x).trans
      (I.fold_self x).symm
  ⟨I.fold J.alg, J.fold I.alg, comp I J, comp J I⟩

/-! ## Canonical numbers: the numbers compared by equality -/

/-- `X` is reached from `Empty` by `Y ↦ Y ⊕ Unit` up to equality of types: every property of types
that holds of `Empty` and is preserved by adjoining a point holds of `X` (no isomorphism
invariance is asked of the property). -/
def IsCanon (X : Type) : Prop :=
  ∀ P : Type → Prop, P Empty → (∀ Y, P Y → P (Y ⊕ Unit)) → P X

/-- `IsCanon X` unfolds to its defining statement. -/
theorem isCanon_def (X : Type) :
    IsCanon X = ∀ P : Type → Prop, P Empty → (∀ Y, P Y → P (Y ⊕ Unit)) → P X := rfl

theorem isCanon_empty : IsCanon Empty := fun _ h0 _ => h0

theorem isCanon_carry {X : Type} (h : IsCanon X) : IsCanon (X ⊕ Unit) :=
  fun P h0 hs => hs X (h P h0 hs)

/-- Induction over canonical types. -/
theorem canon_induction (Q : Type → Prop) (h0 : Q Empty)
    (hs : ∀ Y, IsCanon Y → Q Y → Q (Y ⊕ Unit)) {X : Type} (hX : IsCanon X) : Q X :=
  (hX (fun Y => IsCanon Y ∧ Q Y) ⟨isCanon_empty, h0⟩
    (fun Y h => ⟨isCanon_carry h.1, hs Y h.1 h.2⟩)).2

/-- A canonical type is `Empty` or the carry of a canonical type. -/
theorem canon_cases {X : Type} (hX : IsCanon X) :
    X = Empty ∨ ∃ Y, IsCanon Y ∧ X = (Y ⊕ Unit) :=
  canon_induction (fun X => X = Empty ∨ ∃ Y, IsCanon Y ∧ X = (Y ⊕ Unit)) (Or.inl rfl)
    (fun Y hY _ => Or.inr ⟨Y, hY, rfl⟩) hX

/-- Every canonical type is a number. -/
theorem isNumber_of_isCanon {X : Type} (h : IsCanon X) : IsNumber X :=
  canon_induction IsNumber isNumber_empty (fun _ _ h => isNumber_carry h) h

/-- An equality of types gives an isomorphism. -/
def isoOfEq {X Y : Type u} (h : X = Y) : Iso X Y :=
  Eq.rec (motive := fun Z _ => Iso X Z) (Iso.refl X) h

/-- `Empty` is not a carry. -/
theorem empty_ne_carry {Y : Type} (h : Empty = (Y ⊕ Unit)) : False :=
  ((isoOfEq h).invFun (Sum.inr ())).elim

/-- **Isomorphic canonical types are equal.** -/
theorem canon_eq_of_iso {X : Type} (hX : IsCanon X) : ∀ {Y : Type}, IsCanon Y → Iso X Y → X = Y :=
  canon_induction (fun X => ∀ {Y : Type}, IsCanon Y → Iso X Y → X = Y)
    (fun hY i => (canon_cases hY).elim (fun e => e.symm)
      (fun ⟨_, _, e⟩ => (i.invFun ((isoOfEq e).invFun (Sum.inr ()))).elim))
    (fun _ _ ih {_} hY i => (canon_cases hY).elim
      (fun e => ((isoOfEq e).toFun (i.toFun (Sum.inr ()))).elim)
      (fun ⟨_, hY₀, e⟩ =>
        (congrArg (· ⊕ Unit) (ih hY₀ (iso_of_iso_carry (i.trans (isoOfEq e))))).trans e.symm))
    hX

/-- The canonical numbers: the types reached from `Empty` by adjoining points, compared by
equality. -/
def Canon : Type 1 := {X : Type // IsCanon X}

namespace Canon

/-- Zero: `Empty`. -/
def zero : Canon := ⟨Empty, isCanon_empty⟩

/-- The successor: adjoin a point. -/
def succ (c : Canon) : Canon := ⟨c.1 ⊕ Unit, isCanon_carry c.2⟩

/-- Zero and the successor, as a carry-algebra. -/
def alg : Canon ⊕ Unit → Canon
  | Sum.inl c => succ c
  | Sum.inr _ => zero

/-- No successor is zero. -/
theorem succ_ne_zero (c : Canon) : succ c ≠ zero :=
  fun h => empty_ne_carry (congrArg Subtype.val h).symm

/-- The successor is injective, for equality. -/
theorem succ_inj {c d : Canon} (h : succ c = succ d) : c = d :=
  Subtype.ext (canon_eq_of_iso c.2 d.2
    (iso_of_iso_carry (isoOfEq (congrArg Subtype.val h : (c.1 ⊕ Unit) = (d.1 ⊕ Unit)))))

/-- Induction over the canonical numbers. -/
theorem induction (Q : Canon → Prop) (h0 : Q zero) (hs : ∀ c, Q c → Q (succ c)) (c : Canon) :
    Q c :=
  canon_induction (fun X => ∀ hX : IsCanon X, Q ⟨X, hX⟩) (fun _ => h0)
    (fun Y hY ih _ => hs ⟨Y, hY⟩ (ih hY)) c.2 c.2

/-- **Peano's axioms with equality**: zero is no successor, the successor is injective,
induction. -/
theorem peano :
    (∀ c, succ c ≠ zero) ∧ (∀ c d, succ c = succ d → c = d) ∧
    (∀ Q : Canon → Prop, Q zero → (∀ c, Q c → Q (succ c)) → ∀ c, Q c) :=
  ⟨succ_ne_zero, fun _ _ => succ_inj, induction⟩

/-- Every number is isomorphic to a canonical number. -/
theorem exists_iso_of_isNumber {X : Type} (hX : IsNumber X) : ∃ c : Canon, Nonempty (Iso X c.1) :=
  number_induction (fun X => ∃ c : Canon, Nonempty (Iso X c.1))
    (fun _ _ i ⟨c, ⟨j⟩⟩ => ⟨c, ⟨i.symm.trans j⟩⟩)
    ⟨zero, ⟨Iso.refl _⟩⟩
    (fun _ _ ⟨c, ⟨j⟩⟩ => ⟨succ c, ⟨Iso.sumCongr j (Iso.refl Unit)⟩⟩) hX

/-- The number of a canonical number. -/
def toNumber (c : Canon) : Number := ⟨c.1, isNumber_of_isCanon c.2⟩

/-- **Hume's principle becomes equality:** two canonical numbers are equal iff they are equal as
numbers (isomorphic), and every number is equal to some canonical number. -/
theorem eq_iff_eqv (c d : Canon) : c = d ↔ Number.Eqv (toNumber c) (toNumber d) :=
  ⟨fun e => e ▸ Number.eqv_refl _, fun ⟨i⟩ => Subtype.ext (canon_eq_of_iso c.2 d.2 i)⟩

theorem exists_eqv_toNumber (a : Number) : ∃ c : Canon, Number.Eqv a (toNumber c) :=
  exists_iso_of_isNumber a.2

end Canon

/-! ## The posit of data is unique choice

A proof of `∃ x, P x` cannot be eliminated into data in Lean. *Unique choice* is the principle
that it can when exactly one `x` satisfies `P`. It is not provable in Lean, and it is taken here
only as a hypothesis: given it, the canonical numbers are an initial carry-algebra. Without it,
the folds out of the canonical numbers exist as relations (`Graph`) that are total and
single-valued, and maps commuting with the carry agree with them (`Canon.hom_graph`,
`Canon.hom_unique`). -/

/-- Unique choice into `Type w`: from a proof that exactly one element satisfies `P`, that
element. -/
def UniqueChoice : Type (w + 1) :=
  {X : Type w} → (P : X → Prop) → (∃ x, P x ∧ ∀ y, P y → y = x) → {x // P x}

/-- `UniqueChoice` unfolds to its defining type. -/
theorem uniqueChoice_def : UniqueChoice.{w} =
    ({X : Type w} → (P : X → Prop) → (∃ x, P x ∧ ∀ y, P y → y = x) → {x // P x}) := rfl

section Graph

variable {B : Type w} (s : B ⊕ Unit → B)

/-- `Graph s X b`: every relation that relates `Empty` to `s (inr ())` and is preserved by
`(Y, c) ↦ (Y ⊕ Unit, s (inl c))` relates `X` to `b`. -/
def Graph (X : Type) (b : B) : Prop :=
  ∀ R : Type → B → Prop, R Empty (s (Sum.inr ())) →
    (∀ Y c, R Y c → R (Y ⊕ Unit) (s (Sum.inl c))) → R X b

/-- `Graph s X b` unfolds to its defining statement. -/
theorem graph_def (X : Type) (b : B) : Graph s X b =
    ∀ R : Type → B → Prop, R Empty (s (Sum.inr ())) →
      (∀ Y c, R Y c → R (Y ⊕ Unit) (s (Sum.inl c))) → R X b := rfl

theorem graph_empty : Graph s Empty (s (Sum.inr ())) := fun _ h0 _ => h0

theorem graph_carry {Y : Type} {c : B} (h : Graph s Y c) : Graph s (Y ⊕ Unit) (s (Sum.inl c)) :=
  fun R h0 hs => hs Y c (h R h0 hs)

theorem isCanon_of_graph {X : Type} {b : B} (h : Graph s X b) : IsCanon X :=
  h (fun X _ => IsCanon X) isCanon_empty (fun _ _ h => isCanon_carry h)

theorem graph_cases {X : Type} {b : B} (h : Graph s X b) :
    (X = Empty ∧ b = s (Sum.inr ())) ∨
      ∃ Y c, IsCanon Y ∧ Graph s Y c ∧ X = (Y ⊕ Unit) ∧ b = s (Sum.inl c) :=
  (h (fun X b => Graph s X b ∧ ((X = Empty ∧ b = s (Sum.inr ())) ∨
      ∃ Y c, IsCanon Y ∧ Graph s Y c ∧ X = (Y ⊕ Unit) ∧ b = s (Sum.inl c)))
    ⟨graph_empty s, Or.inl ⟨rfl, rfl⟩⟩
    (fun Y c h => ⟨graph_carry s h.1,
      Or.inr ⟨Y, c, isCanon_of_graph s h.1, h.1, rfl, rfl⟩⟩)).2

theorem graph_empty_eq {b : B} (h : Graph s Empty b) : b = s (Sum.inr ()) :=
  (graph_cases s h).elim (fun h => h.2) (fun ⟨_, _, _, _, e, _⟩ => (empty_ne_carry e).elim)

theorem graph_carry_eq {Y : Type} (hY : IsCanon Y) {b : B} (h : Graph s (Y ⊕ Unit) b) :
    ∃ c, Graph s Y c ∧ b = s (Sum.inl c) :=
  (graph_cases s h).elim (fun h => (empty_ne_carry h.1.symm).elim)
    (fun ⟨Y', c, hY', hg, e, eb⟩ => by
      have h' : Y = Y' := canon_eq_of_iso hY hY' (iso_of_iso_carry (isoOfEq e))
      subst h'
      exact ⟨c, hg, eb⟩)

/-- On canonical types the relation is total. -/
theorem exists_graph {X : Type} (hX : IsCanon X) : ∃ b, Graph s X b :=
  canon_induction (fun X => ∃ b, Graph s X b) ⟨_, graph_empty s⟩
    (fun _ _ ⟨_, hc⟩ => ⟨_, graph_carry s hc⟩) hX

/-- On canonical types the relation is single-valued. -/
theorem graph_unique {X : Type} (hX : IsCanon X) :
    ∀ {b b' : B}, Graph s X b → Graph s X b' → b = b' :=
  canon_induction (fun X => ∀ {b b' : B}, Graph s X b → Graph s X b' → b = b')
    (fun hb hb' => (graph_empty_eq s hb).trans (graph_empty_eq s hb').symm)
    (fun _ hY ih _ _ hb hb' =>
      let ⟨_, hc, e⟩ := graph_carry_eq s hY hb
      let ⟨_, hc', e'⟩ := graph_carry_eq s hY hb'
      e.trans ((congrArg (fun c => s (Sum.inl c)) (ih hc hc')).trans e'.symm))
    hX

/-- Every map out of `Canon` commuting with the carry is contained in the relation. No unique
choice. -/
theorem Canon.hom_graph (h : Canon → B)
    (hh : ∀ c, h (Canon.alg c) = s (carryMapT h c)) (x : Canon) : Graph s x.1 (h x) :=
  Canon.induction (fun x => Graph s x.1 (h x))
    (Eq.subst (motive := fun v => Graph s Empty v) (hh (Sum.inr ())).symm (graph_empty s))
    (fun c ih => Eq.subst (motive := fun v => Graph s (c.1 ⊕ Unit) v) (hh (Sum.inl c)).symm
      (graph_carry s ih))
    x

/-- Two maps out of `Canon` commuting with the carry agree pointwise. No unique choice. -/
theorem Canon.hom_unique (h h' : Canon → B)
    (hh : ∀ c, h (Canon.alg c) = s (carryMapT h c))
    (hh' : ∀ c, h' (Canon.alg c) = s (carryMapT h' c)) (x : Canon) : h x = h' x :=
  graph_unique s x.2 (Canon.hom_graph s h hh x) (Canon.hom_graph s h' hh' x)

end Graph

namespace Canon

/-- The fold of a carry-algebra, given unique choice. -/
def fold (uc : UniqueChoice.{w}) {B : Type w} (s : B ⊕ Unit → B) (c : Canon) : B :=
  (uc (Graph s c.1) ((exists_graph s c.2).elim fun b hb =>
    ⟨b, hb, fun _ h => graph_unique s c.2 h hb⟩)).1

theorem graph_fold (uc : UniqueChoice.{w}) {B : Type w} (s : B ⊕ Unit → B) (c : Canon) :
    Graph s c.1 (fold uc s c) :=
  (uc (Graph s c.1) _).2

theorem fold_eq_of_graph (uc : UniqueChoice.{w}) {B : Type w} (s : B ⊕ Unit → B) {c : Canon}
    {b : B} (h : Graph s c.1 b) : fold uc s c = b :=
  graph_unique s c.2 (graph_fold uc s c) h

/-- **Given unique choice, the canonical numbers are an initial carry-algebra**: the posit of the
naturals as data follows from the universe of types and unique choice. -/
def initialCarry (uc : UniqueChoice.{w}) : InitialCarry.{1, w} Canon where
  alg := alg
  fold := fun s => fold uc s
  fold_hom := fun s c => match c with
    | Sum.inl d => fold_eq_of_graph uc s (graph_carry s (graph_fold uc s d))
    | Sum.inr () => fold_eq_of_graph uc s (graph_empty s)
  fold_unique := fun s h hh x => (fold_eq_of_graph uc s (hom_graph s h hh x)).symm

theorem initialCarry_alg (uc : UniqueChoice.{w}) : (initialCarry uc).alg = alg := rfl

end Canon

end NumberTheory
