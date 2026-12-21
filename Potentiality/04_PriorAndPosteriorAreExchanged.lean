import Potentiality.«03_EmptinessAndTheUnitArePriorAndPosteriorPotential»

/-!
# 04 — Maps between `Empty` and `Unit`; negation; the outward order; `mt`

* For every `X`, there is exactly one map `Empty → X` and exactly one map `X → Unit`.
  Conversely, a type is initial iff it is empty, hence isomorphic to `Empty`
  (`isInitial_iff`, `isoEmptyOfIsInitial`), and terminal iff it is an inhabited subsingleton,
  hence isomorphic to `Unit` (`isTerminal_iff`, `nonempty_iso_unit_of_isTerminal`). On `Prop`,
  initial means `¬ p` and terminal means `p`. These use no axioms.
  `Unit → X` is isomorphic to `X`; there is a map `X → Empty` iff `X → False`. Maps out of
  `Empty` are unique pointwise (`exists_unique_map_from_empty_ext`); maps into `Unit` are unique
  outright, by `rfl` (`exists_unique_map_to_unit`).
* There is exactly one map `Empty → Unit` (`Empty.elim`) and no map `Unit → Empty`. Every
  composite `Empty → PLift p → Unit` equals `Empty.elim`, and so does `Subtype.val`
  precomposed with the isomorphism `Empty ≅ Potential (fun _ : Unit => False)`.
* Negation: `(¬False ↔ True)`, `(¬True ↔ False)` and core's `not_not_not : ¬¬¬a ↔ ¬a`.
  `(∀ p, ¬¬p ↔ p)` is equivalent to `∀ p, p ∨ ¬ p` (`not_not_iff_self_iff_em`).
* `Outward X Y` (every `r : Prop` that `Y` maps to, `X` maps to) is equivalent to
  `X → Nonempty Y`. On `Prop` it is reverse implication (`outward_prop_iff`): `False` is its
  top and `True` its bottom. Its greatest elements are exactly the empty types.
* `Refines P Q` implies `Outward (Potential P) (Potential Q)` (`outward_of_refines`). On
  potentials the outward order is equivalent to `(∃ x, P x) → ∃ x, Q x`, so it does not
  reflect refinement (`not_forall_outward_imp_refines`).
* Negation acts on arrows by `mt`. The pairs it swaps up to `↔` are `(p, ¬p)` with `¬¬p ↔ p`
  (`iff_swapped_iff`; with equalities, `swapped_iff`); those that also carry an arrow `p → q` are
  exactly `(False, True)` up to `↔` (`iff_swapped_with_arrow_iff`). On types,
  `X ↦ (X → Empty)` sends `Empty → Unit` to itself (`precomp_elim_eq_elim_ext`).

No axioms are used in this module. The equality forms (`not_not_eq_iff_em`,
`swapped_with_arrow_iff`, `mt_false_true` and `true_false_swapped_no_arrow`, which need `propext`;
`exists_unique_map_from_empty`, `empty_fun_empty_iso_unit`, `precomp_elim_eq_elim`,
`type_swapped_with_arrow_iso_unit` and the `funext` bridges, which need `Quot.sound`) are in
`Potentiality.Extensional`.
-/

namespace Potentiality

universe u v

/-! ## Maps out of `Empty` and into `Unit` -/

/-- There is a map `Empty → X`, and every map `Empty → X` agrees with it at every point. -/
theorem exists_unique_map_from_empty_ext {X : Sort u} :
    ∃ f : Empty → X, ∀ (g : Empty → X) (e : Empty), g e = f e :=
  ⟨(fun e => nomatch e), fun _ e => nomatch e⟩

/-- There is exactly one map `X → Unit`. -/
theorem exists_unique_map_to_unit {X : Sort u} : ∃ f : X → Unit, ∀ g, g = f :=
  ⟨fun _ => (), fun _ => rfl⟩

/-- `Unit → X` is isomorphic to `X`. -/
def unit_fun_iso (X : Sort u) : Iso (Unit → X) X :=
  ⟨fun f => f (), fun x _ => x, fun _ => rfl, fun _ => rfl⟩

/-- There is a map `X → Empty` iff `X → False`. -/
theorem nonempty_fun_empty_iff (X : Sort u) : Nonempty (X → Empty) ↔ (X → False) :=
  ⟨fun ⟨f⟩ x => (nomatch f x), fun h => ⟨fun x => (h x).elim⟩⟩

/-! ## Initial and terminal types, characterized

Uniqueness is pointwise (`∀ a, g a = f a`), so no `funext` is needed; `isInitial_iff_unique_eq`
and `isTerminal_iff_unique_eq` (in `Potentiality.Extensional`) show that with `funext` this is the
same as equality of maps.
Universe `v` is the level of the test types `X`; every result holds for every `v`.
-/

/-- For every `X : Sort v` there is a map `A → X`, and any two such maps agree pointwise. -/
def IsInitial.{w} (A : Sort u) : Prop :=
  ∀ X : Sort w, ∃ f : A → X, ∀ g : A → X, ∀ a, g a = f a

/-- `IsInitial A` unfolds to its defining statement. -/
theorem isInitial_def.{w} (A : Sort u) :
    IsInitial.{u, w} A = ∀ X : Sort w, ∃ f : A → X, ∀ g : A → X, ∀ a, g a = f a := rfl

/-- For every `X : Sort v` there is a map `X → T`, and any two such maps agree pointwise. -/
def IsTerminal.{w} (T : Sort u) : Prop :=
  ∀ X : Sort w, ∃ f : X → T, ∀ g : X → T, ∀ x, g x = f x

/-- `IsTerminal T` unfolds to its defining statement. -/
theorem isTerminal_def.{w} (T : Sort u) :
    IsTerminal.{u, w} T = ∀ X : Sort w, ∃ f : X → T, ∀ g : X → T, ∀ x, g x = f x := rfl

/-- A type is initial iff it is empty. -/
theorem isInitial_iff.{w} (A : Sort u) : IsInitial.{u, w} A ↔ (A → False) :=
  ⟨fun h a => let ⟨f, _⟩ := h PEmpty.{w}; (nomatch f a),
   fun h _ => ⟨fun a => (h a).elim, fun _ a => (h a).elim⟩⟩

/-- A type is terminal iff it is an inhabited subsingleton. -/
theorem isTerminal_iff.{w} (T : Sort u) :
    IsTerminal.{u, w} T ↔ Nonempty T ∧ Subsingleton T :=
  ⟨fun h =>
    let ⟨f, hf⟩ := h PUnit.{w}
    ⟨⟨f PUnit.unit⟩,
     ⟨fun t₁ t₂ => (hf (fun _ => t₁) PUnit.unit).trans (hf (fun _ => t₂) PUnit.unit).symm⟩⟩,
   fun ⟨⟨t⟩, ⟨hs⟩⟩ _ => ⟨fun _ => t, fun _ _ => hs _ _⟩⟩

/-- `Empty` is initial. -/
theorem isInitial_empty.{w} : IsInitial.{_, w} Empty :=
  (isInitial_iff Empty).2 fun e => nomatch e

/-- `Unit` is terminal. -/
theorem isTerminal_unit.{w} : IsTerminal.{_, w} Unit :=
  (isTerminal_iff Unit).2 ⟨⟨()⟩, ⟨fun () () => rfl⟩⟩

/-- Every initial type is isomorphic to `Empty`. -/
def isoEmptyOfIsInitial.{w} {A : Sort u} (h : IsInitial.{u, w} A) : Iso A Empty :=
  have hA := (isInitial_iff A).1 h
  ⟨fun a => (hA a).elim, (fun e => nomatch e), fun a => (hA a).elim, (fun e => nomatch e)⟩

/-- A type isomorphic to `Empty` is initial. -/
theorem isInitial_of_iso_empty.{w} {A : Sort u} (i : Iso A Empty) : IsInitial.{u, w} A :=
  (isInitial_iff A).2 fun a => nomatch i.toFun a

/-- Every terminal type, given a point, is isomorphic to `Unit`. -/
def isoUnitOfIsTerminal.{w} {T : Sort u} (h : IsTerminal.{u, w} T) (t : T) : Iso T Unit :=
  have hs := ((isTerminal_iff T).1 h).2
  ⟨fun _ => (), fun _ => t, fun t' => @Subsingleton.elim _ hs t t', fun () => rfl⟩

/-- Every terminal type is isomorphic to `Unit`. -/
theorem nonempty_iso_unit_of_isTerminal.{w} {T : Sort u} (h : IsTerminal.{u, w} T) :
    Nonempty (Iso T Unit) :=
  ((isTerminal_iff T).1 h).1.elim fun t => ⟨isoUnitOfIsTerminal h t⟩

/-- A type isomorphic to `Unit` is terminal. -/
theorem isTerminal_of_iso_unit.{w} {T : Sort u} (i : Iso T Unit) : IsTerminal.{u, w} T :=
  (isTerminal_iff T).2
    ⟨⟨i.invFun ()⟩,
     ⟨fun t₁ t₂ => (i.left_inv t₁).symm.trans
        ((congrArg i.invFun (rfl : i.toFun t₁ = i.toFun t₂)).trans (i.left_inv t₂))⟩⟩

/-- On `Prop`: `p` is initial iff `¬ p`. -/
theorem isInitial_prop_iff.{w} (p : Prop) : IsInitial.{0, w} p ↔ ¬ p := isInitial_iff p

/-- On `Prop`: `p` is terminal iff `p`. -/
theorem isTerminal_prop_iff.{w} (p : Prop) : IsTerminal.{0, w} p ↔ p :=
  (isTerminal_iff p).trans ⟨fun ⟨⟨hp⟩, _⟩ => hp, fun hp => ⟨⟨hp⟩, ⟨fun _ _ => rfl⟩⟩⟩

/-! ## Maps `Empty → Unit` -/

/-- Every map `Empty → Unit` equals `Empty.elim`. -/
theorem empty_to_unit_eq_elim (g : Empty → Unit) : g = Empty.elim := rfl

/-- There is no map `Unit → Empty`. -/
theorem unit_to_empty_imp_false : (Unit → Empty) → False := fun f => nomatch f ()

/-- Every composite `Empty → PLift p → Unit` equals `Empty.elim`. -/
theorem comp_eq_empty_elim (p : Prop) (f : Empty → PLift p) (g : PLift p → Unit) :
    g ∘ f = Empty.elim :=
  empty_to_unit_eq_elim _

/-- `Potential (fun _ : Unit => False)` is isomorphic to `Empty`. -/
def false_potential_iso_empty : Iso (Potential (fun _ : Unit => False)) Empty :=
  ⟨fun s => s.2.elim, (fun e => nomatch e), fun s => s.2.elim, (fun e => nomatch e)⟩

/-- `Subtype.val` precomposed with `Empty ≅ Potential (fun _ : Unit => False)` is `Empty.elim`. -/
theorem val_comp_iso_eq_empty_elim :
    (fun e => (false_potential_iso_empty.invFun e).val) = (Empty.elim : Empty → Unit) :=
  empty_to_unit_eq_elim _

/-! ## Double negation -/

/-- `(∀ p, ¬¬p ↔ p) ↔ (∀ p, p ∨ ¬ p)`. No axioms. -/
theorem not_not_iff_self_iff_em : (∀ p : Prop, (¬¬ p ↔ p)) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h (p ∨ ¬ p)).1 fun hn => hn (Or.inr fun hp => hn (Or.inl hp)),
   fun em p => ⟨fun hnn => (em p).elim id fun hn => (hnn hn).elim, fun hp hn => hn hp⟩⟩

/-! ## The outward order and the refinement order -/

/-- Every `r : Prop` that `Y` maps to, `X` maps to. -/
def Outward (X : Sort u) (Y : Sort v) : Prop := ∀ r : Prop, (Y → r) → (X → r)

/-- `Outward X Y` unfolds to `∀ r : Prop, (Y → r) → (X → r)`. -/
theorem outward_def (X : Sort u) (Y : Sort v) :
    Outward X Y = ∀ r : Prop, (Y → r) → (X → r) := rfl

/-- `Outward X Y ↔ (X → Nonempty Y)`. -/
theorem outward_iff (X : Sort u) (Y : Sort v) : Outward X Y ↔ (X → Nonempty Y) :=
  ⟨fun h => h (Nonempty Y) fun y => ⟨y⟩, fun h _ g x => (h x).elim g⟩

/-- On `Prop`, `Outward p q ↔ (p → q)`: the outward order is the reverse of implication. -/
theorem outward_prop_iff (p q : Prop) : Outward p q ↔ (p → q) :=
  (outward_iff p q).trans ⟨fun h hp => (h hp).elim id, fun h hp => ⟨h hp⟩⟩

/-- `False` is outward-above every `q : Prop`. -/
theorem outward_false (q : Prop) : Outward False q := fun _ _ h => h.elim

/-- Every `p : Prop` is outward-above `True`. -/
theorem outward_true (p : Prop) : Outward p True := fun _ g _ => g trivial

/-- The outward-greatest types are exactly the empty ones. -/
theorem forall_outward_iff (X : Sort u) : (∀ q : Prop, Outward X q) ↔ (X → False) :=
  ⟨fun h => h False False id, fun hx _ _ _ x => (hx x).elim⟩

/-- `Empty` is outward-above every type. -/
theorem outward_empty (Y : Sort v) : Outward Empty Y := fun _ _ e => nomatch e

/-- Every type is outward-above `Unit`. -/
theorem outward_unit (X : Sort u) : Outward X Unit := fun _ g _ => g ()

/-- `Unit` is outward-above `Y` iff `Y` is inhabited. -/
theorem outward_unit_iff (Y : Sort v) : Outward Unit Y ↔ Nonempty Y :=
  (outward_iff Unit Y).trans ⟨fun h => h (), fun h _ => h⟩

/-- Refinement precomposes maps of every sort: `Refines P Q` turns `Potential Q → Z`
into `Potential P → Z`. -/
def refines_precomp {α : Sort u} {P Q : α → Prop} (h : Refines P Q) {Z : Sort v}
    (g : Potential Q → Z) : Potential P → Z :=
  fun s => g ⟨s.val, h s.val s.property⟩

/-- Refinement implies the reverse outward order on potentials. -/
theorem outward_of_refines {α : Sort u} {P Q : α → Prop} (h : Refines P Q) :
    Outward (Potential P) (Potential Q) :=
  fun _ g => refines_precomp h g

/-- On potentials, the outward order sees only inhabitation:
`Outward (Potential P) (Potential Q) ↔ ((∃ x, P x) → ∃ x, Q x)`. -/
theorem outward_potential_iff {α : Sort u} (P Q : α → Prop) :
    Outward (Potential P) (Potential Q) ↔ ((∃ x, P x) → ∃ x, Q x) :=
  (outward_iff _ _).trans
    ⟨fun h ⟨x, hx⟩ => (h ⟨x, hx⟩).elim fun s => ⟨s.val, s.property⟩,
     fun h s => let ⟨y, hy⟩ := h ⟨s.val, s.property⟩; ⟨⟨y, hy⟩⟩⟩

/-- The outward order does not reflect refinement. -/
theorem not_forall_outward_imp_refines :
    ¬ ∀ P Q : Bool → Prop, Outward (Potential P) (Potential Q) → Refines P Q :=
  fun h => Bool.noConfusion
    (h (· = true) (· = false) (fun _ g _ => g ⟨false, rfl⟩) true rfl)

/-- `Potential (fun _ => False)` is outward-above every `q : Prop`. -/
theorem outward_potential_false {α : Sort u} (q : Prop) :
    Outward (Potential (fun _ : α => False)) q :=
  (forall_outward_iff _).2 (fun s => s.property) q

/-- Every potential on `α` is outward-above `Potential (fun _ : α => True)`. -/
theorem outward_potential_true {α : Sort u} (P : α → Prop) :
    Outward (Potential P) (Potential (fun _ : α => True)) :=
  outward_of_refines (refines_true P)

/-! ## The arrow under negation

Negation acts on implications contravariantly by core's `mt : (a → b) → ¬b → ¬a`, sending an
arrow `p → q` to `¬q → ¬p`. A pair `(p, q)` is swapped by negation when `¬q = p` and `¬p = q`.
-/

/-- `(p, q)` is swapped by negation iff `q = ¬p` and `¬¬p = p`. -/
theorem swapped_iff (p q : Prop) : ((¬ q) = p ∧ (¬ p) = q) ↔ (q = ¬ p ∧ (¬¬ p) = p) :=
  ⟨fun ⟨e₁, e₂⟩ => ⟨e₂.symm, by subst e₂; exact e₁⟩,
   fun ⟨e, hs⟩ => by subst e; exact ⟨hs, rfl⟩⟩

/-- `(p, q)` is swapped by negation up to `↔` iff `q ↔ ¬p` and `¬¬p ↔ p`. No axioms. -/
theorem iff_swapped_iff (p q : Prop) : ((¬ q ↔ p) ∧ (¬ p ↔ q)) ↔ ((q ↔ ¬ p) ∧ (¬¬ p ↔ p)) :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.symm, ⟨fun hnn => h₁.1 fun hq => hnn (h₂.2 hq), fun hp hn => hn hp⟩⟩,
   fun ⟨e, s⟩ => ⟨⟨fun hnq => s.1 fun hnp => hnq (e.2 hnp), fun hp hq => e.1 hq hp⟩, e.symm⟩⟩

/-- Among pairs swapped by negation up to `↔`, those with an arrow `p → q` are exactly
`(False, True)` up to `↔`. No axioms. -/
theorem iff_swapped_with_arrow_iff (p q : Prop) :
    ((p → q) ∧ (¬ q ↔ p) ∧ (¬ p ↔ q)) ↔ ((p ↔ False) ∧ (q ↔ True)) :=
  ⟨fun ⟨h, _, e₂⟩ =>
    have hnp : ¬ p := fun hp => e₂.2 (h hp) hp
    ⟨⟨hnp, False.elim⟩, ⟨fun _ => trivial, fun _ => e₂.1 hnp⟩⟩,
   fun ⟨hp, hq⟩ => ⟨fun x => (hp.1 x).elim,
     ⟨fun hnq => (hnq (hq.2 trivial)).elim, fun x => (hp.1 x).elim⟩,
     ⟨fun _ => hq.2 trivial, fun _ x => hp.1 x⟩⟩⟩

/-- `mt` sends the arrow `False → True` to `¬True → ¬False`, again `False → True` up to `↔`.
No axioms. -/
theorem mt_false_true_iff : (¬ True → ¬ False) ↔ (False → True) :=
  ⟨fun _ _ => trivial, fun _ _ h => h⟩

/-- `(True, False)` is also swapped by negation up to `↔`, but carries no arrow. No axioms. -/
theorem true_false_iff_swapped_no_arrow :
    ((¬ False ↔ True) ∧ (¬ True ↔ False)) ∧ ¬ (True → False) :=
  ⟨⟨⟨fun _ => trivial, fun _ h => h⟩, ⟨fun h => h trivial, False.elim⟩⟩, fun h => h trivial⟩

/-- Negation carries `p → q` to `Outward (¬ q) (¬ p)`. -/
theorem outward_not_of_imp {p q : Prop} (h : p → q) : Outward (¬ q) (¬ p) :=
  (outward_prop_iff _ _).2 (mt h)

/-! ## The same on types: `X ↦ (X → Empty)` -/

/-- `Empty → Empty` is inhabited, and any two of its maps agree at every point. No axioms. -/
theorem empty_fun_empty_ext_unique :
    Nonempty (Empty → Empty) ∧ ∀ (f g : Empty → Empty) (e : Empty), f e = g e :=
  ⟨⟨id⟩, fun _ _ e => nomatch e⟩

/-- `Unit → Empty` is isomorphic to `Empty`. -/
def unit_fun_empty_iso_empty : Iso (Unit → Empty) Empty :=
  ⟨fun f => f (), fun e _ => e, fun _ => rfl, fun _ => rfl⟩

/-- Precomposing with `Empty.elim : Empty → Unit` sends `Unit → Empty` to `Empty → Empty`; read
through `unit_fun_empty_iso_empty` and the map `Empty → Empty` to `Unit`, it is again
`Empty.elim : Empty → Unit`. No axioms. -/
theorem precomp_elim_eq_elim_ext :
    (fun e : Empty => (fun _ : Empty → Empty => ())
        ((unit_fun_empty_iso_empty.invFun e) ∘ (Empty.elim : Empty → Unit)))
      = (Empty.elim : Empty → Unit) := rfl

/-- A terminal proposition is isomorphic to `Unit`, with no point supplied. -/
def isoUnitOfIsTerminalProp.{w} {T : Prop} (h : IsTerminal.{0, w} T) : Iso T Unit :=
  have hT : T := ((isTerminal_iff T).1 h).1.elim id
  ⟨fun _ => (), fun _ => hT, fun _ => rfl, fun () => rfl⟩

/-- The outward order on potentials implies refinement for all predicates on `α` iff `α` is a
subsingleton. -/
theorem outward_imp_refines_iff_subsingleton {α : Sort u} :
    (∀ P Q : α → Prop, Outward (Potential P) (Potential Q) → Refines P Q) ↔ Subsingleton α :=
  ⟨fun h => ⟨fun x y =>
      (h (· = x) (· = y)
        ((outward_potential_iff _ _).2 fun _ => ⟨y, rfl⟩) x rfl).symm.symm⟩,
   fun ⟨hs⟩ P Q ho x hx =>
     let ⟨y, hy⟩ := (outward_potential_iff P Q).1 ho ⟨x, hx⟩
     hs y x ▸ hy⟩

/-- On `Bool`, `(· = true)` and `(· = false)` are outward-equivalent and neither refines the other. -/
theorem bool_outward_equiv_not_refines :
    Outward (Potential (· = true)) (Potential (· = false)) ∧
    Outward (Potential (· = false)) (Potential (· = true)) ∧
    ¬ Refines (· = true) (· = false) ∧ ¬ Refines (· = false) (· = true) :=
  ⟨fun _ g _ => g ⟨false, rfl⟩, fun _ g _ => g ⟨true, rfl⟩,
   fun h => Bool.noConfusion (h true rfl), fun h => Bool.noConfusion (h false rfl)⟩

/-- If `X ↦ (X → Empty)` swaps `X` and `Y` up to isomorphism and there is a map `X → Y`, then
`X ≅ Empty`. -/
theorem type_swapped_with_arrow_iso_empty {X Y : Type}
    (_i : Iso (Y → Empty) X) (j : Iso (X → Empty) Y) (f : X → Y) :
    Nonempty (Iso X Empty) :=
  ⟨⟨fun x => j.invFun (f x) x, (fun e => nomatch e),
    (fun x => nomatch (j.invFun (f x) x)), (fun e => nomatch e)⟩⟩

/-- Under the same hypotheses, `Y` is inhabited, and any two of its elements correspond under `j`
to maps that agree at every point. No axioms. -/
theorem type_swapped_with_arrow_unit_ext {X Y : Type}
    (_i : Iso (Y → Empty) X) (j : Iso (X → Empty) Y) (f : X → Y) :
    Nonempty Y ∧ ∀ (y₁ y₂ : Y) (x : X), j.invFun y₁ x = j.invFun y₂ x :=
  have hx : X → Empty := fun x => j.invFun (f x) x
  ⟨⟨j.toFun hx⟩, fun _ _ x => nomatch hx x⟩

end Potentiality
