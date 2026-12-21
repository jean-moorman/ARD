import Potentiality.«06_EveryTypeLiesBetweenEmptyAndUnit»

/-!
# What `propext` and `funext` add to 00–06

No named declaration of modules 00–06 uses an axiom (Lean's generated, unused `Iso.mk.injEq`
aside). Each statement below involves an *equality* of propositions (which needs `propext`), of
functions (which needs `Quot.sound`, through `funext`), or of elements of a quotient (which needs
`Quot.sound` directly). Each has an axiom-free counterpart in 00–04, named in its docstring: `↔`
in place of equality of propositions, agreement at every point in place of equality of
functions; for the quotient, the weaker fact that maps built by `Quot.lift` are constant.

The names are those under which these statements were first proved; later papers cite some of
them (`swapped_with_arrow_iff`, `eq_false_or_eq_true_iff_em`, `not_not_eq_iff_em`,
`empty_fun_empty_iso_unit`).
-/

namespace Potentiality

universe u v

/-- If `Subtype.val : Potential P → α` is surjective, then `P = fun _ => True`. Equality form of `forall_of_val_surjective` (module 00); uses `propext` and `funext`. -/
theorem pred_eq_true_of_val_surjective {α : Sort u} (P : α → Prop)
    (h : ∀ y : α, ∃ s : Potential P, s.val = y) : P = fun _ => True :=
  funext fun y => propext ⟨fun _ => trivial, fun _ => let ⟨s, hs⟩ := h y; hs ▸ s.property⟩

/-- A predicate refined by every predicate equals `fun _ => True`. Equality form of `forall_of_forall_refines` (module 01); uses `propext` and `funext`. -/
theorem eq_true_of_forall_refines {α : Sort u} (Q : α → Prop) (h : ∀ P, Refines P Q) :
    Q = fun _ => True :=
  funext fun x => propext ⟨fun _ => trivial, fun _ => h (fun _ => True) x trivial⟩

/-- Every endomap is `id` iff `α` is a subsingleton. Equality form of `forall_apply_eq_self_iff_subsingleton` (module 02); uses `funext`. -/
theorem forall_eq_id_iff_subsingleton {α : Sort u} :
    (∀ f : α → α, f = id) ↔ Subsingleton α :=
  ⟨fun h => ⟨fun x y => congrFun (h fun _ => x) y⟩,
   fun ⟨h⟩ f => funext fun x => h (f x) x⟩

/-- `Quot (fun _ _ : α => True)` is a subsingleton. Its axiom-free counterpart, the weaker
`quot_total_lift_eq` (module 02), says only that maps built by `Quot.lift` are constant; uses
`Quot.sound`. -/
theorem quot_total_subsingleton (α : Sort u) : Subsingleton (Quot fun _ _ : α => True) :=
  ⟨fun s t => Quot.ind (β := fun s => s = t)
    (fun a => Quot.ind (β := fun t => Quot.mk _ a = t) (fun _ => Quot.sound trivial) t) s⟩

/-- If `α` is empty, `Nonempty α = False`. Equality form of `nonempty_iff_false_of_empty` (module 03); uses `propext`. -/
theorem nonempty_eq_false {α : Sort u} (h : α → False) : Nonempty α = False :=
  propext ⟨fun ⟨a⟩ => h a, False.elim⟩

/-- If `α` is inhabited, `Nonempty α = True`. Equality form of `nonempty_iff_true_of_point` (module 03); uses `propext`. -/
theorem nonempty_eq_true {α : Sort u} (a : α) : Nonempty α = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨a⟩⟩

/-- Any two predicates on `Empty` are equal. Equality form of `empty_pred_iff` (module 03); uses `funext`. -/
theorem empty_pred_eq (P Q : Empty → Prop) : P = Q := funext fun x => nomatch x

/-- `(∀ p, p = False ∨ p = True) ↔ (∀ p, p ∨ ¬ p)`. Equality form of `iff_false_or_iff_true_iff_em` (module 03); uses `propext`. -/
theorem eq_false_or_eq_true_iff_em :
    (∀ p : Prop, p = False ∨ p = True) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h p).elim (fun e => Or.inr (cast e)) (fun e => Or.inl (cast e.symm trivial)),
   fun em p => (em p).elim (fun hp => Or.inr (propext ⟨fun _ => trivial, fun _ => hp⟩))
                           (fun hn => Or.inl (propext ⟨hn, False.elim⟩))⟩

/-- `¬ (p ≠ False ∧ p ≠ True)`. Equality form of `not_neither_iff_false_nor_iff_true` (module 03); uses `propext`. -/
theorem not_ne_false_and_ne_true (p : Prop) : ¬ (p ≠ False ∧ p ≠ True) :=
  fun ⟨hf, ht⟩ =>
    have hnp : ¬ p := fun hp => ht (propext ⟨fun _ => trivial, fun _ => hp⟩)
    hf (propext ⟨hnp, False.elim⟩)

/-- `¬¬ (p = False ∨ p = True)`. Equality form of `not_not_iff_false_or_iff_true` (module 03); uses `propext`. -/
theorem not_not_eq_false_or_eq_true (p : Prop) : ¬¬ (p = False ∨ p = True) :=
  fun h => not_ne_false_and_ne_true p ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩

/-- If every proposition `p` with `(¬¬p) = p` equals `False` or `True`, then every proposition is
refuted or doubly refuted (weak excluded middle). Equality form of `stable_iff_false_or_true_imp_wem` (module 03); uses `propext`. -/
theorem stable_eq_false_or_true_imp_wem
    (h : ∀ p : Prop, (¬¬ p) = p → p = False ∨ p = True) : ∀ q : Prop, ¬ q ∨ ¬¬ q :=
  fun q => (h (¬ q) (propext not_not_not)).elim
    (fun e => Or.inr fun hn => cast e hn)
    (fun e => Or.inl (cast e.symm trivial))

/-- There is exactly one map `Empty → X`. Equality form of `exists_unique_map_from_empty_ext` (module 04); uses `funext`. -/
theorem exists_unique_map_from_empty {X : Sort u} : ∃ f : Empty → X, ∀ g, g = f :=
  ⟨(fun e => nomatch e), fun _ => funext (fun e => nomatch e)⟩

/-- With `funext`, pointwise uniqueness is uniqueness of maps. Equality form of `IsInitial` (module 04); uses `funext`. -/
theorem isInitial_iff_unique_eq.{w} (A : Sort u) :
    IsInitial.{u, w} A ↔ ∀ X : Sort w, ∃ f : A → X, ∀ g : A → X, g = f :=
  ⟨fun h X => let ⟨f, hf⟩ := h X; ⟨f, fun g => funext (hf g)⟩,
   fun h X => let ⟨f, hf⟩ := h X; ⟨f, fun g a => congrFun (hf g) a⟩⟩

/-- With `funext`, pointwise uniqueness is uniqueness of maps. Equality form of `IsTerminal` (module 04); uses `funext`. -/
theorem isTerminal_iff_unique_eq.{w} (T : Sort u) :
    IsTerminal.{u, w} T ↔ ∀ X : Sort w, ∃ f : X → T, ∀ g : X → T, g = f :=
  ⟨fun h X => let ⟨f, hf⟩ := h X; ⟨f, fun g => funext (hf g)⟩,
   fun h X => let ⟨f, hf⟩ := h X; ⟨f, fun g x => congrFun (hf g) x⟩⟩

/-- `(∀ p, (¬¬p) = p) ↔ (∀ p, p ∨ ¬ p)`. Equality form of `not_not_iff_self_iff_em` (module 04); uses `propext`. -/
theorem not_not_eq_iff_em :
    (∀ p : Prop, (¬¬ p) = p) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => cast (h (p ∨ ¬ p)) fun hn => hn (Or.inr fun hp => hn (Or.inl hp)),
   fun em p => propext ⟨fun hnn => (em p).elim id fun hn => (hnn hn).elim,
                        fun hp hn => hn hp⟩⟩

/-- Among pairs swapped by negation, those with an arrow `p → q` are exactly `(False, True)`. Equality form of `iff_swapped_with_arrow_iff` (module 04); uses `propext`. -/
theorem swapped_with_arrow_iff (p q : Prop) :
    ((p → q) ∧ (¬ q) = p ∧ (¬ p) = q) ↔ (p = False ∧ q = True) :=
  ⟨fun ⟨h, _, e₂⟩ =>
    have hnp : ¬ p := fun hp => cast e₂.symm (h hp) hp
    have hq : q := cast e₂ hnp
    ⟨propext ⟨hnp, False.elim⟩, propext ⟨fun _ => trivial, fun _ => hq⟩⟩,
   fun ⟨hp, hq⟩ => by subst hp; subst hq; exact ⟨False.elim, not_true_eq_false, not_false_eq_true⟩⟩

/-- `mt` sends the arrow `False → True` to an arrow `¬True → ¬False`, i.e. again `False → True`. Equality form of `mt_false_true_iff` (module 04); uses `propext`. -/
theorem mt_false_true :
    (¬ True → ¬ False) = (False → True) := by
  rw [not_true_eq_false, not_false_eq_true]

/-- `(True, False)` is also swapped by negation, but carries no arrow. Equality form of `true_false_iff_swapped_no_arrow` (module 04); uses `propext`. -/
theorem true_false_swapped_no_arrow :
    ((¬ False) = True ∧ (¬ True) = False) ∧ ¬ (True → False) :=
  ⟨⟨not_false_eq_true, not_true_eq_false⟩, fun h => h trivial⟩

/-- `Empty → Empty` is isomorphic to `Unit`. Equality form of `empty_fun_empty_ext_unique` (module 04); uses `funext`. -/
def empty_fun_empty_iso_unit : Iso (Empty → Empty) Unit :=
  ⟨fun _ => (), fun _ => Empty.elim, fun _ => funext (fun e => nomatch e), fun () => rfl⟩

/-- Precomposing with `Empty.elim : Empty → Unit` sends `Unit → Empty` to `Empty → Empty`;
through `empty_fun_empty_iso_unit` and `unit_fun_empty_iso_empty` (module 04), that map is again `Empty.elim : Empty → Unit`. Equality form of `precomp_elim_eq_elim_ext` (module 04); uses `Quot.sound`. -/
theorem precomp_elim_eq_elim :
    (fun e : Empty => empty_fun_empty_iso_unit.toFun
        ((unit_fun_empty_iso_empty.invFun e) ∘ (Empty.elim : Empty → Unit)))
      = (Empty.elim : Empty → Unit) :=
  empty_to_unit_eq_elim _

/-- Under the same hypotheses, `Y ≅ Unit`. Equality form of `type_swapped_with_arrow_unit_ext` (module 04); uses `funext`. -/
theorem type_swapped_with_arrow_iso_unit {X Y : Type}
    (_i : Iso (Y → Empty) X) (j : Iso (X → Empty) Y) (f : X → Y) :
    Nonempty (Iso Y Unit) :=
  have hx : X → Empty := fun x => j.invFun (f x) x
  ⟨⟨fun _ => (), fun _ => j.toFun hx,
    fun y => (congrArg j.toFun (funext fun x => nomatch hx x : hx = j.invFun y)).trans (j.right_inv y),
    fun () => rfl⟩⟩

end Potentiality
