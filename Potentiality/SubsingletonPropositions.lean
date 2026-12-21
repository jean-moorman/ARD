import Potentiality.«06_EveryTypeLiesBetweenEmptyAndUnit»

/-!
# Paper I's uses of proof irrelevance, isolated

Lean identifies any two proofs of a proposition definitionally. Paper I uses this in a few places:
`Subtype.val` is injective (00), `True ≅ Unit` (03), a proposition is terminal iff it holds (04),
`PLift p ≅ Unit` iff `p` (06), every proposition is `≅ Empty` or `≅ Unit` iff excluded
middle (06), and the total quotient maps to `Nonempty` (02). Here the one fact used is isolated as a lemma (`prop_subsingleton`: the proofs of a
proposition form a subsingleton), and each result is stated for an arbitrary *subsingleton type*
(a type any two of whose elements are equal), so that it holds wherever propositions are
subsingletons, whether or not their proofs are definitionally equal.

* A family's first projection is injective iff every fibre is a subsingleton
  (`psigma_fst_injective_iff`); `Potential P` is the case of the fibres `P x`
  (`potential_val_injective'`), and `Σ _ : Unit, Bool` fails it because `Bool` is not one
  (`psigma_unit_bool_fst_not_injective`).
* A subsingleton type is terminal iff it is inhabited (`isTerminal_iff_nonempty_of_subsingleton`),
  isomorphic to `Unit` iff inhabited (`nonempty_iso_unit_iff_of_subsingleton`), and given a point
  it is isomorphic to `Unit` (`isoUnitOfSubsingleton`).
* Every subsingleton type is isomorphic to `Empty` or to `Unit` iff excluded middle holds
  (`subsingleton_iso_empty_or_unit_iff_em`).

No axioms.
-/

namespace Potentiality

universe u v

/-- A type any two of whose elements are equal. -/
def IsSubsingleton (S : Sort u) : Prop := ∀ a b : S, a = b

theorem isSubsingleton_def (S : Sort u) : IsSubsingleton S = ∀ a b : S, a = b := rfl

/-- **The one use of definitional proof irrelevance:** the proofs of a proposition form a
subsingleton. -/
theorem prop_subsingleton (p : Prop) : IsSubsingleton p := fun _ _ => rfl

/-- `PLift p` is a subsingleton, from `prop_subsingleton`. -/
theorem plift_subsingleton (p : Prop) : IsSubsingleton (PLift p) :=
  fun ⟨a⟩ ⟨b⟩ => congrArg PLift.up (prop_subsingleton p a b)

/-! ## Injectivity of the first projection -/

/-- The first projection of `(x : α) ×' S x` is injective iff every fibre `S x` is a
subsingleton. -/
theorem psigma_fst_injective_iff {α : Sort u} (S : α → Sort v) :
    (∀ a b : (x : α) ×' S x, a.1 = b.1 → a = b) ↔ ∀ x, IsSubsingleton (S x) :=
  ⟨fun h x s t => eq_of_heq (PSigma.mk.inj (h ⟨x, s⟩ ⟨x, t⟩ rfl)).2,
   fun h ⟨x, s⟩ ⟨y, t⟩ e => by
     cases e
     exact congrArg (PSigma.mk x) (h x s t)⟩

/-- `Potential P` is the case of subsingleton fibres: its first projection is injective. The
fibres `P x` are subsingletons by `prop_subsingleton`. -/
theorem potential_val_injective' {α : Sort u} (P : α → Prop) {a b : Potential P}
    (h : a.val = b.val) : a = b :=
  match a, b, h with
  | ⟨x, s⟩, ⟨_, t⟩, rfl => congrArg (Subtype.mk x) (prop_subsingleton (P x) s t)

/-- The first projection of `Σ' _ : Unit, Bool` is not injective: `Bool` is not a
subsingleton. -/
theorem psigma_unit_bool_fst_not_injective :
    ¬ ∀ a b : (_ : Unit) ×' Bool, a.1 = b.1 → a = b :=
  fun h => Bool.noConfusion ((psigma_fst_injective_iff (fun _ : Unit => Bool)).1 h () true false)

/-! ## Terminal subsingletons -/

/-- A subsingleton type is terminal iff it is inhabited. -/
theorem isTerminal_iff_nonempty_of_subsingleton.{w} {S : Sort u} (hS : IsSubsingleton S) :
    IsTerminal.{u, w} S ↔ Nonempty S :=
  (isTerminal_iff S).trans ⟨fun h => h.1, fun h => ⟨h, ⟨hS⟩⟩⟩

/-- A subsingleton type with a point is isomorphic to `Unit`. -/
def isoUnitOfSubsingleton {S : Sort u} (hS : IsSubsingleton S) (s : S) : Iso S Unit :=
  ⟨fun _ => (), fun _ => s, fun t => hS s t, fun () => rfl⟩

/-- A subsingleton type is isomorphic to `Unit` iff it is inhabited. -/
theorem nonempty_iso_unit_iff_of_subsingleton {S : Sort u} (hS : IsSubsingleton S) :
    Nonempty (Iso S Unit) ↔ Nonempty S :=
  ⟨fun ⟨i⟩ => ⟨i.invFun ()⟩, fun ⟨s⟩ => ⟨isoUnitOfSubsingleton hS s⟩⟩

/-- The Prop cases (04, 06), recovered: a proposition is terminal iff it holds, and `PLift p ≅
Unit` iff `p`. -/
theorem isTerminal_prop_iff'.{w} (p : Prop) : IsTerminal.{0, w} p ↔ p :=
  (isTerminal_iff_nonempty_of_subsingleton (prop_subsingleton p)).trans
    ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

theorem plift_iso_unit_iff' (p : Prop) : Nonempty (Iso (PLift p) Unit) ↔ p :=
  (nonempty_iso_unit_iff_of_subsingleton (plift_subsingleton p)).trans
    ⟨fun ⟨⟨h⟩⟩ => h, fun h => ⟨⟨h⟩⟩⟩

/-- `True ≅ Unit`, from `prop_subsingleton`. -/
def true_iso_unit' : Iso True Unit := isoUnitOfSubsingleton (prop_subsingleton True) trivial

/-- `Quot (fun _ _ : α => True) → Nonempty α` (module 02), with the identification of the
images obtained from `prop_subsingleton`. -/
theorem nonempty_of_quot_total' {α : Sort u} : Quot (fun _ _ : α => True) → Nonempty α :=
  Quot.lift (fun a => ⟨a⟩) (fun a b _ => prop_subsingleton (Nonempty α) ⟨a⟩ ⟨b⟩)

/-! ## The two-valued collapse of subsingletons is excluded middle -/

/-- **Every subsingleton type is isomorphic to `Empty` or to `Unit` iff excluded middle holds.**
The forward direction uses `plift_subsingleton`. -/
theorem subsingleton_iso_empty_or_unit_iff_em :
    (∀ S : Type, IsSubsingleton S → Nonempty (Iso S Empty) ∨ Nonempty (Iso S Unit)) ↔
      ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h (PLift p) (plift_subsingleton p)).elim
      (fun e => Or.inr fun hp => ((nonempty_iso_empty_iff _).1 e) ⟨hp⟩)
      (fun u => Or.inl ((plift_iso_unit_iff' p).1 u)),
   fun em S hS => (em (Nonempty S)).elim
      (fun hn => Or.inr ((nonempty_iso_unit_iff_of_subsingleton hS).2 hn))
      (fun hn => Or.inl ((nonempty_iso_empty_iff S).2 fun s => hn ⟨s⟩))⟩

end Potentiality
