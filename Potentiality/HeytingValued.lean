import Potentiality.«06_EveryTypeLiesBetweenEmptyAndUnit»

/-!
# Paper I's core, for truth values in any Heyting algebra

Paper I's predicates take values in `Prop`. Here they take values in an arbitrary Heyting
algebra `H` (`HeytingAlg`: a preorder with `⊥`, `⊤`, meets, joins and an implication right
adjoint to the meet, all stated with `≤`, so that no equality of truth values is needed). The
core of Paper I is proved once for every such `H`, and specializes to `Prop` (`HeytingAlg.prop`,
which is Paper I) and to `Bool` (`HeytingAlg.bool`, the classical case, where the spectrum of
truth values collapses to two).

* **The outward order is the reverse of refinement** on truth values: `Outward p q` (every `r`
  that `q` entails, `p` entails: `p` is outward-above `q`) iff `p ≤ q` (`outward_iff_le`); for `Prop` this is
  `Potentiality.outward_prop_iff`.
* **Negation** `¬p := p ⇒ ⊥` reverses `≤` (`neg_le_neg`), `p ≤ ¬¬p` (`le_neg_neg`), `¬¬¬p ≈ ¬p`
  (`neg_neg_neg`), and `¬¬(p ⊔ ¬p) ≈ ⊤` (`neg_neg_em`).
* **No fixed truth value** unless the algebra is trivial: `p ≈ ¬p` gives `⊤ ≤ ⊥`
  (`top_le_bot_of_eqv_neg`); for `Prop`, `Distinction.not_iff_not_self`.
* **The fixed arrow:** the pairs swapped by negation that carry an arrow `p ≤ q` are exactly
  `(⊥, ⊤)` (`swapped_with_arrow_iff`); for `Prop`, `Potentiality.iff_swapped_with_arrow_iff`.
* **Incompatibility-entailment is refinement into `¬¬`** for `H`-valued predicates
  (`incompatEntails_iff`); for `Prop`, `Potentiality.incompatEntails_iff`.
* **Excluded middle** `p ⊔ ¬p ≈ ⊤` holds for every `p` iff double negation elimination does
  (`em_iff_dne`); it holds in `Bool` (`bool_em`), whose truth values are exactly `⊥` and `⊤`
  (`bool_bot_or_top`). For `Prop` it is equivalent to `∀ p, p ∨ ¬ p` (`prop_em_iff`), which is not
  provable.

No axioms. The structure is external (an algebra in Lean); "every Heyting algebra" covers the
internal truth values of a topos only through the standard semantics, not as a theorem here.
-/

namespace Potentiality

universe u v

/-- A Heyting algebra up to its order: a preorder with least and greatest elements, meets, joins
and an implication right adjoint to the meet. -/
structure HeytingAlg (H : Type u) where
  le : H → H → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  bot : H
  top : H
  inf : H → H → H
  sup : H → H → H
  imp : H → H → H
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le a b → le a c → le a (inf b c)
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  le_imp_iff : ∀ a b c, le (inf a b) c ↔ le a (imp b c)

namespace HeytingAlg

variable {H : Type u} (K : HeytingAlg H)

/-- Equivalence: `≤` both ways. -/
def Eqv (a b : H) : Prop := K.le a b ∧ K.le b a

/-- Negation: implication into `⊥`. -/
def neg (a : H) : H := K.imp a K.bot

theorem eqv_def (a b : H) : K.Eqv a b = (K.le a b ∧ K.le b a) := rfl
theorem neg_def (a : H) : K.neg a = K.imp a K.bot := rfl

/-! ## The outward order on truth values -/

/-- `Outward p q`: every `r` entailed by `q` is entailed by `p`. -/
def Outward (p q : H) : Prop := ∀ r, K.le q r → K.le p r

theorem outward_def (p q : H) : K.Outward p q = ∀ r, K.le q r → K.le p r := rfl

/-- The outward order is the reverse of refinement: `Outward p q ↔ p ≤ q`. -/
theorem outward_iff_le (p q : H) : K.Outward p q ↔ K.le p q :=
  ⟨fun h => h q (K.le_refl q), fun h _ hr => K.le_trans h hr⟩

/-- `⊥` is outward-above everything, everything is outward-above `⊤`. -/
theorem outward_bot (q : H) : K.Outward K.bot q := (K.outward_iff_le _ _).2 (K.bot_le q)
theorem outward_top (p : H) : K.Outward p K.top := (K.outward_iff_le _ _).2 (K.le_top p)

/-! ## Meets, implication, negation -/

/-- Modus ponens: `(a ⇒ b) ⊓ a ≤ b`. -/
theorem imp_inf_le (a b : H) : K.le (K.inf (K.imp a b) a) b :=
  (K.le_imp_iff _ _ _).2 (K.le_refl _)

theorem inf_comm_le (a b : H) : K.le (K.inf a b) (K.inf b a) :=
  K.le_inf (K.inf_le_right a b) (K.inf_le_left a b)

theorem inf_le_inf {a b c d : H} (h₁ : K.le a b) (h₂ : K.le c d) :
    K.le (K.inf a c) (K.inf b d) :=
  K.le_inf (K.le_trans (K.inf_le_left a c) h₁) (K.le_trans (K.inf_le_right a c) h₂)

/-- `a ⊓ ¬a ≤ ⊥`. -/
theorem inf_neg_le_bot (a : H) : K.le (K.inf a (K.neg a)) K.bot :=
  K.le_trans (K.inf_comm_le a (K.neg a)) (K.imp_inf_le a K.bot)

/-- `¬a ⊓ a ≤ ⊥`. -/
theorem neg_inf_le_bot (a : H) : K.le (K.inf (K.neg a) a) K.bot := K.imp_inf_le a K.bot

/-- `a ≤ ¬¬a`. -/
theorem le_neg_neg (a : H) : K.le a (K.neg (K.neg a)) :=
  (K.le_imp_iff _ _ _).1 (K.inf_neg_le_bot a)

/-- Negation reverses `≤`. -/
theorem neg_le_neg {a b : H} (h : K.le a b) : K.le (K.neg b) (K.neg a) :=
  (K.le_imp_iff _ _ _).1
    (K.le_trans (K.inf_le_inf (K.le_refl (K.neg b)) h) (K.neg_inf_le_bot b))

/-- `¬¬¬a ≈ ¬a`. -/
theorem neg_neg_neg (a : H) : K.Eqv (K.neg (K.neg (K.neg a))) (K.neg a) :=
  ⟨K.neg_le_neg (K.le_neg_neg a), K.le_neg_neg (K.neg a)⟩

/-- If `a ≤ ¬a` then `a ≤ ⊥`. -/
theorem le_bot_of_le_neg {a : H} (h : K.le a (K.neg a)) : K.le a K.bot :=
  K.le_trans (K.le_inf (K.le_refl a) (K.le_refl a)) ((K.le_imp_iff a a K.bot).2 h)

/-- If `a ≤ ⊥` then `⊤ ≤ ¬a`. -/
theorem top_le_neg_of_le_bot {a : H} (h : K.le a K.bot) : K.le K.top (K.neg a) :=
  (K.le_imp_iff _ _ _).1 (K.le_trans (K.inf_le_right K.top a) h)

/-- **`¬¬(a ⊔ ¬a) ≈ ⊤`**: excluded middle is never refuted. -/
theorem neg_neg_em (a : H) : K.Eqv (K.neg (K.neg (K.sup a (K.neg a)))) K.top :=
  have hn : K.le (K.neg (K.sup a (K.neg a))) K.bot :=
    K.le_trans
      (K.le_inf (K.neg_le_neg (K.le_sup_left a (K.neg a)))
        (K.neg_le_neg (K.le_sup_right a (K.neg a))))
      (K.inf_neg_le_bot (K.neg a))
  ⟨K.le_top _, K.top_le_neg_of_le_bot hn⟩

/-- **No fixed truth value** unless `⊤ ≤ ⊥`: if `a ≈ ¬a`, the algebra is trivial. -/
theorem top_le_bot_of_eqv_neg {a : H} (h : K.Eqv a (K.neg a)) : K.le K.top K.bot :=
  have ha : K.le a K.bot := K.le_bot_of_le_neg h.1
  K.le_trans (K.top_le_neg_of_le_bot ha) (K.le_trans h.2 ha)

/-- **The fixed arrow:** the pairs `(p, q)` swapped by negation (`¬q ≈ p`, `¬p ≈ q`) with an
arrow `p ≤ q` are exactly `p ≈ ⊥`, `q ≈ ⊤`. -/
theorem swapped_with_arrow_iff (p q : H) :
    (K.le p q ∧ K.Eqv (K.neg q) p ∧ K.Eqv (K.neg p) q) ↔ (K.Eqv p K.bot ∧ K.Eqv q K.top) :=
  ⟨fun ⟨hpq, _, ⟨hnq, hq⟩⟩ =>
    have hp : K.le p K.bot := K.le_bot_of_le_neg (K.le_trans hpq hq)
    ⟨⟨hp, K.bot_le p⟩, ⟨K.le_top q, K.le_trans (K.top_le_neg_of_le_bot hp) hnq⟩⟩,
   fun ⟨⟨hp, _⟩, ⟨_, hq⟩⟩ =>
    ⟨K.le_trans hp (K.bot_le q),
     ⟨K.le_trans
        (K.le_trans (K.le_inf (K.le_refl (K.neg q)) (K.le_trans (K.le_top _) hq))
          (K.neg_inf_le_bot q))
        (K.bot_le p),
      K.le_trans hp (K.bot_le _)⟩,
     ⟨K.le_trans (K.le_top _) hq, K.le_trans (K.le_top q) (K.top_le_neg_of_le_bot hp)⟩⟩⟩

/-- Excluded middle for every truth value iff double negation elimination. -/
theorem em_iff_dne :
    (∀ a, K.le K.top (K.sup a (K.neg a))) ↔ ∀ a, K.le (K.neg (K.neg a)) a :=
  ⟨fun em a =>
    have hs : K.le (K.sup a (K.neg a)) (K.imp (K.neg (K.neg a)) a) :=
      K.sup_le ((K.le_imp_iff _ _ _).1 (K.inf_le_left a _))
        ((K.le_imp_iff _ _ _).1
          (K.le_trans (K.inf_neg_le_bot (K.neg a)) (K.bot_le a)))
    K.le_trans
      (K.le_inf (K.le_trans (K.le_top _) (em a)) (K.le_refl (K.neg (K.neg a))))
      ((K.le_imp_iff _ _ _).2 hs),
   fun dne a => K.le_trans (K.neg_neg_em a).2 (dne _)⟩

/-! ## Predicates valued in `H` -/

section Predicates

variable {α : Sort v}

/-- Refinement: pointwise `≤`. -/
def Refines (P Q : α → H) : Prop := ∀ x, K.le (P x) (Q x)

/-- No point satisfies both. -/
def IncompatPair (Q R : α → H) : Prop := ∀ x, K.le (K.inf (Q x) (R x)) K.bot

/-- Every predicate incompatible with `Q` is incompatible with `P`. -/
def IncompatEntails (P Q : α → H) : Prop :=
  ∀ R : α → H, K.IncompatPair Q R → K.IncompatPair P R

theorem refines_def (P Q : α → H) : K.Refines P Q = ∀ x, K.le (P x) (Q x) := rfl
theorem incompatPair_def (Q R : α → H) :
    K.IncompatPair Q R = ∀ x, K.le (K.inf (Q x) (R x)) K.bot := rfl
theorem incompatEntails_def (P Q : α → H) :
    K.IncompatEntails P Q = ∀ R : α → H, K.IncompatPair Q R → K.IncompatPair P R := rfl

/-- **Incompatibility-entailment is refinement into `¬¬`.** -/
theorem incompatEntails_iff (P Q : α → H) :
    K.IncompatEntails P Q ↔ K.Refines P (fun x => K.neg (K.neg (Q x))) :=
  ⟨fun h x => (K.le_imp_iff _ _ _).1 (h (fun y => K.neg (Q y)) (fun y => K.inf_neg_le_bot (Q y)) x),
   fun h R hQR x =>
    have hR : K.le (R x) (K.neg (Q x)) :=
      (K.le_imp_iff _ _ _).1 (K.le_trans (K.inf_comm_le (R x) (Q x)) (hQR x))
    K.le_trans (K.inf_le_inf (h x) hR) (K.neg_inf_le_bot (K.neg (Q x)))⟩

end Predicates

/-! ## Instances: `Prop` (Paper I) and `Bool` (classical) -/

/-- `Prop` with implication. -/
def prop : HeytingAlg Prop where
  le p q := p → q
  le_refl _ := id
  le_trans h₁ h₂ := fun x => h₂ (h₁ x)
  bot := False
  top := True
  inf := And
  sup := Or
  imp p q := p → q
  bot_le _ := False.elim
  le_top _ _ := trivial
  inf_le_left _ _ := And.left
  inf_le_right _ _ := And.right
  le_inf h₁ h₂ := fun x => ⟨h₁ x, h₂ x⟩
  le_sup_left _ _ := Or.inl
  le_sup_right _ _ := Or.inr
  sup_le h₁ h₂ := fun x => x.elim h₁ h₂
  le_imp_iff _ _ _ := ⟨fun h a b => h ⟨a, b⟩, fun h ab => h ab.1 ab.2⟩

/-- For `Prop`, `H`-valued incompatibility-entailment is Paper I's. -/
theorem prop_incompatEntails_iff {α : Sort v} (P Q : α → Prop) :
    prop.IncompatEntails P Q ↔ Potentiality.IncompatEntails P Q :=
  (prop.incompatEntails_iff P Q).trans (Potentiality.incompatEntails_iff P Q).symm

/-- For `Prop`, excluded middle for every truth value is `∀ p, p ∨ ¬ p`, not provable. -/
theorem prop_em_iff :
    (∀ p : Prop, prop.le prop.top (prop.sup p (prop.neg p))) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => h p trivial, fun h p _ => h p⟩

/-- For `Prop`, every truth value is `⊥` or `⊤` iff `∀ p, p ∨ ¬ p`. -/
theorem prop_bot_or_top_iff :
    (∀ p : Prop, prop.Eqv p prop.bot ∨ prop.Eqv p prop.top) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h p).elim (fun e => Or.inr e.1) (fun e => Or.inl (e.2 trivial)),
   fun em p => (em p).elim (fun hp => Or.inr ⟨fun _ => trivial, fun _ => hp⟩)
     (fun hn => Or.inl ⟨hn, False.elim⟩)⟩

/-- `Bool` with Boolean implication, ordered by `!a || b = true`. -/
def bool : HeytingAlg Bool where
  le a b := (!a || b) = true
  le_refl a := Bool.casesOn (motive := fun a => (!a || a) = true) a rfl rfl
  le_trans {a b c} := by
    cases a <;> cases b <;> cases c <;>
      first
        | exact fun _ _ => rfl
        | exact fun h _ => Bool.noConfusion h
        | exact fun _ h => Bool.noConfusion h
  bot := false
  top := true
  inf a b := a && b
  sup a b := a || b
  imp a b := !a || b
  bot_le _ := rfl
  le_top a := Bool.casesOn (motive := fun a => (!a || true) = true) a rfl rfl
  inf_le_left a b := by cases a <;> cases b <;> rfl
  inf_le_right a b := by cases a <;> cases b <;> rfl
  le_inf {a b c} := by
    cases a <;> cases b <;> cases c <;>
      first
        | exact fun _ _ => rfl
        | exact fun h _ => Bool.noConfusion h
        | exact fun _ h => Bool.noConfusion h
  le_sup_left a b := by cases a <;> cases b <;> rfl
  le_sup_right a b := by cases a <;> cases b <;> rfl
  sup_le {a b c} := by
    cases a <;> cases b <;> cases c <;>
      first
        | exact fun _ _ => rfl
        | exact fun h _ => Bool.noConfusion h
        | exact fun _ h => Bool.noConfusion h
  le_imp_iff a b c := by cases a <;> cases b <;> cases c <;> exact Iff.rfl

/-- In `Bool`, excluded middle holds. -/
theorem bool_em (a : Bool) : bool.le bool.top (bool.sup a (bool.neg a)) := by
  cases a <;> rfl

/-- In `Bool`, double negation elimination holds. -/
theorem bool_dne (a : Bool) : bool.le (bool.neg (bool.neg a)) a :=
  (bool.em_iff_dne).1 bool_em a

/-- In `Bool`, the spectrum collapses: every truth value is `⊥` or `⊤`. -/
theorem bool_bot_or_top (a : Bool) : bool.Eqv a bool.bot ∨ bool.Eqv a bool.top := by
  cases a
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- `Bool` is not trivial. -/
theorem bool_not_top_le_bot : ¬ bool.le bool.top bool.bot := fun h => Bool.noConfusion h

end HeytingAlg

end Potentiality
