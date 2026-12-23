import Geometry.«60_TheHurwitzUnitsTurnTheTetrahedron»

/-!
# 61 — An exchange with one fixed point makes a prime a sum of two squares

(Title approved by the author 2026-12-22. Route chosen by the author 2026-12-22: Zagier's
exchange, the framework-native proof of the two-squares theorem.) No axioms.

* **Polynomial identities in the naturals** (`Squares.nat_eq_of_check`): a negation-free identity is
  checked by the normalizer in module 20's integers (`zcring`, module 57) and carried back, since the
  naturals sit in the integers faithfully, additively and multiplicatively (module 20). Core's
  `omega` and many `Nat` lemmas carry axioms; this does not.
* **Involutions keep parity** (`Squares.involution_parity`): on a finite list without duplicates
  closed under an involution, the length and the number of fixed points have the same parity.
* **Zagier's exchange** (`Squares.zag`) of the solutions in positive integers of `x² + 4yz = p`
  (`Squares.sols`, `Squares.mem_sols`): for `p` prime it maps solutions to solutions and is an
  involution (`Squares.zag_good`); for `p = 4k + 1` its only fixed point is `(1, 1, k)`
  (`Squares.zag_fixed_iff`). So the number of solutions is odd, the exchange of `y` and
  `z` has a fixed point, and **`p` is a sum of two squares** (`Squares.two_squares_of_prime`).
* **No number `4k + 3` is a sum of two squares** (`Squares.not_sum_two_sq`): a square is `4m` or
  `4m + 1` (`Squares.sq_mod_four`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Squares

/-! ## Polynomial identities in the naturals, through the integers -/

/-- A negation-free expression evaluated in the naturals. -/
def natEval (ρ : Nat → Nat) : Ring.Expr → Nat
  | .var n => ρ n
  | .zero => 0
  | .one => 1
  | .add a b => natEval ρ a + natEval ρ b
  | .mul a b => natEval ρ a * natEval ρ b
  | .neg _ => 0

/-- The expression has no negation. -/
def NegFree : Ring.Expr → Bool
  | .var _ => true
  | .zero => true
  | .one => true
  | .add a b => NegFree a && NegFree b
  | .mul a b => NegFree a && NegFree b
  | .neg _ => false

theorem band_true {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

/-- Evaluating in the integers agrees with evaluating in the naturals. -/
theorem eval_zofNat (ρ : Nat → Nat) : ∀ e : Ring.Expr, NegFree e = true →
    Isometric (Ring.eval zcring (fun i => zofNat (ρ i)) e) (zofNat (natEval ρ e))
  | .var _, _ => isometric_refl _
  | .zero, _ => isometric_refl _
  | .one, _ => isometric_refl _
  | .add a b, h =>
    have ⟨ha, hb⟩ := band_true h
    isometric_trans (zadd_congr (eval_zofNat ρ a ha) (eval_zofNat ρ b hb)) (zofNat_add _ _)
  | .mul a b, h =>
    have ⟨ha, hb⟩ := band_true h
    isometric_trans (zmul_congr (eval_zofNat ρ a ha) (eval_zofNat ρ b hb)) (zofNat_mul _ _)
  | .neg _, h => Bool.noConfusion h

/-- **Polynomial identities in the naturals by the normalizer.** -/
theorem nat_eq_of_check (ρ : Nat → Nat) (e₁ e₂ : Ring.Expr) (h₁ : NegFree e₁ = true) (h₂ : NegFree e₂ = true)
    (hc : Ring.check e₁ e₂ = true) : natEval ρ e₁ = natEval ρ e₂ :=
  (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (eval_zofNat ρ e₁ h₁))
    (isometric_trans (Ring.eqv_of_check zcring (fun i => zofNat (ρ i)) e₁ e₂ hc) (eval_zofNat ρ e₂ h₂)))

/-- Values for the variables from a list. -/
def nenv : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nenv l n

/-! ## Arithmetic, without axioms -/

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem add_sub_left' : ∀ a b : Nat, (a + b) - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => (congrArg (· - (a + 1)) (Nat.add_right_comm a 1 b)).trans
      ((Nat.succ_sub_succ (a + b) a).trans (add_sub_left' a b))

theorem ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  match hb : Nat.ble a b with
  | true => absurd (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true hb)) (Nat.lt_irrefl _)
  | false => rfl

theorem le_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  match Nat.lt_or_ge b a with
  | Or.inl hlt => hlt
  | Or.inr hge => Bool.noConfusion ((Nat.ble_eq_true_of_le hge).symm.trans h)

/-- Cancel on the right. -/
theorem add_right_cancel' {a b c : Nat} (h : a + c = b + c) : a = b :=
  Distinction.add_left_cancel' c a b ((Nat.add_comm c a).trans (h.trans (Nat.add_comm b c)))

/-- `x ≤ x * x` for `x ≥ 1`. -/
theorem le_mul_self_of_pos {x : Nat} (hx : 1 ≤ x) : x ≤ x * x :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one x).symm) (Nat.mul_le_mul (Nat.le_refl x) hx)

/-! ## Lists: membership, no duplicates, removal -/

section Lists

variable {α : Type} (beq : α → α → Bool) (hbeq : ∀ a b, beq a b = true ↔ a = b)

theorem mem_cons_iff {a b : α} {l : List α} : a ∈ b :: l ↔ a = b ∨ a ∈ l :=
  ⟨fun h => match h with
    | List.Mem.head _ => Or.inl rfl
    | List.Mem.tail _ h' => Or.inr h',
   fun h => h.elim (fun e => e ▸ List.Mem.head _) (fun h' => List.Mem.tail _ h')⟩

theorem not_mem_nil {a : α} : ¬ a ∈ ([] : List α) := fun h => nomatch h

/-- No duplicates. -/
def Nodup : List α → Prop
  | [] => True
  | a :: l => ¬ a ∈ l ∧ Nodup l

theorem nodup_cons {a : α} {l : List α} : Nodup (a :: l) ↔ ¬ a ∈ l ∧ Nodup l := Iff.rfl

/-- Remove the first occurrence. -/
def rem (a : α) : List α → List α
  | [] => []
  | b :: l => match beq a b with
    | true => l
    | false => b :: rem a l

include hbeq in
theorem ne_of_beq_false {a b : α} (h : beq a b = false) : a ≠ b := fun e =>
  Bool.noConfusion (((hbeq a b).2 e).symm.trans h)

include hbeq in
theorem length_rem {a : α} : ∀ {l : List α}, a ∈ l → (rem beq a l).length + 1 = l.length
  | [], h => absurd h not_mem_nil
  | b :: l, h => match hb : beq a b with
    | true => by show (match beq a b with | true => l | false => b :: rem beq a l).length + 1 = (b :: l).length
                 rw [hb]; rfl
    | false =>
      have h' : a ∈ l := (mem_cons_iff.1 h).elim (fun e => absurd e (ne_of_beq_false beq hbeq hb)) id
      by show (match beq a b with | true => l | false => b :: rem beq a l).length + 1 = (b :: l).length
         rw [hb]; exact congrArg (· + 1) (length_rem h')

theorem mem_of_mem_rem {a b : α} : ∀ {l : List α}, b ∈ rem beq a l → b ∈ l
  | [], h => h
  | c :: l, h => by
    revert h
    show b ∈ (match beq a c with | true => l | false => c :: rem beq a l) → b ∈ c :: l
    cases beq a c with
    | true => exact fun h => List.Mem.tail _ h
    | false =>
      exact fun h => (mem_cons_iff.1 h).elim (fun e => by rw [e]; exact List.Mem.head _)
        (fun h' => List.Mem.tail _ (mem_of_mem_rem h'))

include hbeq in
theorem ne_of_mem_rem {a b : α} : ∀ {l : List α}, Nodup l → b ∈ rem beq a l → b ≠ a
  | [], _, h => absurd h not_mem_nil
  | c :: l, hn, h => by
    revert h
    show b ∈ (match beq a c with | true => l | false => c :: rem beq a l) → b ≠ a
    cases hc : beq a c with
    | true =>
      exact fun h e => hn.1 (by rw [← (hbeq a c).1 hc, ← e]; exact h)
    | false =>
      exact fun h => (mem_cons_iff.1 h).elim
        (fun e e' => ne_of_beq_false beq hbeq hc (e'.symm.trans e))
        (fun h' => ne_of_mem_rem hn.2 h')

include hbeq in
theorem mem_rem_of {a b : α} : ∀ {l : List α}, b ∈ l → b ≠ a → b ∈ rem beq a l
  | [], h, _ => h
  | c :: l, h, hne => by
    show b ∈ (match beq a c with | true => l | false => c :: rem beq a l)
    cases hc : beq a c with
    | true =>
      exact (mem_cons_iff.1 h).elim (fun e => absurd (e.trans ((hbeq a c).1 hc).symm) hne) id
    | false =>
      exact (mem_cons_iff.1 h).elim (fun e => by rw [e]; exact List.Mem.head _)
        (fun h' => List.Mem.tail _ (mem_rem_of h' hne))

theorem nodup_rem {a : α} : ∀ {l : List α}, Nodup l → Nodup (rem beq a l)
  | [], _ => trivial
  | c :: l, hn => by
    show Nodup (match beq a c with | true => l | false => c :: rem beq a l)
    cases beq a c with
    | true => exact hn.2
    | false => exact ⟨fun h => hn.1 (mem_of_mem_rem beq h), nodup_rem hn.2⟩

/-- The number of fixed points of `f` in a list. -/
def fixN (f : α → α) : List α → Nat
  | [] => 0
  | b :: l => (match beq (f b) b with | true => 1 | false => 0) + fixN f l

/-- Parity, computed. -/
def oddB : Nat → Bool
  | 0 => false
  | n + 1 => !oddB n

theorem not_not_b : ∀ b : Bool, (!!b) = b
  | true => rfl
  | false => rfl

include hbeq in
theorem fixN_rem (f : α → α) {a : α} : ∀ {l : List α}, a ∈ l →
    fixN beq f l = (match beq (f a) a with | true => 1 | false => 0) + fixN beq f (rem beq a l)
  | [], h => absurd h not_mem_nil
  | c :: l, h => by
    show _ = _ + fixN beq f (match beq a c with | true => l | false => c :: rem beq a l)
    cases hc : beq a c with
    | true => exact (congrArg (fun x => (match beq (f x) x with | true => 1 | false => 0) + fixN beq f l)
        ((hbeq a c).1 hc).symm)
    | false =>
      have h' : a ∈ l := (mem_cons_iff.1 h).elim (fun e => absurd e (ne_of_beq_false beq hbeq hc)) id
      show (match beq (f c) c with | true => 1 | false => 0) + fixN beq f l = _ +
        ((match beq (f c) c with | true => 1 | false => 0) + fixN beq f (rem beq a l))
      rw [fixN_rem f h', Nat.add_left_comm]

include hbeq in
/-- **Involutions keep parity**: on a list without duplicates, closed under an involution `f`, the
length and the number of fixed points of `f` have the same parity. -/
theorem involution_parity (f : α → α) : ∀ (n : Nat) (l : List α), l.length ≤ n → Nodup l →
    (∀ a, a ∈ l → f a ∈ l) → (∀ a, a ∈ l → f (f a) = a) → oddB l.length = oddB (fixN beq f l)
  | _, [], _, _, _, _ => rfl
  | 0, _ :: _, hn, _, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, a :: l, hn, hd, hc, hi => by
    have hl : l.length ≤ n := Nat.le_of_succ_le_succ hn
    cases hf : beq (f a) a with
    | true =>
      have ha : f a = a := (hbeq _ _).1 hf
      have ih := involution_parity f n l hl hd.2
        (fun b hb => (mem_cons_iff.1 (hc b (List.Mem.tail _ hb))).elim
          (fun e => absurd (((hi b (List.Mem.tail _ hb)).symm.trans (congrArg f e)).trans ha ▸ hb) hd.1) id)
        (fun b hb => hi b (List.Mem.tail _ hb))
      show oddB (l.length + 1) = oddB ((match beq (f a) a with | true => 1 | false => 0) + fixN beq f l)
      rw [hf, Nat.add_comm 1]
      exact congrArg (fun b => !b) ih
    | false =>
      have hne : f a ≠ a := ne_of_beq_false beq hbeq hf
      have hb : f a ∈ l := (mem_cons_iff.1 (hc a (List.Mem.head _))).elim (fun e => absurd e hne) id
      have hfb : f (f a) = a := hi a (List.Mem.head _)
      have hlen := length_rem beq hbeq hb
      have hbf : beq (f (f a)) (f a) = false := match hx : beq (f (f a)) (f a) with
        | true => absurd (hfb.symm.trans ((hbeq _ _).1 hx)) (fun e => hne e.symm)
        | false => rfl
      have ih := involution_parity f n (rem beq (f a) l)
        (Nat.le_trans (Nat.le_of_lt (hlen ▸ Nat.lt_succ_self _)) hl) (nodup_rem beq hd.2)
        (fun c hcm =>
          have hcl := mem_of_mem_rem beq hcm
          have hcb := ne_of_mem_rem beq hbeq hd.2 hcm
          have hfc : f c ∈ l := (mem_cons_iff.1 (hc c (List.Mem.tail _ hcl))).elim
            (fun e => absurd ((hi c (List.Mem.tail _ hcl)).symm.trans (congrArg f e)) hcb) id
          mem_rem_of beq hbeq hfc (fun e => hd.1 (((hi c (List.Mem.tail _ hcl)).symm.trans
            ((congrArg f e).trans hfb)) ▸ hcl)))
        (fun c hcm => hi c (List.Mem.tail _ (mem_of_mem_rem beq hcm)))
      have hfix := fixN_rem beq hbeq f hb
      show oddB (l.length + 1) = oddB ((match beq (f a) a with | true => 1 | false => 0) + fixN beq f l)
      rw [hf, ← hlen, hfix, hbf, Nat.zero_add, Nat.zero_add]
      show (!!oddB (rem beq (f a) l).length) = _
      rw [not_not_b]
      exact ih

include hbeq in
/-- A positive number of fixed points gives a fixed point. -/
theorem exists_fixed (f : α → α) : ∀ {l : List α}, fixN beq f l ≠ 0 → ∃ a, a ∈ l ∧ f a = a
  | [], h => absurd rfl h
  | b :: l, h => by
    cases hb : beq (f b) b with
    | true => exact ⟨b, List.Mem.head _, (hbeq _ _).1 hb⟩
    | false =>
      have h' : fixN beq f l ≠ 0 := fun e => h (by
        show (match beq (f b) b with | true => 1 | false => 0) + fixN beq f l = 0
        rw [hb, e])
      have ⟨a, ha, hfa⟩ := exists_fixed f h'
      exact ⟨a, List.Mem.tail _ ha, hfa⟩

include hbeq in
/-- Exactly one fixed point. -/
theorem fixN_one (f : α → α) {u : α} : ∀ {l : List α}, Nodup l → u ∈ l → (∀ b, b ∈ l → f b = b → b = u) →
    f u = u → fixN beq f l = 1
  | [], _, hu, _, _ => absurd hu not_mem_nil
  | b :: l, hd, hu, hall, hfu => by
    show (match beq (f b) b with | true => 1 | false => 0) + fixN beq f l = 1
    have hzero : ∀ {m : List α}, ¬ u ∈ m → (∀ c, c ∈ m → f c = c → c = u) → fixN beq f m = 0 := by
      intro m
      induction m with
      | nil => intro _ _; rfl
      | cons c m ih =>
        intro hum hm
        show (match beq (f c) c with | true => 1 | false => 0) + fixN beq f m = 0
        cases hc : beq (f c) c with
        | true => exact absurd ((hm c (List.Mem.head _) ((hbeq _ _).1 hc)) ▸ List.Mem.head _) hum
        | false => exact (Nat.zero_add _).trans (ih (fun h => hum (List.Mem.tail _ h))
            (fun c' hc' => hm c' (List.Mem.tail _ hc')))
    cases mem_cons_iff.1 hu with
    | inl e =>
      have hb : beq (f b) b = true := (hbeq _ _).2 (e ▸ hfu)
      rw [hb, hzero (e ▸ hd.1) (fun c hc => hall c (List.Mem.tail _ hc))]
    | inr hul =>
      have hb : beq (f b) b = false := match hx : beq (f b) b with
        | true => absurd ((hall b (List.Mem.head _) ((hbeq _ _).1 hx)) ▸ hul) hd.1
        | false => rfl
      rw [hb, Nat.zero_add]
      exact fixN_one f hd.2 hul (fun c hc => hall c (List.Mem.tail _ hc)) hfu

end Lists

/-! ## Finite lists of triples -/

section Build

variable {α β : Type}

/-- Concatenate the images. -/
def bindL (f : α → List β) : List α → List β
  | [] => []
  | a :: l => f a ++ bindL f l

theorem mem_append' {a : α} : ∀ {l₁ l₂ : List α}, a ∈ l₁ ++ l₂ ↔ a ∈ l₁ ∨ a ∈ l₂
  | [], _ => ⟨Or.inr, fun h => h.elim (fun h => absurd h not_mem_nil) id⟩
  | b :: l₁, l₂ =>
    ⟨fun h => (mem_cons_iff.1 h).elim (fun e => Or.inl (by rw [e]; exact List.Mem.head _))
        (fun h' => (mem_append'.1 h').elim (fun h1 => Or.inl (List.Mem.tail _ h1)) Or.inr),
     fun h => h.elim
        (fun h1 => (mem_cons_iff.1 h1).elim (fun e => by rw [e]; exact List.Mem.head _)
          (fun h1' => List.Mem.tail _ (mem_append'.2 (Or.inl h1'))))
        (fun h2 => List.Mem.tail _ (mem_append'.2 (Or.inr h2)))⟩

theorem nodup_append : ∀ {l₁ l₂ : List α}, Nodup l₁ → Nodup l₂ → (∀ a, a ∈ l₁ → a ∈ l₂ → False) →
    Nodup (l₁ ++ l₂)
  | [], _, _, h2, _ => h2
  | b :: _, _, h1, h2, hd => ⟨fun h => (mem_append'.1 h).elim h1.1 (hd b (List.Mem.head _)),
      nodup_append h1.2 h2 (fun a ha => hd a (List.Mem.tail _ ha))⟩

theorem mem_bindL (f : α → List β) {b : β} : ∀ {l : List α}, b ∈ bindL f l ↔ ∃ a, a ∈ l ∧ b ∈ f a
  | [] => ⟨fun h => absurd h not_mem_nil, fun ⟨_, ha, _⟩ => absurd ha not_mem_nil⟩
  | a :: _ =>
    ⟨fun h => (mem_append'.1 h).elim (fun hb => ⟨a, List.Mem.head _, hb⟩)
        (fun hb => let ⟨a', ha', hb'⟩ := (mem_bindL f).1 hb; ⟨a', List.Mem.tail _ ha', hb'⟩),
     fun ⟨a', ha', hb'⟩ => (mem_cons_iff.1 ha').elim (fun e => mem_append'.2 (Or.inl (e ▸ hb')))
        (fun h => mem_append'.2 (Or.inr ((mem_bindL f).2 ⟨a', h, hb'⟩)))⟩

theorem nodup_bindL (f : α → List β) : ∀ {l : List α}, Nodup l → (∀ a, Nodup (f a)) →
    (∀ a a' b, b ∈ f a → b ∈ f a' → a = a') → Nodup (bindL f l)
  | [], _, _, _ => trivial
  | a :: _, hl, hf, hd => nodup_append (hf a) (nodup_bindL f hl.2 hf hd)
      (fun b hb hb' => let ⟨a', ha', hb''⟩ := (mem_bindL f).1 hb'
        hl.1 (by rw [hd a a' b hb hb'']; exact ha'))

/-- Keep the entries passing a test. -/
def filterL (q : α → Bool) : List α → List α
  | [] => []
  | a :: l => match q a with
    | true => a :: filterL q l
    | false => filterL q l

theorem mem_filterL (q : α → Bool) {a : α} : ∀ {l : List α}, a ∈ filterL q l ↔ a ∈ l ∧ q a = true
  | [] => ⟨fun h => absurd h not_mem_nil, fun h => absurd h.1 not_mem_nil⟩
  | b :: l => by
    show a ∈ (match q b with | true => b :: filterL q l | false => filterL q l) ↔ _
    cases hb : q b with
    | true =>
      exact ⟨fun h => (mem_cons_iff.1 h).elim (fun e => ⟨by rw [e]; exact List.Mem.head _, by rw [e]; exact hb⟩)
          (fun h' => ⟨List.Mem.tail _ ((mem_filterL q).1 h').1, ((mem_filterL q).1 h').2⟩),
        fun ⟨h1, h2⟩ => (mem_cons_iff.1 h1).elim (fun e => by rw [e]; exact List.Mem.head _)
          (fun h1' => List.Mem.tail _ ((mem_filterL q).2 ⟨h1', h2⟩))⟩
    | false =>
      exact ⟨fun h => ⟨List.Mem.tail _ ((mem_filterL q).1 h).1, ((mem_filterL q).1 h).2⟩,
        fun ⟨h1, h2⟩ => (mem_cons_iff.1 h1).elim (fun e => absurd (hb.symm.trans (e ▸ h2)) (fun h => Bool.noConfusion h))
          (fun h1' => (mem_filterL q).2 ⟨h1', h2⟩)⟩

theorem nodup_filterL (q : α → Bool) : ∀ {l : List α}, Nodup l → Nodup (filterL q l)
  | [], _ => trivial
  | b :: l, hl => by
    show Nodup (match q b with | true => b :: filterL q l | false => filterL q l)
    cases q b with
    | true => exact ⟨fun h => hl.1 ((mem_filterL q).1 h).1, nodup_filterL q hl.2⟩
    | false => exact nodup_filterL q hl.2

end Build

/-- `[1, …, n]`, from the top. -/
def rng : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: rng n

theorem mem_rng : ∀ {n m : Nat}, m ∈ rng n ↔ 1 ≤ m ∧ m ≤ n
  | 0, _ => ⟨fun h => absurd h not_mem_nil, fun ⟨h1, h2⟩ => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)⟩
  | n + 1, m =>
    ⟨fun h => (mem_cons_iff.1 h).elim
        (fun e => ⟨by rw [e]; exact Nat.succ_le_succ (Nat.zero_le n), by rw [e]; exact Nat.le_refl _⟩)
        (fun h' => let ⟨a, b⟩ := mem_rng.1 h'; ⟨a, Nat.le_succ_of_le b⟩),
     fun ⟨h1, h2⟩ => match Nat.lt_or_ge m (n + 1) with
       | Or.inl hlt => List.Mem.tail _ (mem_rng.2 ⟨h1, Nat.le_of_lt_succ hlt⟩)
       | Or.inr hge => by rw [Nat.le_antisymm h2 hge]; exact List.Mem.head _⟩

theorem nodup_rng : ∀ n, Nodup (rng n)
  | 0 => trivial
  | n + 1 => ⟨fun h => Nat.not_succ_le_self n (mem_rng.1 h).2, nodup_rng n⟩

/-! ## Triples -/

/-- Triples of naturals. -/
abbrev T : Type := Nat × Nat × Nat

/-- Equality of triples, computed. -/
def teq (a b : T) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2

theorem teq_iff : ∀ a b : T, teq a b = true ↔ a = b
  | (x, y, z), (x', y', z') =>
    ⟨fun h =>
      have ⟨h12, h3⟩ := band_true h
      have ⟨h1, h2⟩ := band_true h12
      have e1 : x = x' := Nat.eq_of_beq_eq_true h1
      have e2 : y = y' := Nat.eq_of_beq_eq_true h2
      have e3 : z = z' := Nat.eq_of_beq_eq_true h3
      by rw [e1, e2, e3],
     fun h =>
      have e1 : x = x' := congrArg (fun t : T => t.1) h
      have e2 : y = y' := congrArg (fun t : T => t.2.1) h
      have e3 : z = z' := congrArg (fun t : T => t.2.2) h
      by rw [← e1, ← e2, ← e3]
         show (Nat.beq x x && Nat.beq y y && Nat.beq z z) = true
         rw [beq_self, beq_self, beq_self]; rfl⟩

/-- The triples with entries in `[1, …, n]`. -/
def box (n : Nat) : List T :=
  bindL (fun x => bindL (fun y => bindL (fun z => [(x, y, z)]) (rng n)) (rng n)) (rng n)

theorem mem_box {n : Nat} {t : T} : t ∈ box n ↔ t.1 ∈ rng n ∧ t.2.1 ∈ rng n ∧ t.2.2 ∈ rng n :=
  ⟨fun h =>
    let ⟨x, hx, h1⟩ := (mem_bindL _).1 h
    let ⟨y, hy, h2⟩ := (mem_bindL _).1 h1
    let ⟨z, hz, h3⟩ := (mem_bindL _).1 h2
    have e : t = (x, y, z) := (mem_cons_iff.1 h3).elim id (fun h => absurd h not_mem_nil)
    by rw [e]; exact ⟨hx, hy, hz⟩,
   fun ⟨hx, hy, hz⟩ => (mem_bindL _).2 ⟨t.1, hx, (mem_bindL _).2 ⟨t.2.1, hy, (mem_bindL _).2 ⟨t.2.2, hz,
     List.Mem.head _⟩⟩⟩⟩

theorem single_eq {t s : T} (h : t ∈ [s]) : t = s := (mem_cons_iff.1 h).elim id (fun h => absurd h not_mem_nil)

theorem nodup_box (n : Nat) : Nodup (box n) :=
  nodup_bindL _ (nodup_rng n)
    (fun x => nodup_bindL _ (nodup_rng n)
      (fun y => nodup_bindL _ (nodup_rng n) (fun _ => ⟨not_mem_nil, trivial⟩)
        (fun z z' b hb hb' => congrArg (fun t : T => t.2.2) ((single_eq hb).symm.trans (single_eq hb'))))
      (fun y y' b hb hb' =>
        let ⟨_, _, h1⟩ := (mem_bindL _).1 hb
        let ⟨_, _, h2⟩ := (mem_bindL _).1 hb'
        congrArg (fun t : T => t.2.1) ((single_eq h1).symm.trans (single_eq h2))))
    (fun x x' b hb hb' =>
      let ⟨_, _, h1⟩ := (mem_bindL _).1 hb
      let ⟨_, _, h2⟩ := (mem_bindL _).1 h1
      let ⟨_, _, h3⟩ := (mem_bindL _).1 hb'
      let ⟨_, _, h4⟩ := (mem_bindL _).1 h3
      congrArg (fun t : T => t.1) ((single_eq h2).symm.trans (single_eq h4)))

/-- The solutions in positive integers of `x² + 4yz = p`. -/
def Good (p : Nat) (t : T) : Prop := 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 * t.1 + 4 * t.2.1 * t.2.2 = p

theorem good_def (p : Nat) (t : T) :
    Good p t = (1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 * t.1 + 4 * t.2.1 * t.2.2 = p) := rfl

/-- The list of the solutions. -/
def sols (p : Nat) : List T := filterL (fun t => Nat.beq (t.1 * t.1 + 4 * t.2.1 * t.2.2) p) (box p)

theorem one_le_four : 1 ≤ 4 := Nat.le_of_ble_eq_true rfl

theorem mem_sols {p : Nat} {t : T} : t ∈ sols p ↔ Good p t :=
  ⟨fun h =>
    have ⟨hb, he⟩ := (mem_filterL _).1 h
    have ⟨hx, hy, hz⟩ := mem_box.1 hb
    ⟨(mem_rng.1 hx).1, (mem_rng.1 hy).1, (mem_rng.1 hz).1, Nat.eq_of_beq_eq_true he⟩,
   fun ⟨hx, hy, hz, he⟩ =>
    have hxp : t.1 ≤ p := he ▸ Nat.le_trans (le_mul_self_of_pos hx) (Nat.le_add_right _ _)
    have h4 : 4 * t.2.1 * t.2.2 ≤ p := he ▸ Nat.le_add_left _ _
    have hyp : t.2.1 ≤ p := Nat.le_trans (Nat.le_trans
        (Nat.le_of_eq ((Nat.one_mul t.2.1).symm.trans (Nat.mul_one (1 * t.2.1)).symm))
        (Nat.mul_le_mul (Nat.mul_le_mul one_le_four (Nat.le_refl t.2.1)) hz)) h4
    have hzp : t.2.2 ≤ p := Nat.le_trans (Nat.le_trans
        (Nat.le_of_eq ((Nat.one_mul t.2.2).symm.trans (congrArg (· * t.2.2) (Nat.mul_one 1)).symm))
        (Nat.mul_le_mul (Nat.mul_le_mul one_le_four hy) (Nat.le_refl t.2.2))) h4
    (mem_filterL _).2 ⟨mem_box.2 ⟨mem_rng.2 ⟨hx, hxp⟩, mem_rng.2 ⟨hy, hyp⟩, mem_rng.2 ⟨hz, hzp⟩⟩,
      by rw [he]; exact beq_self p⟩⟩

theorem nodup_sols (p : Nat) : Nodup (sols p) := nodup_filterL _ (nodup_box p)

/-! ## Zagier's exchange -/

/-- Zagier's involution of `x² + 4yz = p`. -/
def zag3 (x y z : Nat) : T :=
  cond (Nat.ble (x + z + 1) y) (x + 2 * z, z, y - (x + z))
    (cond (Nat.ble (x + 1) (2 * y)) (2 * y - x, y, (x + z) - y) (x - 2 * y, (x + z) - y, y))

def zag (t : T) : T := zag3 t.1 t.2.1 t.2.2

theorem zag_def (t : T) : zag t = zag3 t.1 t.2.1 t.2.2 := rfl

theorem zag3_b1 (x z d : Nat) : zag3 x (x + z + 1 + d) z = (x + 2 * z, z, 1 + d) := by
  have hb : Nat.ble (x + z + 1) (x + z + 1 + d) = true := Nat.ble_eq_true_of_le (Nat.le_add_right _ _)
  show cond (Nat.ble (x + z + 1) (x + z + 1 + d)) _ _ = _
  rw [hb]
  show (x + 2 * z, z, (x + z + 1 + d) - (x + z)) = _
  rw [show x + z + 1 + d = (x + z) + (1 + d) from Nat.add_assoc (x + z) 1 d, add_sub_left']

theorem zag3_b2 {x y z e f : Nat} (h1 : x + z = y + e) (h2 : x + 1 + f = 2 * y) :
    zag3 x y z = (1 + f, y, e) := by
  have hb1 : Nat.ble (x + z + 1) y = false :=
    ble_false_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right y e) (Nat.le_of_eq h1.symm)))
  have hb2 : Nat.ble (x + 1) (2 * y) = true :=
    Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_add_right (x + 1) f) (Nat.le_of_eq h2))
  show cond (Nat.ble (x + z + 1) y) _ _ = _
  rw [hb1]
  show cond (Nat.ble (x + 1) (2 * y)) _ _ = _
  rw [hb2]
  show (2 * y - x, y, (x + z) - y) = _
  rw [h1, add_sub_left', ← h2, Nat.add_assoc x 1 f, add_sub_left']

theorem zag3_b3 {x y z e g : Nat} (h1 : x + z = y + e) (h2 : x = 2 * y + g) :
    zag3 x y z = (g, e, y) := by
  have hb1 : Nat.ble (x + z + 1) y = false :=
    ble_false_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right y e) (Nat.le_of_eq h1.symm)))
  have hb2 : Nat.ble (x + 1) (2 * y) = false :=
    ble_false_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right (2 * y) g) (Nat.le_of_eq h2.symm)))
  show cond (Nat.ble (x + z + 1) y) _ _ = _
  rw [hb1]
  show cond (Nat.ble (x + 1) (2 * y)) _ _ = _
  rw [hb2]
  show (x - 2 * y, (x + z) - y, y) = _
  rw [h1, add_sub_left', h2, add_sub_left']

/-- No square is prime. -/
theorem prime_not_sq {p : Nat} (hp : IsPrime p) (n : Nat) (h : n * n = p) : False :=
  (hp.2 n n h).elim (fun e => absurd (h.symm.trans (by rw [e])) (Nat.ne_of_gt hp.1))
    (fun e => absurd (h.symm.trans (by rw [e])) (Nat.ne_of_gt hp.1))

theorem pos_of_le {a : Nat} (h : 1 ≤ a) : ∃ a', a = 1 + a' := let ⟨a', e⟩ := Nat.le.dest h; ⟨a', e.symm⟩

/-- **Zagier's exchange maps the solutions to solutions and is an involution.** -/
theorem zag_good {p : Nat} (hp : IsPrime p) : ∀ {x y z : Nat}, Good p (x, y, z) →
    Good p (zag (x, y, z)) ∧ zag (zag (x, y, z)) = (x, y, z) := by
  intro x y z h
  have hx : 1 ≤ x := h.1
  have hy : 1 ≤ y := h.2.1
  have hz : 1 ≤ z := h.2.2.1
  have heq : x * x + 4 * y * z = p := h.2.2.2
  cases hb1 : Nat.ble (x + z + 1) y with
  | true =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb1)
    subst hd
    have e1 : zag (x, x + z + 1 + d, z) = (x + 2 * z, z, 1 + d) := zag3_b1 x z d
    rw [e1]
    refine ⟨⟨Nat.le_trans hx (Nat.le_add_right x _), hz, Nat.le_add_right 1 d, ?_⟩, ?_⟩
    · show (x + 2 * z) * (x + 2 * z) + 4 * z * (1 + d) = p
      rw [← heq]
      exact nat_eq_of_check (nenv [x, z, d]) ((Ring.v 0 + 2 * Ring.v 1) * (Ring.v 0 + 2 * Ring.v 1) + 4 * Ring.v 1 * (1 + Ring.v 2)) (Ring.v 0 * Ring.v 0 + 4 * (Ring.v 0 + Ring.v 1 + 1 + Ring.v 2) * Ring.v 1) rfl rfl rfl
    · exact zag3_b3 (x := x + 2 * z) (y := z) (z := 1 + d) (e := x + z + 1 + d) (g := x)
        (nat_eq_of_check (nenv [x, z, d]) ((Ring.v 0 + 2 * Ring.v 1) + (1 + Ring.v 2)) (Ring.v 1 + (Ring.v 0 + Ring.v 1 + 1 + Ring.v 2)) rfl rfl rfl) (nat_eq_of_check (nenv [x, z]) (Ring.v 0 + 2 * Ring.v 1) (2 * Ring.v 1 + Ring.v 0) rfl rfl rfl)
  | false =>
    have hle : y ≤ x + z := Nat.le_of_lt_succ (le_of_ble_false hb1)
    obtain ⟨e, he⟩ := Nat.le.dest hle
    cases hb2 : Nat.ble (x + 1) (2 * y) with
    | true =>
      obtain ⟨f, hf⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb2)
      have e2 : zag (x, y, z) = (1 + f, y, e) := zag3_b2 he.symm hf
      rw [e2]
      have he1 : 1 ≤ e := by
        cases e with
        | zero =>
          exact (prime_not_sq hp (x + 2 * z) (by
            rw [← heq, show y = x + z from he]
            exact nat_eq_of_check (nenv [x, z]) ((Ring.v 0 + 2 * Ring.v 1) * (Ring.v 0 + 2 * Ring.v 1)) (Ring.v 0 * Ring.v 0 + 4 * (Ring.v 0 + Ring.v 1) * Ring.v 1) rfl rfl rfl)).elim
        | succ e' => exact Nat.le_add_left 1 e'
      refine ⟨⟨Nat.le_add_right 1 f, hy, he1, ?_⟩, ?_⟩
      · have hid : (1 + f) * (1 + f) + 4 * y * e + 4 * y * (x + z) + (2 * y) * (2 * y) + 2 * (x * (x + 1 + f))
            = x * x + 4 * y * z + 4 * y * (y + e) + (x + 1 + f) * (x + 1 + f) + 2 * (x * (2 * y)) := nat_eq_of_check (nenv [x, y, z, e, f]) ((1 + Ring.v 4) * (1 + Ring.v 4) + 4 * Ring.v 1 * Ring.v 3 + 4 * Ring.v 1 * (Ring.v 0 + Ring.v 2) + (2 * Ring.v 1) * (2 * Ring.v 1) + 2 * (Ring.v 0 * (Ring.v 0 + 1 + Ring.v 4))) (Ring.v 0 * Ring.v 0 + 4 * Ring.v 1 * Ring.v 2 + 4 * Ring.v 1 * (Ring.v 1 + Ring.v 3) + (Ring.v 0 + 1 + Ring.v 4) * (Ring.v 0 + 1 + Ring.v 4) + 2 * (Ring.v 0 * (2 * Ring.v 1))) rfl rfl rfl
        rw [← he, ← hf] at hid
        rw [← heq]
        exact add_right_cancel' (add_right_cancel' (add_right_cancel' hid))
      · obtain ⟨x0, hx0⟩ := pos_of_le hx
        have h1 : (1 + f) + e = y + z := by
          have hid : (1 + f) + e + (x + z) + 2 * y = (y + z) + (y + e) + (x + 1 + f) := nat_eq_of_check (nenv [x, y, z, e, f]) ((1 + Ring.v 4) + Ring.v 3 + (Ring.v 0 + Ring.v 2) + 2 * Ring.v 1) ((Ring.v 1 + Ring.v 2) + (Ring.v 1 + Ring.v 3) + (Ring.v 0 + 1 + Ring.v 4)) rfl rfl rfl
          rw [← he, ← hf] at hid
          exact add_right_cancel' (add_right_cancel' hid)
        have h2 : (1 + f) + 1 + x0 = 2 * y := by
          rw [← hf, hx0]
          exact nat_eq_of_check (nenv [f, x0]) ((1 + Ring.v 0) + 1 + Ring.v 1) (1 + Ring.v 1 + 1 + Ring.v 0) rfl rfl rfl
        show zag3 (1 + f) y e = (x, y, z)
        rw [zag3_b2 h1 h2, hx0]
    | false =>
      obtain ⟨g, hg⟩ := Nat.le.dest (Nat.le_of_lt_succ (le_of_ble_false hb2))
      have hgx : x = 2 * y + g := hg.symm
      have e3 : zag (x, y, z) = (g, e, y) := zag3_b3 he.symm hgx
      rw [e3]
      have hee : e = y + g + z := by
        apply Distinction.add_left_cancel' y
        rw [he, hgx]
        exact nat_eq_of_check (nenv [y, g, z]) ((2 * Ring.v 0 + Ring.v 1) + Ring.v 2) (Ring.v 0 + (Ring.v 0 + Ring.v 1 + Ring.v 2)) rfl rfl rfl
      have hg1 : 1 ≤ g := by
        cases g with
        | zero =>
          have h2 : 2 * (2 * y * (y + z)) = p := by
            rw [← heq, hgx]
            exact nat_eq_of_check (nenv [y, z]) (2 * (2 * Ring.v 0 * (Ring.v 0 + Ring.v 1))) ((2 * Ring.v 0 + 0) * (2 * Ring.v 0 + 0) + 4 * Ring.v 0 * Ring.v 1) rfl rfl rfl
          have hM : 2 * 1 * 1 ≤ 2 * y * (y + z) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) hy) (Nat.le_trans hy (Nat.le_add_right y z))
          exact False.elim ((hp.2 2 _ h2).elim (fun h => Nat.noConfusion (Nat.succ.inj h))
            (fun h => Nat.not_succ_le_self 1 (Nat.le_trans hM (Nat.le_of_eq h))))
        | succ g' => exact Nat.le_add_left 1 g'
      refine ⟨⟨hg1, by rw [hee]; exact Nat.le_trans (Nat.le_trans hy (Nat.le_add_right y g)) (Nat.le_add_right _ z), hy, ?_⟩, ?_⟩
      · show g * g + 4 * e * y = p
        rw [hee, ← heq, hgx]
        exact nat_eq_of_check (nenv [g, y, z]) (Ring.v 0 * Ring.v 0 + 4 * (Ring.v 1 + Ring.v 0 + Ring.v 2) * Ring.v 1) ((2 * Ring.v 1 + Ring.v 0) * (2 * Ring.v 1 + Ring.v 0) + 4 * Ring.v 1 * Ring.v 2) rfl rfl rfl
      · obtain ⟨z0, hz0⟩ := pos_of_le hz
        have he' : e = g + y + 1 + z0 := by rw [hee, hz0]; exact nat_eq_of_check (nenv [y, g, z0]) (Ring.v 0 + Ring.v 1 + (1 + Ring.v 2)) (Ring.v 1 + Ring.v 0 + 1 + Ring.v 2) rfl rfl rfl
        show zag3 g e y = (x, y, z)
        rw [he', zag3_b1 g y z0, hgx, hz0, Nat.add_comm g (2 * y)]

/-- `(1, 1, k)` is fixed. -/
theorem zag_one (k : Nat) : zag (1, 1, k) = (1, 1, k) :=
  zag3_b2 (x := 1) (y := 1) (z := k) (e := k) (f := 0) rfl rfl

/-- For `p = 4k + 1` prime, a solution fixed by Zagier's exchange is `(1, 1, k)`. -/
theorem zag_fixed {p k : Nat} (hp : IsPrime p) (hk : p = 4 * k + 1) : ∀ {x y z : Nat}, Good p (x, y, z) →
    zag (x, y, z) = (x, y, z) → (x, y, z) = (1, 1, k) := by
  intro x y z h hfix
  have hx : 1 ≤ x := h.1
  have hy : 1 ≤ y := h.2.1
  have hz : 1 ≤ z := h.2.2.1
  have heq : x * x + 4 * y * z = p := h.2.2.2
  cases hb1 : Nat.ble (x + z + 1) y with
  | true =>
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb1)
    subst hd
    have e1 : zag (x, x + z + 1 + d, z) = (x + 2 * z, z, 1 + d) := zag3_b1 x z d
    rw [e1] at hfix
    have hzz : z = x + z + 1 + d := congrArg (fun t : T => t.2.1) hfix
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left z x)) (Nat.le_add_right _ d))
      (Nat.le_of_eq hzz.symm)) (Nat.not_succ_le_self z)
  | false =>
    have hle : y ≤ x + z := Nat.le_of_lt_succ (le_of_ble_false hb1)
    obtain ⟨e, he⟩ := Nat.le.dest hle
    cases hb2 : Nat.ble (x + 1) (2 * y) with
    | true =>
      obtain ⟨f, hf⟩ := Nat.le.dest (Nat.le_of_ble_eq_true hb2)
      have e2 : zag (x, y, z) = (1 + f, y, e) := zag3_b2 he.symm hf
      rw [e2] at hfix
      have h1f : 1 + f = x := congrArg (fun t : T => t.1) hfix
      have hxx : x + x = y + y := by
        have h' : x + x = x + 1 + f := by rw [Nat.add_assoc, h1f]
        rw [h', hf, Nat.two_mul]
      have hxy : x = y := Distinction.add_self_inj' hxx
      subst hxy
      have hx1 : x = 1 := (hp.2 x (x + 4 * z) (by rw [← heq]; exact nat_eq_of_check (nenv [x, z]) (Ring.v 0 * (Ring.v 0 + 4 * Ring.v 1)) (Ring.v 0 * Ring.v 0 + 4 * Ring.v 0 * Ring.v 1) rfl rfl rfl)).elim id
        (fun h => absurd (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) hz) (Nat.le_add_left _ x))
          (Nat.le_of_eq h)) (fun h4 => Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 2 ≤ 4 * 1) h4)))
      subst hx1
      have h4 : 4 * z + 1 = 4 * k + 1 :=
        (nat_eq_of_check (nenv [z]) (1 * 1 + 4 * 1 * Ring.v 0) (4 * Ring.v 0 + 1) rfl rfl rfl : 1 * 1 + 4 * 1 * z = 4 * z + 1).symm.trans (heq.trans hk)
      have hzk : z = k := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 3) (add_right_cancel' h4)
      rw [hzk]
    | false =>
      obtain ⟨g, hg⟩ := Nat.le.dest (Nat.le_of_lt_succ (le_of_ble_false hb2))
      have e3 : zag (x, y, z) = (g, e, y) := zag3_b3 he.symm hg.symm
      rw [e3] at hfix
      have hgx : g = x := congrArg (fun t : T => t.1) hfix
      rw [hgx] at hg
      have h0 : 2 * y = 0 := add_right_cancel' (hg.trans (Nat.zero_add x).symm)
      have hM : 2 * 1 ≤ 2 * y := Nat.mul_le_mul (Nat.le_refl 2) hy
      exact absurd (Nat.le_trans hM (Nat.le_of_eq h0)) (Nat.not_succ_le_zero 1)

/-- Swapping `y` and `z`. -/
def sw (t : T) : T := (t.1, t.2.2, t.2.1)

theorem sw_good {p : Nat} {t : T} (h : Good p t) : Good p (sw t) :=
  ⟨h.1, h.2.2.1, h.2.1, by
    show t.1 * t.1 + 4 * t.2.2 * t.2.1 = p
    rw [← h.2.2.2]; exact nat_eq_of_check (nenv [t.1, t.2.1, t.2.2]) (Ring.v 0 * Ring.v 0 + 4 * Ring.v 2 * Ring.v 1) (Ring.v 0 * Ring.v 0 + 4 * Ring.v 1 * Ring.v 2) rfl rfl rfl⟩

/-- `(1, 1, k)` is a solution, for a prime `p = 4k + 1`. -/
theorem one_good {p k : Nat} (hp : IsPrime p) (hk : p = 4*k+1) : Good p (1,1,k) := by
  subst hk
  refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_⟩
  · cases k with
    | zero => exact absurd hp.1 (Nat.lt_irrefl 1)
    | succ k => exact Nat.le_add_left 1 k
  · exact Nat.add_comm 1 (4*k)
/-- **Zagier's exchange has exactly one fixed point among the solutions**, `(1, 1, k)`. -/
theorem zag_fixed_iff {p k : Nat} (hp : IsPrime p) (hk : p = 4*k+1) (t : T) :
    (Good p t ∧ zag t = t) ↔ t = (1,1,k) :=
  ⟨fun ⟨h,h'⟩ => zag_fixed hp hk (x := t.1) (y := t.2.1) (z := t.2.2) h h', fun e => e ▸ ⟨one_good hp hk, zag_one k⟩⟩

/-- **Every prime `p ≡ 1 mod 4` is a sum of two squares**, by Zagier's exchange: the exchange of
`x² + 4yz = p` with exactly one fixed point makes the number of solutions odd, so the swap of `y` and
`z` has a fixed point. -/
theorem two_squares_of_prime {p k : Nat} (hp : IsPrime p) (hk : p = 4 * k + 1) : ∃ a b, a * a + b * b = p := by
  have hnd := nodup_sols p
  have hgood : ∀ t, t ∈ sols p → Good p (zag t) ∧ zag (zag t) = t := fun t ht =>
    zag_good hp (x := t.1) (y := t.2.1) (z := t.2.2) (mem_sols.1 ht)
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => rw [hk] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
    | succ k' => exact Nat.le_add_left 1 k'
  have hu : ((1, 1, k) : T) ∈ sols p :=
    mem_sols.2 ⟨Nat.le_refl 1, Nat.le_refl 1, hk1, by rw [hk]; exact nat_eq_of_check (nenv [k]) (1 * 1 + 4 * 1 * Ring.v 0) (4 * Ring.v 0 + 1) rfl rfl rfl⟩
  have hpar1 := involution_parity teq teq_iff zag (sols p).length (sols p) (Nat.le_refl _) hnd
    (fun t ht => mem_sols.2 (hgood t ht).1) (fun t ht => (hgood t ht).2)
  have hfix1 : fixN teq zag (sols p) = 1 := fixN_one teq teq_iff zag hnd hu
    (fun t ht hf => zag_fixed hp hk (x := t.1) (y := t.2.1) (z := t.2.2) (mem_sols.1 ht) hf) (zag_one k)
  have hpar2 := involution_parity teq teq_iff sw (sols p).length (sols p) (Nat.le_refl _) hnd
    (fun t ht => mem_sols.2 (sw_good (mem_sols.1 ht))) (fun _ _ => rfl)
  have hne : fixN teq sw (sols p) ≠ 0 := fun h0 => by
    rw [hfix1] at hpar1
    rw [h0] at hpar2
    exact Bool.noConfusion (hpar1.symm.trans hpar2)
  obtain ⟨t, ht, hst⟩ := exists_fixed teq teq_iff sw hne
  have heq := (mem_sols.1 ht).2.2.2
  have hyz : t.2.2 = t.2.1 := congrArg (fun s : T => s.2.1) hst
  refine ⟨t.1, 2 * t.2.1, ?_⟩
  rw [← heq, hyz]
  exact nat_eq_of_check (nenv [t.1, t.2.1]) (Ring.v 0 * Ring.v 0 + 2 * Ring.v 1 * (2 * Ring.v 1)) (Ring.v 0 * Ring.v 0 + 4 * Ring.v 1 * Ring.v 1) rfl rfl rfl

/-! ## No number `4k + 3` is a sum of two squares -/

theorem even_or_odd : ∀ a : Nat, ∃ q, a = 2 * q ∨ a = 2 * q + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | a + 1 => let ⟨q, h⟩ := even_or_odd a
    h.elim (fun e => ⟨q, Or.inr (by rw [e])⟩)
      (fun e => ⟨q + 1, Or.inl (by rw [e]; exact nat_eq_of_check (nenv [q]) (2 * Ring.v 0 + 1 + 1) (2 * (Ring.v 0 + 1)) rfl rfl rfl)⟩)

/-- A square is `4m` or `4m + 1`. -/
theorem sq_mod_four (a : Nat) : ∃ m, a * a = 4 * m ∨ a * a = 4 * m + 1 :=
  let ⟨q, h⟩ := even_or_odd a
  h.elim (fun e => ⟨q * q, Or.inl (by rw [e]; exact nat_eq_of_check (nenv [q]) (2 * Ring.v 0 * (2 * Ring.v 0)) (4 * (Ring.v 0 * Ring.v 0)) rfl rfl rfl)⟩)
    (fun e => ⟨q * q + q, Or.inr (by rw [e]; exact nat_eq_of_check (nenv [q]) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1)) (4 * (Ring.v 0 * Ring.v 0 + Ring.v 0) + 1) rfl rfl rfl)⟩)

theorem four_ne : ∀ (m k r : Nat), r ≤ 2 → 4 * m + r ≠ 4 * k + 3
  | 0, k, r, hr, h => Nat.not_succ_le_self 2
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left 3 (4 * k)) (Nat.le_of_eq h.symm))
        (Nat.le_trans (Nat.le_of_eq (Nat.zero_add r)) hr))
  | m + 1, 0, r, _, h =>
    have h4 : 4 * 1 ≤ 4 * (m + 1) + r :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.succ_le_succ (Nat.zero_le m))) (Nat.le_add_right _ r)
    Nat.not_succ_le_self 3 (Nat.le_trans h4 (Nat.le_of_eq h))
  | m + 1, k + 1, r, hr, h =>
    have h1 : 4 * (m + 1) + r = 4 * m + r + 4 := nat_eq_of_check (nenv [m, r]) (4 * (Ring.v 0 + 1) + Ring.v 1) (4 * Ring.v 0 + Ring.v 1 + 4) rfl rfl rfl
    have h2 : 4 * (k + 1) + 3 = 4 * k + 3 + 4 := nat_eq_of_check (nenv [k]) (4 * (Ring.v 0 + 1) + 3) (4 * Ring.v 0 + 3 + 4) rfl rfl rfl
    four_ne m k r hr (add_right_cancel' (h1.symm.trans (h.trans h2)))

/-- **No number `4k + 3` is a sum of two squares.** -/
theorem not_sum_two_sq (a b k : Nat) : a * a + b * b ≠ 4 * k + 3 := fun h =>
  let ⟨m, hm⟩ := sq_mod_four a
  let ⟨n, hn⟩ := sq_mod_four b
  hm.elim
    (fun ha => hn.elim
      (fun hb => four_ne (m + n) k 0 (Nat.zero_le 2) (by rw [← h, ha, hb]; exact nat_eq_of_check (nenv [m, n]) (4 * (Ring.v 0 + Ring.v 1) + 0) (4 * Ring.v 0 + 4 * Ring.v 1) rfl rfl rfl))
      (fun hb => four_ne (m + n) k 1 (Nat.le_succ 1) (by rw [← h, ha, hb]; exact nat_eq_of_check (nenv [m, n]) (4 * (Ring.v 0 + Ring.v 1) + 1) (4 * Ring.v 0 + (4 * Ring.v 1 + 1)) rfl rfl rfl)))
    (fun ha => hn.elim
      (fun hb => four_ne (m + n) k 1 (Nat.le_succ 1) (by rw [← h, ha, hb]; exact nat_eq_of_check (nenv [m, n]) (4 * (Ring.v 0 + Ring.v 1) + 1) (4 * Ring.v 0 + 1 + 4 * Ring.v 1) rfl rfl rfl))
      (fun hb => four_ne (m + n) k 2 (Nat.le_refl 2) (by rw [← h, ha, hb]; exact nat_eq_of_check (nenv [m, n]) (4 * (Ring.v 0 + Ring.v 1) + 2) (4 * Ring.v 0 + 1 + (4 * Ring.v 1 + 1)) rfl rfl rfl)))

end Squares

end Geometry

