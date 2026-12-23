import Geometry.«61_AnExchangeWithOneFixedPointMakesAPrimeASumOfTwoSquares»

/-!
# 62 — Pairing each unit with its inverse makes minus one a square

(Title approved by the author 2026-12-22. First half of the Gaussian route to sums of two
squares, chosen by the author 2026-12-22.) No axioms.

* **Congruences in the naturals** (`Squares.Cong`: `a + p m = b + p n`), with sums, products,
  cancellation, residues below `p` equal when congruent, and `a ≡ 0` exactly when `p` divides `a`;
  the longer rearrangements by module 61's normalizer.
* **Inverses modulo a prime** (`Squares.invm`, found among `1, …, p − 1`): multiplying by a unit is
  injective (`Squares.mul_inj`, Euclid's lemma of module 23), so onto (`Squares.contains_of_length`, a
  list without duplicates inside another at least as long contains it); the inverse exists, is
  unique and is an involution (`Squares.invm_spec`, `Squares.invm_unique`, `Squares.invm_invm`); only
  `1` and `p − 1` are their own inverses (`Squares.self_inverse_iff`).
* **Wilson's theorem** (`Squares.wilson_all`; `Squares.wilson` for `p ≥ 3`): `(p − 1)! ≡ p − 1`, by pairing each unit with its inverse
  (`Squares.prod_pairs`).
* **`−1` is a square modulo a prime `p = 4k + 1`** (`Squares.minus_one_square`): `p` divides
  `((2k)!)² + 1`, by pairing `a` with `p − a` (`Squares.fact_split`, `Squares.Hp_pairs`).
-/

namespace Geometry

open NumberTheory

namespace Squares

/-! ## Congruences in the naturals -/

/-- `a ≡ b (mod p)`, in the naturals: `a + p m = b + p n`. -/
def Cong (p a b : Nat) : Prop := ∃ m n, a + p * m = b + p * n

theorem cong_def (p a b : Nat) : Cong p a b = ∃ m n, a + p * m = b + p * n := rfl

theorem cong_refl (p a : Nat) : Cong p a a := ⟨0, 0, rfl⟩

theorem cong_symm {p a b : Nat} : Cong p a b → Cong p b a := fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩

theorem cong_of_eq {p a b : Nat} (h : a = b) : Cong p a b := h ▸ cong_refl p a

theorem cong_trans {p a b c : Nat} : Cong p a b → Cong p b c → Cong p a c := fun ⟨m, n, h⟩ ⟨m', n', h'⟩ =>
  ⟨m + m', n + n', Distinction.add_left_cancel' b _ _ (by
    have e1 : b + (a + p * (m + m')) = (a + p * m) + (b + p * m') :=
      nat_eq_of_check (nenv [a, b, p, m, m'])
        (Ring.v 1 + (Ring.v 0 + Ring.v 2 * (Ring.v 3 + Ring.v 4)))
        ((Ring.v 0 + Ring.v 2 * Ring.v 3) + (Ring.v 1 + Ring.v 2 * Ring.v 4)) rfl rfl rfl
    have e2 : (b + p * n) + (c + p * n') = b + (c + p * (n + n')) :=
      nat_eq_of_check (nenv [b, c, p, n, n'])
        ((Ring.v 0 + Ring.v 2 * Ring.v 3) + (Ring.v 1 + Ring.v 2 * Ring.v 4))
        (Ring.v 0 + (Ring.v 1 + Ring.v 2 * (Ring.v 3 + Ring.v 4))) rfl rfl rfl
    rw [e1, h, h', e2])⟩

theorem cong_add {p a a' b b' : Nat} : Cong p a a' → Cong p b b' → Cong p (a + b) (a' + b') :=
  fun ⟨m, n, h⟩ ⟨m', n', h'⟩ => ⟨m + m', n + n', by
    have e1 : a + b + p * (m + m') = (a + p * m) + (b + p * m') :=
      nat_eq_of_check (nenv [a, b, p, m, m'])
        (Ring.v 0 + Ring.v 1 + Ring.v 2 * (Ring.v 3 + Ring.v 4))
        ((Ring.v 0 + Ring.v 2 * Ring.v 3) + (Ring.v 1 + Ring.v 2 * Ring.v 4)) rfl rfl rfl
    have e2 : (a' + p * n) + (b' + p * n') = a' + b' + p * (n + n') :=
      nat_eq_of_check (nenv [a', b', p, n, n'])
        ((Ring.v 0 + Ring.v 2 * Ring.v 3) + (Ring.v 1 + Ring.v 2 * Ring.v 4))
        (Ring.v 0 + Ring.v 1 + Ring.v 2 * (Ring.v 3 + Ring.v 4)) rfl rfl rfl
    rw [e1, h, h', e2]⟩

theorem cong_mul {p a a' b b' : Nat} : Cong p a a' → Cong p b b' → Cong p (a * b) (a' * b') :=
  fun ⟨m, n, h⟩ ⟨m', n', h'⟩ => ⟨m * b + a * m' + p * m * m', n * b' + a' * n' + p * n * n', by
    have e1 : a * b + p * (m * b + a * m' + p * m * m') = (a + p * m) * (b + p * m') :=
      nat_eq_of_check (nenv [a, b, p, m, m'])
        (Ring.v 0 * Ring.v 1 + Ring.v 2 * (Ring.v 3 * Ring.v 1 + Ring.v 0 * Ring.v 4 + Ring.v 2 * Ring.v 3 * Ring.v 4))
        ((Ring.v 0 + Ring.v 2 * Ring.v 3) * (Ring.v 1 + Ring.v 2 * Ring.v 4)) rfl rfl rfl
    have e2 : (a' + p * n) * (b' + p * n') = a' * b' + p * (n * b' + a' * n' + p * n * n') :=
      nat_eq_of_check (nenv [a', b', p, n, n'])
        ((Ring.v 0 + Ring.v 2 * Ring.v 3) * (Ring.v 1 + Ring.v 2 * Ring.v 4))
        (Ring.v 0 * Ring.v 1 + Ring.v 2 * (Ring.v 3 * Ring.v 1 + Ring.v 0 * Ring.v 4 + Ring.v 2 * Ring.v 3 * Ring.v 4))
        rfl rfl rfl
    rw [e1, h, h', e2]⟩

/-- Cancel an added term. -/
theorem cong_add_left_cancel {p c a b : Nat} : Cong p (c + a) (c + b) → Cong p a b := fun ⟨m, n, h⟩ =>
  ⟨m, n, Distinction.add_left_cancel' c _ _ (by
    have e1 : c + (a + p * m) = c + a + p * m := (Nat.add_assoc c a _).symm
    have e2 : c + b + p * n = c + (b + p * n) := Nat.add_assoc c b _
    rw [e1, h, e2])⟩

/-- Residues below `p` that are congruent are equal. -/
theorem eq_of_cong_lt {p a b : Nat} (ha : a < p) (hb : b < p) : Cong p a b → a = b := fun ⟨m, n, h⟩ =>
  (div_mod_unique (b := p) (q := m) (r := a) (q' := n) (r' := b)
    ((Nat.add_comm _ _).trans (h.trans (Nat.add_comm _ _))) ha hb).2

/-- If `a ≡ 0` then `p` divides `a` (`p > 0`); the converse is `cong_zero_of_dvd`. -/
theorem dvd_of_cong_zero {p a : Nat} (hp0 : 0 < p) (h : Cong p a 0) : Divides p a :=
  let ⟨q, r, e, hr⟩ := div_mod_exists a hp0
  have hcr : Cong p a r := ⟨0, q, e.trans (Nat.add_comm _ _)⟩
  have hr0 : r = 0 := eq_of_cong_lt hr hp0 (cong_trans (cong_symm hcr) h)
  ⟨q, by rw [e, hr0]; rfl⟩

theorem cong_zero_of_dvd {p a : Nat} (h : Divides p a) : Cong p a 0 :=
  let ⟨c, e⟩ := h
  ⟨0, c, by rw [e]; exact (Nat.add_zero _).trans (Nat.zero_add _).symm⟩

/-! ## Residues and inverses modulo a prime -/

section Prime

variable {p : Nat} (hp : IsPrime p)

include hp in
theorem prime_pos : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1

/-- The residue of `m`. -/
def res (hp0 : 0 < p) (m : Nat) : Nat := (divModAux p hp0 m).1.2

theorem res_lt (hp0 : 0 < p) (m : Nat) : res hp0 m < p := (divModAux p hp0 m).2.2

theorem cong_res (hp0 : 0 < p) (m : Nat) : Cong p m (res hp0 m) :=
  ⟨0, (divModAux p hp0 m).1.1, ((divModAux p hp0 m).2.1).trans (Nat.add_comm _ _)⟩

/-- No number strictly between `0` and `p` is a multiple of `p`. -/
theorem not_dvd_of_pos_lt {a : Nat} (h1 : 1 ≤ a) (h2 : a < p) : ¬ Divides p a := fun ⟨c, e⟩ =>
  match c, e with
  | 0, e => absurd (e.trans (Nat.mul_zero p)) (Nat.ne_of_gt h1)
  | c + 1, e => absurd (Nat.lt_of_lt_of_le h2 (e ▸ Nat.le_trans (Nat.le_of_eq (Nat.mul_one p).symm)
      (Nat.mul_le_mul (Nat.le_refl p) (Nat.succ_le_succ (Nat.zero_le c))))) (Nat.lt_irrefl a)

include hp in
/-- **Multiplying by a unit is injective modulo `p`.** -/
theorem mul_inj {a j j' : Nat} (ha1 : 1 ≤ a) (ha : a < p) (hj : j < p) (hj' : j' < p)
    (h : Cong p (a * j) (a * j')) : j = j' := by
  have key : ∀ {u v : Nat}, u ≤ v → v < p → Cong p (a * u) (a * v) → u = v := by
    intro u v huv hv hc
    obtain ⟨c, hcv⟩ := Nat.le.dest huv
    have hc' : Cong p (a * u + a * c) (a * u + 0) := by
      rw [← Nat.mul_add, hcv, Nat.add_zero]; exact cong_symm hc
    have hd : Divides p (a * c) := dvd_of_cong_zero (prime_pos hp) (cong_add_left_cancel hc')
    cases prime_dvd_mul hp hd with
    | inl hpa => exact absurd hpa (not_dvd_of_pos_lt ha1 ha)
    | inr hpc =>
      cases c with
      | zero => exact (Nat.add_zero u).symm.trans hcv
      | succ c' => exact absurd hpc (not_dvd_of_pos_lt (Nat.le_add_left 1 c')
          (Nat.lt_of_le_of_lt (hcv ▸ Nat.le_add_left (c' + 1) u) hv))
  cases Nat.le_total j j' with
  | inl hle => exact key hle hj' h
  | inr hle => exact (key hle hj (cong_symm h)).symm

end Prime

/-! ## Onto from injective, for lists -/

theorem natbeq_iff : ∀ a b : Nat, Nat.beq a b = true ↔ a = b :=
  fun a b => ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ beq_self a⟩

/-- Map, with its own lemmas. -/
def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: l => f a :: mapL f l

theorem length_mapL {α β : Type} (f : α → β) : ∀ l : List α, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (length_mapL f l)

theorem mem_mapL {α β : Type} (f : α → β) {b : β} : ∀ {l : List α}, b ∈ mapL f l → ∃ a, a ∈ l ∧ f a = b
  | [], h => absurd h not_mem_nil
  | a :: _, h => (mem_cons_iff.1 h).elim (fun e => ⟨a, List.Mem.head _, e.symm⟩)
      (fun h' => let ⟨a', ha', e⟩ := mem_mapL f h'; ⟨a', List.Mem.tail _ ha', e⟩)

theorem mapL_mem {α β : Type} (f : α → β) {a : α} : ∀ {l : List α}, a ∈ l → f a ∈ mapL f l
  | [], h => absurd h not_mem_nil
  | _ :: _, h => (mem_cons_iff.1 h).elim (fun e => by rw [e]; exact List.Mem.head _)
      (fun h' => List.Mem.tail _ (mapL_mem f h'))

theorem nodup_mapL {α β : Type} (f : α → β) : ∀ {l : List α}, Nodup l →
    (∀ a a', a ∈ l → a' ∈ l → f a = f a' → a = a') → Nodup (mapL f l)
  | [], _, _ => trivial
  | a :: l, hl, hinj => ⟨fun h => let ⟨a', ha', e⟩ := mem_mapL f h
      hl.1 ((hinj a' a (List.Mem.tail _ ha') (List.Mem.head _) e) ▸ ha'),
    nodup_mapL f hl.2 (fun x y hx hy => hinj x y (List.Mem.tail _ hx) (List.Mem.tail _ hy))⟩

/-- **A list without duplicates inside another, at least as long, contains it.** -/
theorem contains_of_length : ∀ (M L : List Nat), Nodup M → Nodup L → (∀ m, m ∈ M → m ∈ L) →
    L.length ≤ M.length → ∀ y, y ∈ L → y ∈ M
  | [], L, _, _, _, hl, y, hy => by
    cases L with
    | nil => exact absurd hy not_mem_nil
    | cons _ _ => exact absurd hl (Nat.not_succ_le_zero _)
  | m :: M, L, hM, hL, hsub, hl, y, hy => by
    have hmL : m ∈ L := hsub m (List.Mem.head _)
    have hlen := length_rem Nat.beq natbeq_iff hmL
    have ih := contains_of_length M (rem Nat.beq m L) hM.2 (nodup_rem Nat.beq hL)
      (fun m' hm' => mem_rem_of Nat.beq natbeq_iff (hsub m' (List.Mem.tail _ hm'))
        (fun e => hM.1 (e ▸ hm')))
      (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hlen) hl))
    cases hb : Nat.beq y m with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact List.Mem.head _
    | false => exact List.Mem.tail _ (ih y (mem_rem_of Nat.beq natbeq_iff hy (ne_of_beq_false Nat.beq natbeq_iff hb)))

/-! ## Inverses modulo a prime -/

/-- The first entry passing a test, or `0`. -/
def findN (q : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => match q a with
    | true => a
    | false => findN q l

theorem findN_spec (q : Nat → Bool) : ∀ {l : List Nat}, (∃ x, x ∈ l ∧ q x = true) →
    findN q l ∈ l ∧ q (findN q l) = true
  | [], ⟨_, hx, _⟩ => absurd hx not_mem_nil
  | a :: l, ⟨x, hx, hq⟩ => by
    show (match q a with | true => a | false => findN q l) ∈ a :: l ∧
      q (match q a with | true => a | false => findN q l) = true
    cases ha : q a with
    | true => exact ⟨List.Mem.head _, ha⟩
    | false =>
      have hx' : x ∈ l := (mem_cons_iff.1 hx).elim (fun e => absurd (e ▸ hq) (by rw [ha]; exact fun h => Bool.noConfusion h)) id
      have ⟨h1, h2⟩ := findN_spec q ⟨x, hx', hq⟩
      exact ⟨List.Mem.tail _ h1, h2⟩

section Inverse

variable {p : Nat} (hp : IsPrime p)

/-- **An injective map of a finite list without duplicates into itself is onto.** -/
theorem inj_onto (f : Nat → Nat) {l : List Nat} (hl : Nodup l) (hm : ∀ a, a ∈ l → f a ∈ l)
    (hi : ∀ a a', a ∈ l → a' ∈ l → f a = f a' → a = a') : ∀ y, y ∈ l → ∃ x, x ∈ l ∧ f x = y := fun y hy =>
  mem_mapL f (contains_of_length (mapL f l) l (nodup_mapL f hl hi) hl
    (fun m h => let ⟨j,hj,e⟩ := mem_mapL f h; e ▸ hm j hj) (Nat.le_of_eq (length_mapL f l).symm) y hy)

/-- The inverse modulo `p`, found among `1, …, p − 1`. -/
def invm (a : Nat) : Nat := findN (fun b => Nat.beq (res (prime_pos hp) (a * b)) 1) (rng (p - 1))

include hp in
theorem lt_of_mem_rng_pred {b : Nat} (hb : b ∈ rng (p - 1)) : b < p :=
  Nat.lt_of_le_of_lt (mem_rng.1 hb).2 (by
    cases p with
    | zero => exact absurd hp.1 (Nat.not_succ_le_zero 1)
    | succ q => exact Nat.lt_succ_self q)

include hp in
theorem mem_rng_pred {b : Nat} (h1 : 1 ≤ b) (h2 : b < p) : b ∈ rng (p - 1) :=
  mem_rng.2 ⟨h1, by cases p with
    | zero => exact absurd h2 (Nat.not_succ_le_zero b)
    | succ q => exact Nat.le_of_lt_succ h2⟩

include hp in
/-- **Every unit has an inverse modulo `p`.** -/
theorem invm_spec {a : Nat} (ha1 : 1 ≤ a) (ha : a < p) :
    invm hp a ∈ rng (p - 1) ∧ Cong p (a * invm hp a) 1 := by
  have hp0 := prime_pos hp
  let f : Nat → Nat := fun j => res hp0 (a * j)
  have hf : ∀ j, j ∈ rng (p - 1) → f j ∈ rng (p - 1) := fun j hj =>
    mem_rng_pred hp (Nat.pos_of_ne_zero (fun h0 => by
      have hc : Cong p (a * j) 0 := cong_trans (cong_res hp0 _) (cong_of_eq h0)
      cases prime_dvd_mul hp (dvd_of_cong_zero hp0 hc) with
      | inl h => exact not_dvd_of_pos_lt ha1 ha h
      | inr h => exact not_dvd_of_pos_lt (mem_rng.1 hj).1 (lt_of_mem_rng_pred hp hj) h)) (res_lt hp0 _)
  have hinj : ∀ j j', j ∈ rng (p - 1) → j' ∈ rng (p - 1) → f j = f j' → j = j' := fun j j' hj hj' e =>
    mul_inj hp ha1 ha (lt_of_mem_rng_pred hp hj) (lt_of_mem_rng_pred hp hj')
      (cong_trans (cong_res hp0 _) (cong_trans (cong_of_eq e) (cong_symm (cong_res hp0 _))))
  have h1 : 1 ∈ mapL f (rng (p - 1)) :=
    contains_of_length (mapL f (rng (p - 1))) (rng (p - 1)) (nodup_mapL f (nodup_rng _) hinj) (nodup_rng _)
      (fun m hm => let ⟨j, hj, e⟩ := mem_mapL f hm; e ▸ hf j hj)
      (Nat.le_of_eq (length_mapL f _).symm) 1 (mem_rng_pred hp (Nat.le_refl 1) hp.1)
  obtain ⟨j, hj, hjf⟩ := mem_mapL f h1
  have ⟨hm, hq⟩ := findN_spec (fun b => Nat.beq (res hp0 (a * b)) 1) (l := rng (p - 1))
    ⟨j, hj, by show Nat.beq (f j) 1 = true; rw [hjf]; rfl⟩
  exact ⟨hm, cong_trans (cong_res hp0 _) (cong_of_eq (Nat.eq_of_beq_eq_true hq))⟩

include hp in
/-- **The inverse is unique.** -/
theorem invm_unique {a b : Nat} (ha1 : 1 ≤ a) (ha : a < p) (hb : b ∈ rng (p - 1)) (hab : Cong p (a * b) 1) :
    invm hp a = b :=
  have ⟨hm, hc⟩ := invm_spec hp ha1 ha
  mul_inj hp ha1 ha (lt_of_mem_rng_pred hp hm) (lt_of_mem_rng_pred hp hb) (cong_trans hc (cong_symm hab))

include hp in
theorem invm_invm {a : Nat} (ha1 : 1 ≤ a) (ha : a < p) : invm hp (invm hp a) = a :=
  have ⟨hm, hc⟩ := invm_spec hp ha1 ha
  invm_unique hp (mem_rng.1 hm).1 (lt_of_mem_rng_pred hp hm) (mem_rng_pred hp ha1 ha)
    (cong_trans (cong_of_eq (Nat.mul_comm _ _)) hc)

include hp in
/-- **Only `1` and `p − 1` are their own inverses.** -/
theorem self_inverse {a : Nat} (ha1 : 1 ≤ a) (ha : a < p) (h : Cong p (a * a) 1) : a = 1 ∨ a + 1 = p := by
  obtain ⟨c, hc⟩ := Nat.le.dest ha1
  subst hc
  have e : (1 + c) * (1 + c) = 1 + c * (c + 2) :=
    nat_eq_of_check (nenv [c]) ((1 + Ring.v 0) * (1 + Ring.v 0)) (1 + Ring.v 0 * (Ring.v 0 + 2)) rfl rfl rfl
  rw [e] at h
  have hd : Divides p (c * (c + 2)) := dvd_of_cong_zero (prime_pos hp) (cong_add_left_cancel (p := p) (c := 1) h)
  cases prime_dvd_mul hp hd with
  | inl hpc =>
    cases c with
    | zero => exact Or.inl rfl
    | succ c' => exact absurd hpc (not_dvd_of_pos_lt (Nat.le_add_left 1 c')
        (Nat.lt_of_le_of_lt (Nat.le_add_left (c' + 1) 1) ha))
  | inr hpc2 =>
    obtain ⟨d, hd⟩ := hpc2
    cases d with
    | zero => exact absurd (hd.trans (Nat.mul_zero p)) (fun h => Nat.noConfusion h)
    | succ d' =>
      cases d' with
      | zero => exact Or.inr ((nat_eq_of_check (nenv [c]) (1 + Ring.v 0 + 1) (Ring.v 0 + 2) rfl rfl rfl).trans
          (hd.trans (Nat.mul_one p)))
      | succ d'' =>
        have hle : p * 2 ≤ c + 2 := hd ▸ Nat.mul_le_mul (Nat.le_refl p) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d'')))
        have hlt : c + 2 < p * 2 := by
          have h2 : c + 2 ≤ p := Nat.le_trans (Nat.le_of_eq (nat_eq_of_check (nenv [c]) (Ring.v 0 + 2) (1 + Ring.v 0 + 1) rfl rfl rfl)) ha
          exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (prime_pos hp))
            (Nat.le_of_eq (Nat.mul_two p).symm))
        exact absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)

end Inverse

/-! ## Wilson's theorem -/

theorem prodL_rem {b : Nat} : ∀ {l : List Nat}, b ∈ l → prodL l = b * prodL (rem Nat.beq b l)
  | [], h => absurd h not_mem_nil
  | c :: l, h => by
    show c * prodL l = b * prodL (match Nat.beq b c with | true => l | false => c :: rem Nat.beq b l)
    cases hb : Nat.beq b c with
    | true => rw [Nat.eq_of_beq_eq_true hb]
    | false =>
      have h' : b ∈ l := (mem_cons_iff.1 h).elim (fun e => absurd e (ne_of_beq_false Nat.beq natbeq_iff hb)) id
      show c * prodL l = b * (c * prodL (rem Nat.beq b l))
      rw [prodL_rem h', Distinction.mul_left_comm']

theorem prodL_rng : ∀ n, prodL (rng n) = fact n
  | 0 => rfl
  | n + 1 => congrArg ((n + 1) * ·) (prodL_rng n)

section Wilson

variable {p : Nat} (hp : IsPrime p)

include hp in
/-- **Pairing each unit with its inverse**: a list of units without duplicates, closed under
inverses and containing no self-inverse, has product `1` modulo `p`. -/
theorem prod_pairs : ∀ (n : Nat) (L : List Nat), L.length ≤ n → Nodup L → (∀ a, a ∈ L → 1 ≤ a ∧ a < p) →
    (∀ a, a ∈ L → invm hp a ∈ L) → (∀ a, a ∈ L → invm hp a ≠ a) → Cong p (prodL L) 1
  | _, [], _, _, _, _, _ => cong_refl p 1
  | 0, _ :: _, hn, _, _, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, a :: l, hn, hd, hb, hc, hf => by
    have ha := hb a (List.Mem.head _)
    have hbl : invm hp a ∈ l := (mem_cons_iff.1 (hc a (List.Mem.head _))).elim (fun e => absurd e (hf a (List.Mem.head _))) id
    have hlen := length_rem Nat.beq natbeq_iff hbl
    have ih := prod_pairs n (rem Nat.beq (invm hp a) l)
      (Nat.le_trans (Nat.le_of_lt (hlen ▸ Nat.lt_succ_self _)) (Nat.le_of_succ_le_succ hn))
      (nodup_rem Nat.beq hd.2)
      (fun c hcm => hb c (List.Mem.tail _ (mem_of_mem_rem Nat.beq hcm)))
      (fun c hcm =>
        have hcl := mem_of_mem_rem Nat.beq hcm
        have hcb := ne_of_mem_rem Nat.beq natbeq_iff hd.2 hcm
        have hcc := hb c (List.Mem.tail _ hcl)
        have hic : invm hp c ∈ l := (mem_cons_iff.1 (hc c (List.Mem.tail _ hcl))).elim
          (fun e => absurd ((invm_invm hp hcc.1 hcc.2).symm.trans (congrArg (invm hp) e)) hcb) id
        mem_rem_of Nat.beq natbeq_iff hic (fun e => hd.1 (by
          have : c = a := (invm_invm hp hcc.1 hcc.2).symm.trans ((congrArg (invm hp) e).trans (invm_invm hp ha.1 ha.2))
          rw [← this]; exact hcl)))
      (fun c hcm => hf c (List.Mem.tail _ (mem_of_mem_rem Nat.beq hcm)))
    show Cong p (a * prodL l) 1
    rw [prodL_rem hbl, ← Distinction.mul_assoc']
    exact cong_trans (cong_mul (invm_spec hp ha.1 ha.2).2 ih) (cong_refl p 1)

include hp in
/-- **Wilson's theorem**: `(p − 1)! ≡ p − 1 (mod p)` for a prime `p ≥ 3`. -/
theorem wilson (h3 : 3 ≤ p) : Cong p (fact (p - 1)) (p - 1) := by
  obtain ⟨n0, hn⟩ := Nat.le.dest h3
  have hn' : n0 + 3 = p := (Nat.add_comm _ _).trans hn
  subst hn'
  have h1 : 1 ∈ rng (n0 + 1) := mem_rng.2 ⟨Nat.le_refl 1, Nat.le_add_left 1 n0⟩
  have inv1 : invm hp 1 = 1 := invm_unique hp (Nat.le_refl 1) (Nat.lt_of_le_of_lt (Nat.le_add_left 1 (n0 + 1)) (Nat.lt_succ_self _))
    (mem_rng.2 ⟨Nat.le_refl 1, Nat.le_add_left 1 (n0 + 1)⟩) (cong_refl _ _)
  have invt : invm hp (n0 + 2) = n0 + 2 := invm_unique hp (Nat.le_add_left 1 (n0 + 1)) (Nat.lt_succ_self _)
    (mem_rng.2 ⟨Nat.le_add_left 1 (n0 + 1), Nat.le_refl _⟩)
    ⟨0, n0 + 1, nat_eq_of_check (nenv [n0]) ((Ring.v 0 + 2) * (Ring.v 0 + 2) + (Ring.v 0 + 3) * 0) (1 + (Ring.v 0 + 3) * (Ring.v 0 + 1)) rfl rfl rfl⟩
  have hM := prod_pairs hp _ (rem Nat.beq 1 (rng (n0 + 1))) (Nat.le_refl _) (nodup_rem Nat.beq (nodup_rng _))
    (fun c hc => have hr := mem_rng.1 (mem_of_mem_rem Nat.beq hc)
      ⟨hr.1, Nat.lt_of_le_of_lt hr.2 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))⟩)
    (fun c hc =>
      have hr := mem_rng.1 (mem_of_mem_rem Nat.beq hc)
      have hc1 := ne_of_mem_rem Nat.beq natbeq_iff (nodup_rng _) hc
      have hcp : c < n0 + 3 := Nat.lt_of_le_of_lt hr.2 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
      have ⟨him, _⟩ := invm_spec hp hr.1 hcp
      have hi := mem_rng.1 him
      have hne_top : invm hp c ≠ n0 + 2 := fun e => by
        have : c = n0 + 2 := (invm_invm hp hr.1 hcp).symm.trans ((congrArg (invm hp) e).trans invt)
        exact absurd (this ▸ hr.2) (Nat.not_succ_le_self _)
      have hne_one : invm hp c ≠ 1 := fun e => hc1 ((invm_invm hp hr.1 hcp).symm.trans ((congrArg (invm hp) e).trans inv1))
      mem_rem_of Nat.beq natbeq_iff (mem_rng.2 ⟨hi.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi.2 hne_top)⟩) hne_one)
    (fun c hc e =>
      have hr := mem_rng.1 (mem_of_mem_rem Nat.beq hc)
      have hc1 := ne_of_mem_rem Nat.beq natbeq_iff (nodup_rng _) hc
      have hcp : c < n0 + 3 := Nat.lt_of_le_of_lt hr.2 (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
      have hcc : Cong (n0 + 3) (c * c) 1 := by
        have h := (invm_spec hp hr.1 hcp).2
        rw [e] at h; exact h
      (self_inverse hp hr.1 hcp hcc).elim hc1 (fun h => absurd (Nat.le_trans (Nat.le_of_eq (Nat.succ.inj h).symm) hr.2)
        (Nat.not_succ_le_self _)))
  show Cong (n0 + 3) (fact (n0 + 2)) (n0 + 2)
  rw [← prodL_rng (n0 + 2)]
  show Cong (n0 + 3) ((n0 + 2) * prodL (rng (n0 + 1))) (n0 + 2)
  rw [prodL_rem h1, Nat.one_mul]
  exact cong_trans (cong_mul (cong_refl _ (n0 + 2)) hM) (cong_of_eq (Nat.mul_one _))

end Wilson

/-- **Wilson's theorem, for every prime**: `(p − 1)! ≡ p − 1 (mod p)`. -/
theorem wilson_all {p : Nat} (hp : IsPrime p) : Cong p (fact (p-1)) (p-1) :=
  match Nat.lt_or_ge 2 p with
  | Or.inl h => wilson hp h
  | Or.inr h => by rw [Nat.le_antisymm h hp.1]; exact cong_refl _ _

theorem self_inverse_conv {p a : Nat} (h : a = 1 ∨ a + 1 = p) (ha : 1 ≤ a) : Cong p (a*a) 1 := by
  cases h with
  | inl h => subst h; exact cong_refl _ _
  | inr h => subst h
             obtain ⟨c, rfl⟩ := pos_of_le ha
             exact ⟨0, c, nat_eq_of_check (nenv [c]) ((1+Ring.v 0)*(1+Ring.v 0) + (1+Ring.v 0+1)*0) (1 + (1+Ring.v 0+1)*Ring.v 0) rfl rfl rfl⟩

/-- **Exactly `1` and `p − 1` are their own inverses.** -/
theorem self_inverse_iff {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (ha : a < p) :
    Cong p (a * a) 1 ↔ a = 1 ∨ a + 1 = p :=
  ⟨self_inverse hp ha1 ha, fun h => self_inverse_conv h ha1⟩

/-! ## −1 is a square modulo a prime `4k + 1` -/

/-- `(p − 1)(p − 2) ⋯ (p − m)`. -/
def Hp (p : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => Hp p m * (p - (m + 1))

theorem fact_split (p : Nat) : ∀ m n, m + n + 1 = p → fact (p - 1) = Hp p m * fact n
  | 0, n, h => by
    subst h
    show fact (0 + n) = 1 * fact n
    rw [Nat.zero_add, Nat.one_mul]
  | m + 1, n, h => by
    have ih := fact_split p m (n + 1) (((nat_eq_of_check (nenv [m, n]) (Ring.v 0 + (Ring.v 1 + 1) + 1) (Ring.v 0 + 1 + Ring.v 1 + 1) rfl rfl rfl).trans h))
    rw [ih]
    show Hp p m * ((n + 1) * fact n) = Hp p m * (p - (m + 1)) * fact n
    have hs : p - (m + 1) = n + 1 := by
      rw [← h, show m + 1 + n + 1 = (m + 1) + (n + 1) from nat_eq_of_check (nenv [m, n]) (Ring.v 0 + 1 + Ring.v 1 + 1) ((Ring.v 0 + 1) + (Ring.v 1 + 1)) rfl rfl rfl]
      exact add_sub_left' _ _
    rw [hs, Distinction.mul_assoc']

/-- `(p − a)(p − (a + 1)) ≡ a(a + 1)`: pairs from the top match pairs from the bottom. -/
theorem Hp_pairs (p : Nat) : ∀ i, 2 * i ≤ p → Cong p (Hp p (2 * i)) (fact (2 * i))
  | 0, _ => cong_refl p 1
  | i + 1, h => by
    have ih := Hp_pairs p i (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_succ i)) h)
    obtain ⟨b, hb⟩ := Nat.le.dest h
    subst hb
    have hs1 : 2 * (i + 1) + b - (2 * i + 1) = b + 1 := by
      rw [show 2 * (i + 1) + b = (2 * i + 1) + (b + 1) from nat_eq_of_check (nenv [i, b]) (2 * (Ring.v 0 + 1) + Ring.v 1) ((2 * Ring.v 0 + 1) + (Ring.v 1 + 1)) rfl rfl rfl]
      exact add_sub_left' _ _
    have hs2 : 2 * (i + 1) + b - (2 * i + 1 + 1) = b := by
      rw [show 2 * (i + 1) + b = (2 * i + 1 + 1) + b from nat_eq_of_check (nenv [i, b]) (2 * (Ring.v 0 + 1) + Ring.v 1) ((2 * Ring.v 0 + 1 + 1) + Ring.v 1) rfl rfl rfl]
      exact add_sub_left' _ _
    have hpair : Cong (2 * (i + 1) + b) ((b + 1) * b) ((2 * i + 1) * (2 * i + 2)) :=
      ⟨(2 * i + 1) + (2 * i + 2), 2 * (i + 1) + b,
        nat_eq_of_check (nenv [i, b]) ((Ring.v 1 + 1) * Ring.v 1 + (2 * (Ring.v 0 + 1) + Ring.v 1) * ((2 * Ring.v 0 + 1) + (2 * Ring.v 0 + 2))) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 2) + (2 * (Ring.v 0 + 1) + Ring.v 1) * (2 * (Ring.v 0 + 1) + Ring.v 1)) rfl rfl rfl⟩
    show Cong _ (Hp (2 * (i + 1) + b) (2 * i) * (2 * (i + 1) + b - (2 * i + 1)) * (2 * (i + 1) + b - (2 * i + 1 + 1)))
      ((2 * i + 1 + 1) * ((2 * i + 1) * fact (2 * i)))
    rw [hs1, hs2, Distinction.mul_assoc']
    exact cong_trans (cong_mul ih hpair) (cong_of_eq
      (nat_eq_of_check (nenv [fact (2 * i), i]) (Ring.v 0 * ((2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 2))) ((2 * Ring.v 1 + 1 + 1) * ((2 * Ring.v 1 + 1) * Ring.v 0)) rfl rfl rfl))

/-- **`−1` is a square modulo a prime `p = 4k + 1`**: `p` divides `((2k)!)² + 1`. -/
theorem minus_one_square {p k : Nat} (hp : IsPrime p) (hk : p = 4 * k + 1) (hk1 : 1 ≤ k) :
    Divides p (fact (2 * k) * fact (2 * k) + 1) := by
  have h3 : 3 ≤ p := by
    rw [hk]
    exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 3 ≤ 4 * 1 + 1)
      (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 4) hk1))
  have hw := wilson hp h3
  have hsplit := fact_split p (2 * k) (2 * k) (by rw [hk]; exact nat_eq_of_check (nenv [k]) (2 * Ring.v 0 + 2 * Ring.v 0 + 1) (4 * Ring.v 0 + 1) rfl rfl rfl)
  have hpair := Hp_pairs p k (by rw [hk]; exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl : 2 ≤ 4) (Nat.le_refl k)) (Nat.le_succ _))
  have hsq : Cong p (fact (2 * k) * fact (2 * k)) (p - 1) :=
    cong_trans (cong_mul (cong_symm hpair) (cong_refl p _)) (hsplit ▸ hw)
  apply dvd_of_cong_zero (prime_pos hp)
  have hp1 : p - 1 + 1 = p := by rw [hk]; rfl
  exact cong_trans (cong_add hsq (cong_refl p 1)) (cong_trans (cong_of_eq hp1) ⟨0, 1, by rw [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]⟩)

end Squares

end Geometry

