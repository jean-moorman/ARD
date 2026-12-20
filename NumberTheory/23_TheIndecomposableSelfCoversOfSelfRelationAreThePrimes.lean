import NumberTheory.«22_ReadingBackSelfRelationIsDivisionWithRemainder»

/-!
# 23 — The indecomposable self-covers of self-relation are the primes

* A cover `Seg n` is **decomposable** when it is a nontrivial reading, `Seg n ≅ Seg a × Seg b`
  with `1 < a` and `1 < b`; it is **indecomposable** when `1 < n` and every reading of it has a
  trivial factor. Indecomposable covers are exactly the primes (`indecomposable_iff_prime`).
  The two ends are excluded: `Seg 0` is empty and `Seg 1 ≅ Unit` (`seg_one_iso_unit`).
* Primality is decidable, by a computed bounded search (`decBoundedExists`, `decDecomp`,
  `decIsPrime`); every `n > 1` is prime or decomposable, and not both (`prime_or_decomposable`,
  `not_prime_of_decomp`). Neither end is decomposable or indecomposable (`ends_not_decomposable`,
  `ends_not_indecomposable`); the covers built by carrying behave the same
  (`count_indecomposable_iff_prime`).
* `2` and `3` are prime; the first decomposable cover is `Seg 4 ≅ Seg 2 × Seg 2`, the binary
  read against itself (`prime_of_lt_four`, `decomposable_four`).
* Every cover of size at least `2` has an indecomposable factor (`exists_prime_dvd`), and every
  cover of positive size is a reading of indecomposable covers (`exists_prime_factorization`,
  `segProdIso`).
* There are infinitely many primes: a prime divisor of `n! + 1` exceeds `n` (`exists_prime_gt`).
* **Euclid's lemma**: a prime dividing a product divides a factor (`prime_dvd_mul`), proved by
  descent using division with remainder (22): dividing `p` by a smaller witness leaves a smaller
  witness (`euclid_aux`). Equivalently, an indecomposable cover dividing a reading divides one of
  its factors.

* **Uniqueness of factorization**: two lists of primes with the same product contain every
  number equally often, i.e. have the same multiplicities (`factorization_unique`); together with existence this is the
  fundamental theorem of arithmetic (`fundamental_theorem`). Cover form: two readings of a
  cover by indecomposable covers use the same covers with the same multiplicities
  (`reading_unique`).

List membership, erasure and counting are defined here directly (`MemL`, `eraseL`, `countL`)
rather than taken from core's list library. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Divisibility and primes -/

/-- `p` is prime: greater than `1`, and every factorization has a factor `1`. -/
def IsPrime (p : Nat) : Prop := 1 < p ∧ ∀ a b, a * b = p → a = 1 ∨ b = 1

theorem isPrime_def (p : Nat) : IsPrime p = (1 < p ∧ ∀ a b, a * b = p → a = 1 ∨ b = 1) := rfl

/-! ## Indecomposable covers -/

/-- `Seg n` is a nontrivial reading of two covers. -/
def Decomposable (n : Nat) : Prop :=
  ∃ a b, 1 < a ∧ 1 < b ∧ Nonempty (Iso (Seg n) (Seg a × Seg b))

/-- `Decomposable n` unfolds to its defining statement. -/
theorem decomposable_def (n : Nat) :
    Decomposable n = ∃ a b, 1 < a ∧ 1 < b ∧ Nonempty (Iso (Seg n) (Seg a × Seg b)) := rfl

/-- `Seg p` is indecomposable: `1 < p` and every reading of it has a trivial factor. -/
def IndecomposableCover (p : Nat) : Prop :=
  1 < p ∧ ∀ a b, Nonempty (Iso (Seg p) (Seg a × Seg b)) → a = 1 ∨ b = 1

theorem indecomposableCover_def (p : Nat) : IndecomposableCover p =
    (1 < p ∧ ∀ a b, Nonempty (Iso (Seg p) (Seg a × Seg b)) → a = 1 ∨ b = 1) := rfl

/-- A cover is a reading of two covers exactly when its size is their product. -/
theorem iso_seg_prod_iff (n a b : Nat) : Nonempty (Iso (Seg n) (Seg a × Seg b)) ↔ n = a * b :=
  ⟨fun ⟨i⟩ => (nonempty_iso_seg_iff _ _).1 ⟨i.trans (segMulIso a b).symm⟩,
   fun e => by subst e; exact ⟨segMulIso a b⟩⟩

/-- Indecomposable covers are exactly the primes. -/
theorem indecomposable_iff_prime (p : Nat) : IndecomposableCover p ↔ IsPrime p :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun a b e => h₂ a b ((iso_seg_prod_iff p a b).2 e.symm)⟩,
   fun ⟨h₁, h₂⟩ => ⟨h₁, fun a b i => h₂ a b ((iso_seg_prod_iff p a b).1 i).symm⟩⟩

theorem decomposable_iff (n : Nat) : Decomposable n ↔ ∃ a b, 1 < a ∧ 1 < b ∧ a * b = n :=
  ⟨fun ⟨a, b, ha, hb, i⟩ => ⟨a, b, ha, hb, ((iso_seg_prod_iff n a b).1 i).symm⟩,
   fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha, hb, (iso_seg_prod_iff n a b).2 e.symm⟩⟩

/-- The unit cover is the posterior. -/
def seg_one_iso_unit : Iso (Seg 1) Unit :=
  ⟨fun _ => (), fun _ => ⟨0, Nat.zero_lt_one⟩,
   fun x => Subtype.ext (Nat.le_antisymm (Nat.zero_le _) (Nat.le_of_lt_succ x.property)),
   fun () => rfl⟩

/-! ## Deciding primality by bounded search -/

/-- Bounded existence is decidable. -/
def decBoundedExists (P : Nat → Prop) [DecidablePred P] : (k : Nat) → Decidable (∃ i, i < k ∧ P i)
  | 0 => isFalse fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h
  | k + 1 =>
    match decBoundedExists P k with
    | isTrue h => isTrue (let ⟨i, hi, hp⟩ := h; ⟨i, Nat.lt_succ_of_lt hi, hp⟩)
    | isFalse h =>
      if hk : P k then isTrue ⟨k, Nat.lt_succ_self k, hk⟩
      else isFalse fun ⟨i, hi, hp⟩ =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (fun h' => h ⟨i, h', hp⟩)
          (fun e => hk (e ▸ hp))

/-- Whether `n` has a nontrivial factorization with factors at most `n` is decidable. -/
def decDecomp (n : Nat) :
    Decidable (∃ a, a < n + 1 ∧ ∃ b, b < n + 1 ∧ (1 < a ∧ 1 < b ∧ a * b = n)) :=
  @decBoundedExists (fun a => ∃ b, b < n + 1 ∧ (1 < a ∧ 1 < b ∧ a * b = n))
    (fun a => decBoundedExists (fun b => 1 < a ∧ 1 < b ∧ a * b = n) (n + 1)) (n + 1)

theorem pos_of_mul_eq {a b n : Nat} (hn : 0 < n) (e : a * b = n) : 0 < a ∧ 0 < b := by
  constructor
  · cases a with
    | zero => exact absurd (e.symm.trans (Nat.zero_mul b)) (Nat.ne_of_gt hn)
    | succ a => exact Nat.zero_lt_succ a
  · cases b with
    | zero => exact absurd (e.symm.trans (Nat.mul_zero a)) (Nat.ne_of_gt hn)
    | succ b => exact Nat.zero_lt_succ b

theorem le_of_mul_eq_left {a b n : Nat} (hb : 0 < b) (e : a * b = n) : a ≤ n :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm)
    (Nat.le_trans (Nat.mul_le_mul_left a (Nat.succ_le_of_lt hb)) (Nat.le_of_eq e))

theorem le_of_mul_eq_right {a b n : Nat} (ha : 0 < a) (e : a * b = n) : b ≤ n :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm)
    (Nat.le_trans (Nat.mul_le_mul_right b (Nat.succ_le_of_lt ha)) (Nat.le_of_eq e))

theorem one_lt_of_pos_ne_one {a : Nat} (ha : 0 < a) (h : a ≠ 1) : 1 < a :=
  Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ha) (fun e => h e.symm)

/-- Every `n > 1` is prime or decomposable, decided without excluded middle. -/
theorem prime_or_decomposable (n : Nat) (hn : 1 < n) :
    IsPrime n ∨ ∃ a b, 1 < a ∧ 1 < b ∧ a * b = n :=
  match decDecomp n with
  | isTrue ⟨a, _, b, _, ha, hb, e⟩ => Or.inr ⟨a, b, ha, hb, e⟩
  | isFalse h => Or.inl ⟨hn, fun a b e =>
      have hpos := pos_of_mul_eq (Nat.lt_trans Nat.zero_lt_one hn) e
      match Nat.decEq a 1, Nat.decEq b 1 with
      | isTrue ha, _ => Or.inl ha
      | _, isTrue hb => Or.inr hb
      | isFalse ha, isFalse hb => absurd
          ⟨a, Nat.lt_succ_of_le (le_of_mul_eq_left hpos.2 e),
           b, Nat.lt_succ_of_le (le_of_mul_eq_right hpos.1 e),
           one_lt_of_pos_ne_one hpos.1 ha, one_lt_of_pos_ne_one hpos.2 hb, e⟩ h⟩

/-- A decomposable natural is not prime. -/
theorem not_prime_of_decomp {n a b : Nat} (ha : 1 < a) (hb : 1 < b) (e : a * b = n) :
    ¬ IsPrime n :=
  fun hp => (hp.2 a b e).elim (fun h => Nat.ne_of_gt ha h) (fun h => Nat.ne_of_gt hb h)

/-- If the bounded search finds no nontrivial factorization, `n > 1` is prime. -/
theorem prime_of_not_bounded {n : Nat} (hn : 1 < n)
    (h : ¬ ∃ a, a < n + 1 ∧ ∃ b, b < n + 1 ∧ (1 < a ∧ 1 < b ∧ a * b = n)) : IsPrime n :=
  ⟨hn, fun a b e =>
    have hpos := pos_of_mul_eq (Nat.lt_trans Nat.zero_lt_one hn) e
    match Nat.decEq a 1, Nat.decEq b 1 with
    | isTrue ha, _ => Or.inl ha
    | _, isTrue hb => Or.inr hb
    | isFalse ha, isFalse hb => absurd
        ⟨a, Nat.lt_succ_of_le (le_of_mul_eq_left hpos.2 e),
         b, Nat.lt_succ_of_le (le_of_mul_eq_right hpos.1 e),
         one_lt_of_pos_ne_one hpos.1 ha, one_lt_of_pos_ne_one hpos.2 hb, e⟩ h⟩

/-- Primality is decidable: a computed decision by bounded search. -/
def decIsPrime (n : Nat) : Decidable (IsPrime n) :=
  if h1 : 1 < n then
    match decDecomp n with
    | isTrue h =>
      isFalse fun hp => let ⟨_, _, _, _, ha, hb, e⟩ := h; not_prime_of_decomp ha hb e hp
    | isFalse h => isTrue (prime_of_not_bounded h1 h)
  else isFalse fun hp => h1 hp.1

/-- The two ends are not indecomposable. -/
theorem ends_not_indecomposable : ¬ IndecomposableCover 0 ∧ ¬ IndecomposableCover 1 :=
  ⟨fun h => Nat.not_lt_zero 1 h.1, fun h => Nat.lt_irrefl 1 h.1⟩

/-- The indecomposable covers built by carrying (`count n`, 15) are exactly the primes. -/
theorem count_indecomposable_iff_prime (n : Nat) :
    (1 < n ∧ ∀ a b, Nonempty (Iso (count n) (count a × count b)) → a = 1 ∨ b = 1) ↔ IsPrime n :=
  have key : ∀ a b, Nonempty (Iso (count n) (count a × count b)) ↔
      Nonempty (Iso (Seg n) (Seg a × Seg b)) :=
    fun a b =>
      ⟨fun ⟨i⟩ => ⟨(countIsoSeg n).symm.trans (i.trans (Iso.prodCongr (countIsoSeg a) (countIsoSeg b)))⟩,
       fun ⟨i⟩ => ⟨(countIsoSeg n).trans (i.trans (Iso.prodCongr (countIsoSeg a) (countIsoSeg b)).symm)⟩⟩
  ⟨fun ⟨h1, h2⟩ => (indecomposable_iff_prime n).1 ⟨h1, fun a b i => h2 a b ((key a b).2 i)⟩,
   fun hp => let ⟨h1, h2⟩ := (indecomposable_iff_prime n).2 hp
     ⟨h1, fun a b i => h2 a b ((key a b).1 i)⟩⟩

/-! ## The first primes and the first decomposable cover -/

/-- Every `n` with `1 < n < 4` is prime. -/
theorem prime_of_lt_four {n : Nat} (h₁ : 1 < n) (h₄ : n < 4) : IsPrime n :=
  (prime_or_decomposable n h₁).elim id fun ⟨_, _, ha, hb, e⟩ =>
    absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq e)) h₄)
      (Nat.lt_irrefl 4)

theorem prime_two : IsPrime 2 := prime_of_lt_four Nat.one_lt_two (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))

theorem prime_three : IsPrime 3 := prime_of_lt_four (Nat.lt_succ_of_lt Nat.one_lt_two) (Nat.lt_succ_self 3)

/-- The binary read against itself: `Seg 4 ≅ Seg 2 × Seg 2`, the first decomposable cover. -/
theorem decomposable_four : Decomposable 4 :=
  ⟨2, 2, Nat.one_lt_two, Nat.one_lt_two, (iso_seg_prod_iff 4 2 2).2 rfl⟩

/-- No cover of size below `4` is decomposable. -/
theorem not_decomposable_lt_four {n : Nat} (h₄ : n < 4) : ¬ Decomposable n :=
  fun h => let ⟨_, _, ha, hb, e⟩ := (decomposable_iff n).1 h
    absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq e)) h₄)
      (Nat.lt_irrefl 4)

/-- The two ends are not decomposable either. -/
theorem ends_not_decomposable : ¬ Decomposable 0 ∧ ¬ Decomposable 1 :=
  ⟨not_decomposable_lt_four (Nat.zero_lt_succ 3),
   not_decomposable_lt_four (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩

/-! ## Indecomposable factors and factorization -/

theorem exists_prime_dvd_aux : ∀ k n, n ≤ k → 1 < n → ∃ p, IsPrime p ∧ Divides p n
  | 0, _, hk, hn => absurd (Nat.lt_of_lt_of_le hn hk) (Nat.not_lt_zero 1)
  | k + 1, n, hk, hn =>
    match prime_or_decomposable n hn with
    | Or.inl hp => ⟨n, hp, 1, (Nat.mul_one n).symm⟩
    | Or.inr ⟨a, b, ha, hb, e⟩ =>
      have hapos : 0 < a := Nat.lt_trans Nat.zero_lt_one ha
      have hlt : a < n := Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one a).symm)
          (Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl a) hb hapos)) (Nat.le_of_eq e)
      let ⟨p, hp, hpa⟩ := exists_prime_dvd_aux k a
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hk)) ha
      ⟨p, hp, divides_trans hpa ⟨b, e.symm⟩⟩

/-- Every cover of size at least `2` has an indecomposable factor. -/
theorem exists_prime_dvd (n : Nat) (hn : 1 < n) : ∃ p, IsPrime p ∧ Divides p n :=
  exists_prime_dvd_aux n n (Nat.le_refl n) hn

/-- Product of a list of naturals. -/
def prodL : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodL xs

/-- Every entry of a list is prime. -/
def AllPrime : List Nat → Prop
  | [] => True
  | x :: xs => IsPrime x ∧ AllPrime xs

theorem prodL_append : ∀ l₁ l₂ : List Nat, prodL (l₁ ++ l₂) = prodL l₁ * prodL l₂
  | [], _ => (Nat.one_mul _).symm
  | x :: xs, l₂ => (congrArg (x * ·) (prodL_append xs l₂)).trans (mul_assoc' _ _ _).symm

theorem allPrime_append : ∀ l₁ l₂ : List Nat, AllPrime l₁ → AllPrime l₂ → AllPrime (l₁ ++ l₂)
  | [], _, _, h₂ => h₂
  | _ :: xs, l₂, ⟨hx, hxs⟩, h₂ => ⟨hx, allPrime_append xs l₂ hxs h₂⟩

theorem exists_factorization_aux : ∀ k n, n ≤ k → 0 < n →
    ∃ l : List Nat, AllPrime l ∧ prodL l = n
  | 0, _, hk, hn => absurd (Nat.lt_of_lt_of_le hn hk) (Nat.lt_irrefl 0)
  | k + 1, n, hk, hn =>
    match Nat.decEq n 1 with
    | isTrue h1 => ⟨[], trivial, h1.symm⟩
    | isFalse h1 =>
      match prime_or_decomposable n (one_lt_of_pos_ne_one hn h1) with
      | Or.inl hp => ⟨[n], ⟨hp, trivial⟩, Nat.mul_one n⟩
      | Or.inr ⟨a, b, ha, hb, e⟩ =>
        have hapos : 0 < a := Nat.lt_trans Nat.zero_lt_one ha
        have hbpos : 0 < b := Nat.lt_trans Nat.zero_lt_one hb
        have hla : a < n := Nat.lt_of_lt_of_le
          (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one a).symm)
            (Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl a) hb hapos)) (Nat.le_of_eq e)
        have hlb : b < n := Nat.lt_of_lt_of_le
          (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul b).symm)
            (Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_refl b) hbpos)) (Nat.le_of_eq e)
        let ⟨la, hpa, ea⟩ := exists_factorization_aux k a
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hla hk)) hapos
        let ⟨lb, hpb, eb⟩ := exists_factorization_aux k b
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlb hk)) hbpos
        ⟨la ++ lb, allPrime_append la lb hpa hpb,
          (prodL_append la lb).trans ((congrArg (· * prodL lb) ea).trans
            ((congrArg (a * ·) eb).trans e))⟩

/-- Every positive natural is a product of primes. -/
theorem exists_prime_factorization (n : Nat) (hn : 0 < n) :
    ∃ l : List Nat, AllPrime l ∧ prodL l = n :=
  exists_factorization_aux n n (Nat.le_refl n) hn

/-- The reading of a list of covers. -/
def segProd : List Nat → Type
  | [] => Unit
  | x :: xs => Seg x × segProd xs

/-- A cover of size `prodL l` is the reading of the covers in `l`. -/
def segProdIso : (l : List Nat) → Iso (Seg (prodL l)) (segProd l)
  | [] => seg_one_iso_unit
  | x :: xs => (segMulIso x (prodL xs)).trans (Iso.prodCongr (Iso.refl _) (segProdIso xs))

/-- Every cover of positive size is a reading of indecomposable covers. -/
theorem exists_indecomposable_reading (n : Nat) (hn : 0 < n) :
    ∃ l : List Nat, AllPrime l ∧ Nonempty (Iso (Seg n) (segProd l)) :=
  let ⟨l, hl, e⟩ := exists_prime_factorization n hn
  ⟨l, hl, ⟨e ▸ segProdIso l⟩⟩


/-! ## Euclid's lemma -/

/-- A prime has no divisor strictly between `1` and itself. -/
theorem prime_no_mid_divisor {p a : Nat} (hp : IsPrime p) (h₁ : 1 < a) (h₂ : a < p) :
    ¬ Divides a p :=
  fun ⟨c, e⟩ => (hp.2 a c e.symm).elim (fun h => Nat.ne_of_gt h₁ h)
    (fun h => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h₂
      (Nat.le_of_eq (e.trans ((congrArg (a * ·) h).trans (Nat.mul_one a))))))

/-- Descent: a witness `0 < a < p` with `p ∣ a * b` yields `p ∣ b`. -/
theorem euclid_aux {p b : Nat} (hp : IsPrime p) :
    ∀ k a, a ≤ k → 0 < a → a < p → Divides p (a * b) → Divides p b
  | 0, _, hk, ha, _, _ => absurd (Nat.lt_of_lt_of_le ha hk) (Nat.lt_irrefl 0)
  | k + 1, a, hk, ha, hap, hdiv =>
    match Nat.decEq a 1 with
    | isTrue h1 => by
      subst h1
      exact Eq.subst (motive := fun t => Divides p t) (Nat.one_mul b) hdiv
    | isFalse h1 =>
      have ha1 : 1 < a := one_lt_of_pos_ne_one ha h1
      match div_mod_exists p ha with
      | ⟨q, s, e, hs⟩ =>
        match Nat.eq_zero_or_pos s with
        | Or.inl hs0 =>
          absurd ⟨q, e.trans (congrArg (a * q + ·) hs0)⟩ (prime_no_mid_divisor hp ha1 hap)
        | Or.inr hspos =>
          have h₁ : Divides p (a * q * b) :=
            Eq.subst (motive := fun t => Divides p t) (mul_right_comm' a b q)
              (divides_mul_right q hdiv)
          have h₂ : Divides p (a * q * b + s * b) :=
            Eq.subst (motive := fun t => Divides p t)
              ((congrArg (· * b) e).trans (add_mul' (a * q) s b)) ⟨b, rfl⟩
          euclid_aux hp k s (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hs hk)) hspos
            (Nat.lt_trans hs hap) (divides_of_add_left h₁ h₂)

/-- Euclid's lemma: a prime dividing a product divides one of the factors. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : Divides p (a * b)) :
    Divides p a ∨ Divides p b :=
  match decDivides p a with
  | isTrue ha => Or.inl ha
  | isFalse ha =>
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    match div_mod_exists a hp0 with
    | ⟨q, r, e, hr⟩ =>
      match Nat.eq_zero_or_pos r with
      | Or.inl hr0 => absurd ⟨q, e.trans (congrArg (p * q + ·) hr0)⟩ ha
      | Or.inr hrpos =>
        have h₁ : Divides p (p * q * b) := ⟨q * b, mul_assoc' p q b⟩
        have h₂ : Divides p (p * q * b + r * b) :=
          Eq.subst (motive := fun t => Divides p t)
            ((congrArg (· * b) e).trans (add_mul' (p * q) r b)) h
        Or.inr (euclid_aux hp r r (Nat.le_refl r) hrpos hr (divides_of_add_left h₁ h₂))

/-- Cover form: an indecomposable cover dividing the size of a reading divides a factor. -/
theorem indecomposable_dvd_reading {p a b n : Nat} (hp : IndecomposableCover p)
    (hn : Nonempty (Iso (Seg n) (Seg a × Seg b))) (h : Divides p n) :
    Divides p a ∨ Divides p b :=
  prime_dvd_mul ((indecomposable_iff_prime p).1 hp)
    (Eq.subst (motive := fun t => Divides p t) ((iso_seg_prod_iff n a b).1 hn) h)


/-! ## Uniqueness of factorization -/

/-- A prime dividing a prime equals it. -/
theorem prime_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : Divides p q) : p = q :=
  let ⟨c, hc⟩ := h
  (hq.2 p c hc.symm).elim (fun h1 => absurd h1 (Nat.ne_of_gt hp.1))
    (fun h1 => (hc.trans ((congrArg (p * ·) h1).trans (Nat.mul_one p))).symm)

/-- A prime does not divide `1`. -/
theorem not_prime_dvd_one {p : Nat} (hp : IsPrime p) : ¬ Divides p 1 :=
  fun ⟨_, hc⟩ =>
    have hpos := pos_of_mul_eq Nat.zero_lt_one hc.symm
    Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp.1 (le_of_mul_eq_left hpos.2 hc.symm))

/-- Membership in a list. -/
def MemL (p : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => p = x ∨ MemL p xs

/-- Remove the first occurrence of `p`. -/
def eraseL (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = p then xs else x :: eraseL p xs

/-- `1` if `p = q`, else `0`. -/
def indicator (p q : Nat) : Nat := if p = q then 1 else 0

/-- How often `q` occurs in a list. -/
def countL (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => indicator x q + countL q xs

/-- A prime dividing a product of primes is one of them. -/
theorem prime_dvd_prodL {p : Nat} (hp : IsPrime p) :
    ∀ l, AllPrime l → Divides p (prodL l) → MemL p l
  | [], _, h => absurd h (not_prime_dvd_one hp)
  | _ :: xs, ⟨hx, hxs⟩, h =>
    (prime_dvd_mul hp h).elim (fun hpx => Or.inl (prime_dvd_prime hp hx hpx))
      (fun h' => Or.inr (prime_dvd_prodL hp xs hxs h'))

/-- Erasing an occurrence of `p` divides the product by `p`. -/
theorem prodL_erase {p : Nat} : ∀ l, MemL p l → prodL l = p * prodL (eraseL p l)
  | [], h => h.elim
  | x :: xs, h => by
    show x * prodL xs = p * prodL (if x = p then xs else x :: eraseL p xs)
    cases Nat.decEq x p with
    | isTrue e => rw [ite_eq_left e, e]
    | isFalse e =>
      rw [ite_eq_right e]
      have hm : MemL p xs := h.elim (fun e' => absurd e'.symm e) id
      show x * prodL xs = p * (x * prodL (eraseL p xs))
      rw [prodL_erase xs hm, mul_left_comm']

/-- Erasing keeps a list of primes a list of primes. -/
theorem allPrime_erase {p : Nat} : ∀ l, AllPrime l → AllPrime (eraseL p l)
  | [], h => h
  | x :: xs, ⟨hx, hxs⟩ => by
    show AllPrime (if x = p then xs else x :: eraseL p xs)
    cases Nat.decEq x p with
    | isTrue e => rw [ite_eq_left e]; exact hxs
    | isFalse e => rw [ite_eq_right e]; exact ⟨hx, allPrime_erase xs hxs⟩

/-- Erasing an occurrence of `p` lowers the count of `p` by one and keeps the others. -/
theorem count_erase {p : Nat} : ∀ l, MemL p l → ∀ q, countL q l = indicator p q + countL q (eraseL p l)
  | [], h, _ => h.elim
  | x :: xs, h, q => by
    show indicator x q + countL q xs =
      indicator p q + countL q (if x = p then xs else x :: eraseL p xs)
    cases Nat.decEq x p with
    | isTrue e => rw [ite_eq_left e, e]
    | isFalse e =>
      rw [ite_eq_right e]
      have hm : MemL p xs := h.elim (fun e' => absurd e'.symm e) id
      show indicator x q + countL q xs = indicator p q + (indicator x q + countL q (eraseL p xs))
      rw [count_erase xs hm q, Nat.add_left_comm]

/-- Uniqueness of factorization: two lists of primes with the same product contain every number
equally often. -/
theorem factorization_unique : ∀ (l₁ l₂ : List Nat), AllPrime l₁ → AllPrime l₂ →
    prodL l₁ = prodL l₂ → ∀ q, countL q l₁ = countL q l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: xs, _, ⟨hx, _⟩, h, _ => absurd ⟨prodL xs, h⟩ (not_prime_dvd_one hx)
  | p :: xs, l₂, ⟨hp, hxs⟩, h₂, h, q =>
    have hmem : MemL p l₂ := prime_dvd_prodL hp l₂ h₂ ⟨prodL xs, h.symm⟩
    have hcancel : prodL xs = prodL (eraseL p l₂) :=
      Nat.eq_of_mul_eq_mul_left (Nat.lt_trans Nat.zero_lt_one hp.1)
        (h.trans (prodL_erase l₂ hmem))
    (congrArg (indicator p q + ·)
      (factorization_unique xs (eraseL p l₂) hxs (allPrime_erase l₂ h₂) hcancel q)).trans
      (count_erase l₂ hmem q).symm

/-- The fundamental theorem of arithmetic: every positive natural is a product of primes, and
any two such factorizations contain every number equally often. -/
theorem fundamental_theorem (n : Nat) (hn : 0 < n) :
    (∃ l, AllPrime l ∧ prodL l = n) ∧
      ∀ l₁ l₂, AllPrime l₁ → AllPrime l₂ → prodL l₁ = n → prodL l₂ = n →
        ∀ q, countL q l₁ = countL q l₂ :=
  ⟨exists_prime_factorization n hn,
   fun l₁ l₂ h₁ h₂ e₁ e₂ => factorization_unique l₁ l₂ h₁ h₂ (e₁.trans e₂.symm)⟩

/-- Cover form: two readings of a cover by indecomposable covers use the same covers with the
same multiplicities. -/
theorem reading_unique {n : Nat} {l₁ l₂ : List Nat} (h₁ : AllPrime l₁) (h₂ : AllPrime l₂)
    (i₁ : Nonempty (Iso (Seg n) (segProd l₁))) (i₂ : Nonempty (Iso (Seg n) (segProd l₂))) :
    ∀ q, countL q l₁ = countL q l₂ :=
  factorization_unique l₁ l₂ h₁ h₂ (i₁.elim fun a => i₂.elim fun b =>
    (nonempty_iso_seg_iff _ _).1 ⟨(segProdIso l₁).trans (a.symm.trans (b.trans (segProdIso l₂).symm))⟩)

/-! ## Infinitely many primes -/

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

theorem divides_fact : ∀ n p, 0 < p → p ≤ n → Divides p (fact n)
  | 0, _, hp, hn => absurd (Nat.lt_of_lt_of_le hp hn) (Nat.lt_irrefl 0)
  | n + 1, p, hp, hn =>
    (Nat.lt_or_eq_of_le hn).elim
      (fun h => let ⟨c, hc⟩ := divides_fact n p hp (Nat.le_of_lt_succ h)
        ⟨(n + 1) * c, (congrArg ((n + 1) * ·) hc).trans (mul_left_comm' _ _ _)⟩)
      (fun e => ⟨fact n, by rw [e]; rfl⟩)

/-- A prime cannot divide two consecutive naturals. -/
theorem not_prime_dvd_succ {p a : Nat} (hp : IsPrime p) (h₁ : Divides p a)
    (h₂ : Divides p (a + 1)) : False := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hcd : c < d := (Nat.lt_or_ge c d).elim id fun hge =>
    absurd (Nat.le_trans (Nat.le_of_eq (hd.symm.trans (congrArg (· + 1) hc)).symm)
      (Nat.mul_le_mul_left p hge)) (Nat.not_succ_le_self _)
  obtain ⟨e, he⟩ := Nat.le.dest (Nat.succ_le_of_lt hcd)
  have key : p * c + 1 = p * c + (p * 1 + p * e) :=
    calc p * c + 1 = a + 1 := by rw [hc]
      _ = p * d := hd
      _ = p * (c + 1 + e) := by rw [← he]
      _ = p * (c + 1) + p * e := Nat.mul_add _ _ _
      _ = p * c + p * 1 + p * e := by rw [Nat.mul_add]
      _ = p * c + (p * 1 + p * e) := Nat.add_assoc _ _ _
  have h1 : 1 = p * (1 + e) := (add_left_cancel' _ _ _ key).trans (Nat.mul_add p 1 e).symm
  have hle : p ≤ 1 := Nat.le_trans (Nat.le_of_eq (Nat.mul_one p).symm)
    (Nat.le_trans (Nat.mul_le_mul_left p (Nat.le_add_right 1 e)) (Nat.le_of_eq h1.symm))
  exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp.1 hle)

/-- There are infinitely many primes: a prime divisor of `n! + 1` exceeds `n`. -/
theorem exists_prime_gt (n : Nat) : ∃ p, IsPrime p ∧ Divides p (fact n + 1) ∧ n < p :=
  let ⟨p, hp, hdiv⟩ := exists_prime_dvd (fact n + 1)
    (Nat.succ_lt_succ (fact_pos n))
  ⟨p, hp, hdiv, (Nat.lt_or_ge n p).elim id fun hle =>
    (not_prime_dvd_succ hp
      (divides_fact n p (Nat.lt_trans Nat.zero_lt_one hp.1) hle) hdiv).elim⟩

end NumberTheory
