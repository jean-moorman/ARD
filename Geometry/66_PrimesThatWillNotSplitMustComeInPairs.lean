import Geometry.«65_DivisionNeedsTheHalfwayPoints»

/-!
# 66 — Primes that will not split must come in pairs

(Title approved by the author 2026-12-23. The full characterization of sums of two squares, the
author's scope of 2026-12-22.) No axioms.

* **A product of sums of two squares is one** (`TwoSq.rep2_mul`): the Gaussian norm is multiplicative
  (module 63).
* **A prime `q = 4k + 3` dividing `a² + b²` divides `a` and `b`** (`TwoSq.dvd_both`): otherwise, dividing
  by the one it does not divide (inverses modulo `q`, module 62), `q` divides some `x² + 1`; then `q` is a
  sum of two squares (module 63, `Gauss.two_squares_of_dvd`), which no `4k + 3` is (module 61). No
  Fermat's little theorem is used.
* **The exact power of `q` in `n`** (`TwoSq.ExactPow q m n`: `n = qᵐ c` with `q ∤ c`) exists for `n > 0`
  (`TwoSq.exactPow_exists`), is unique (`TwoSq.exactPow_unique`), and is the number of times `q` occurs in
  any factorization of `n` into primes (`TwoSq.exactPow_count`).
* **The characterization** (`TwoSq.two_squares_iff`): `n > 0` is a sum of two squares iff every prime
  `4k + 3` has an even exact power in `n`; in terms of a factorization into primes,
  `TwoSq.two_squares_iff_count`. (`0 = 0² + 0²`, where no exact power exists, `TwoSq.no_exactPow_zero`.)
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Squares

namespace TwoSq

/-! ## Sums of two squares -/

/-- `n` is a sum of two squares. -/
def Rep2 (n : Nat) : Prop := ∃ a b : Nat, a * a + b * b = n

theorem rep2_def (n : Nat) : Rep2 n = ∃ a b : Nat, a * a + b * b = n := rfl

theorem rep2_zero : Rep2 0 := ⟨0, 0, rfl⟩
theorem rep2_one : Rep2 1 := ⟨1, 0, rfl⟩
theorem rep2_two : Rep2 2 := ⟨1, 1, rfl⟩

/-- The sums of two squares are the norms of Gaussian integers. -/
theorem rep2_iff_nrm (n : Nat) : Rep2 n ↔ ∃ z : Gauss.G, Gauss.nrm z = n :=
  ⟨fun ⟨a, b, h⟩ => ⟨(zofNat a, zofNat b), (zofNat_iso_iff _ _).1 (isometric_trans
      (isometric_symm (Gauss.nrmZ_eqv (zofNat a, zofNat b)))
      (isometric_trans (zadd_congr (zofNat_mul a a) (zofNat_mul b b))
        (isometric_trans (zofNat_add _ _) (isometric_of_eq (congrArg (fun k => zofNat k false) h)
          (congrArg (fun k => zofNat k true) h)))))⟩,
   fun ⟨z, h⟩ => ⟨Gauss.mag z.1, Gauss.mag z.2, h⟩⟩

/-- **A product of sums of two squares is a sum of two squares.** -/
theorem rep2_mul {m n : Nat} (hm : Rep2 m) (hn : Rep2 n) : Rep2 (m * n) :=
  let ⟨z, hz⟩ := (rep2_iff_nrm m).1 hm
  let ⟨w, hw⟩ := (rep2_iff_nrm n).1 hn
  (rep2_iff_nrm (m * n)).2 ⟨Gauss.mul z w, by rw [Gauss.nrm_mul, hz, hw]⟩

/-! ## A prime `4k + 3` dividing a sum of two squares divides both -/

theorem dvd_scale {q a b : Nat} (i : Nat) (h : Divides q (a * a + b * b)) :
    Divides q (b * i * (b * i) + a * i * (a * i)) :=
  have e : (a * a + b * b) * (i * i) = b * i * (b * i) + a * i * (a * i) :=
    nat_eq_of_check (nenv [a, b, i]) ((Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2))
      (Ring.v 1 * Ring.v 2 * (Ring.v 1 * Ring.v 2) + Ring.v 0 * Ring.v 2 * (Ring.v 0 * Ring.v 2)) rfl rfl rfl
  e ▸ divides_mul_right (i * i) h

theorem dvd_left {q k a b : Nat} (hq : IsPrime q) (hk : q = 4 * k + 3) (h : Divides q (a * a + b * b)) :
    Divides q a := by
  cases decDivides q a with
  | isTrue hd => exact hd
  | isFalse hn =>
    have hq0 := prime_pos hq
    have hr := cong_res hq0 a
    have h1 : 1 ≤ res hq0 a := by
      cases h0 : res hq0 a with
      | zero => rw [h0] at hr; exact absurd (dvd_of_cong_zero hq0 hr) hn
      | succ r => exact Nat.le_add_left 1 r
    have hi := (invm_spec hq h1 (res_lt hq0 a)).2
    have hai : Cong q (a * invm hq (res hq0 a)) 1 := cong_trans (cong_mul hr (cong_refl q _)) hi
    have hx : Cong q (b * invm hq (res hq0 a) * (b * invm hq (res hq0 a)) + 1) 0 :=
      cong_trans (cong_add (cong_refl q _) (cong_symm (cong_mul hai hai)))
        (cong_zero_of_dvd (dvd_scale (invm hq (res hq0 a)) h))
    have ⟨c, d, hcd⟩ := Gauss.two_squares_of_dvd hq (dvd_of_cong_zero hq0 hx)
    exact absurd (hcd.trans hk) (not_sum_two_sq c d k)

/-- **A prime `4k + 3` dividing `a² + b²` divides `a` and `b`.** -/
theorem dvd_both {q k a b : Nat} (hq : IsPrime q) (hk : q = 4 * k + 3) (h : Divides q (a * a + b * b)) :
    Divides q a ∧ Divides q b :=
  ⟨dvd_left hq hk h, dvd_left hq hk (Nat.add_comm (a * a) (b * b) ▸ h)⟩

/-! ## The exact power of a prime -/

/-- `qᵐ` is the exact power of `q` in `n`: `n = qᵐ c` with `q ∤ c`. -/
def ExactPow (q m n : Nat) : Prop := ∃ c, n = q ^ m * c ∧ ¬ Divides q c

theorem exactPow_def (q m n : Nat) : ExactPow q m n = ∃ c, n = q ^ m * c ∧ ¬ Divides q c := rfl

theorem exactPow_zero {q n : Nat} (h : ¬ Divides q n) : ExactPow q 0 n := ⟨n, (Nat.one_mul n).symm, h⟩

theorem exactPow_succ {q m n : Nat} (h : ExactPow q m n) : ExactPow q (m + 1) (q * n) :=
  let ⟨c, e, hc⟩ := h
  ⟨c, by
    show q * n = q ^ m * q * c
    rw [e]
    exact nat_eq_of_check (nenv [q, q ^ m, c]) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * Ring.v 0 * Ring.v 2) rfl rfl rfl, hc⟩

/-- A positive multiple of a prime exceeds its cofactor. -/
theorem lt_mul_prime {q m : Nat} (hq : IsPrime q) (hm : 0 < q * m) : 0 < m ∧ m < q * m :=
  have hm0 : 0 < m := Distinction.pos_of_pos_mul hm
  ⟨hm0, Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.mul_lt_mul_of_lt_of_le hq.1 (Nat.le_refl m) hm0)⟩

theorem exactPow_exists_aux {q : Nat} (hq : IsPrime q) : ∀ N n, n ≤ N → 0 < n → ∃ m, ExactPow q m n
  | 0, _, hN, hn => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn =>
    match decDivides q n with
    | isFalse hd => ⟨0, exactPow_zero hd⟩
    | isTrue ⟨n', e⟩ => by
      subst e
      have ⟨h0, hlt⟩ := lt_mul_prime hq hn
      have ⟨m, hm⟩ := exactPow_exists_aux hq N n' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) h0
      exact ⟨m + 1, exactPow_succ hm⟩

/-- Every positive number has an exact power of each prime. -/
theorem exactPow_exists {q n : Nat} (hq : IsPrime q) (hn : 0 < n) : ∃ m, ExactPow q m n :=
  exactPow_exists_aux hq n n (Nat.le_refl n) hn

theorem dvd_pow_succ (q m c : Nat) : Divides q (q ^ (m + 1) * c) :=
  ⟨q ^ m * c, nat_eq_of_check (nenv [q, q ^ m, c]) (Ring.v 1 * Ring.v 0 * Ring.v 2) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) rfl rfl rfl⟩

/-- Dividing by `q` lowers the exact power by one. -/
theorem exactPow_pred {q m n : Nat} (hq : IsPrime q) (h : ExactPow q (m + 1) (q * n)) : ExactPow q m n :=
  let ⟨c, e, hc⟩ := h
  ⟨c, Nat.eq_of_mul_eq_mul_left (prime_pos hq) (e.trans
    (nat_eq_of_check (nenv [q, q ^ m, c]) (Ring.v 1 * Ring.v 0 * Ring.v 2) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) rfl rfl rfl)), hc⟩

/-- **The exact power is unique.** -/
theorem exactPow_unique {q : Nat} (hq : IsPrime q) : ∀ {m m' n : Nat}, ExactPow q m n → ExactPow q m' n → m = m'
  | 0, 0, _, _, _ => rfl
  | 0, m' + 1, _, ⟨c, e, hc⟩, ⟨c', e', _⟩ =>
    absurd (((Nat.one_mul c).symm.trans (e.symm.trans e')) ▸ dvd_pow_succ q m' c') hc
  | m + 1, 0, _, ⟨c, e, _⟩, ⟨c', e', hc'⟩ =>
    absurd (((Nat.one_mul c').symm.trans (e'.symm.trans e)) ▸ dvd_pow_succ q m c) hc'
  | m + 1, m' + 1, n, h, h' => by
    have ⟨c, e, _⟩ := h
    have ⟨n', hn'⟩ : Divides q n := e ▸ dvd_pow_succ q m c
    subst hn'
    exact congrArg (· + 1) (exactPow_unique hq (exactPow_pred hq h) (exactPow_pred hq h'))

/-- `0` has no exact power of a prime. -/
theorem no_exactPow_zero {q m : Nat} (hq : IsPrime q) : ¬ ExactPow q m 0 := fun ⟨_, e, hc⟩ =>
  (Nat.mul_eq_zero.1 e.symm).elim
    (fun h => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_eq (Nat.pow_pos (prime_pos hq)) h)) (fun h => hc (h ▸ ⟨0, rfl⟩))

/-- Multiplying by another prime keeps the exact power. -/
theorem exactPow_mul {p q m n : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) (h : ExactPow q m n) :
    ExactPow q m (p * n) :=
  let ⟨c, e, hc⟩ := h
  ⟨p * c, by rw [e]; exact Distinction.mul_left_comm' p (q ^ m) c, fun hd =>
    (prime_dvd_mul hq hd).elim (fun h => hne (prime_dvd_prime hq hp h).symm) hc⟩

/-- Cancelling another prime keeps the exact power. -/
theorem exactPow_cancel {p q m n : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) (hn : 0 < n)
    (h : ExactPow q m (p * n)) : ExactPow q m n :=
  have ⟨_, hm'⟩ := exactPow_exists hq hn
  exactPow_unique hq h (exactPow_mul hp hq hne hm') ▸ hm'

/-- **The exact power of `q` is the number of times `q` occurs in a factorization into primes.** -/
theorem exactPow_count {q : Nat} (hq : IsPrime q) : ∀ l : List Nat, AllPrime l → ExactPow q (countL q l) (prodL l)
  | [], _ => exactPow_zero (not_prime_dvd_one hq)
  | x :: xs, ⟨hx, hxs⟩ => by
    have ih := exactPow_count hq xs hxs
    show ExactPow q ((if x = q then 1 else 0) + countL q xs) (x * prodL xs)
    cases Nat.decEq x q with
    | isTrue e => rw [ite_eq_left e, Nat.add_comm, e]; exact exactPow_succ ih
    | isFalse e => rw [ite_eq_right e, Nat.zero_add]; exact exactPow_mul hx hq e ih

/-! ## The characterization -/

/-- Every prime `4k + 3` has an even exact power in a positive sum of two squares. -/
theorem even_of_rep2_aux {q k : Nat} (hq : IsPrime q) (hk : q = 4 * k + 3) :
    ∀ N n, n ≤ N → 0 < n → Rep2 n → ∃ e, ExactPow q (2 * e) n
  | 0, _, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, ⟨a, b, hab⟩ =>
    match decDivides q n with
    | isFalse hd => ⟨0, exactPow_zero hd⟩
    | isTrue hd => by
      obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := dvd_both hq hk (hab.symm ▸ hd)
      subst ha; subst hb
      have e : n = q * (q * (a' * a' + b' * b')) := hab.symm.trans
        (nat_eq_of_check (nenv [q, a', b']) (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 1) + Ring.v 0 * Ring.v 2 * (Ring.v 0 * Ring.v 2))
          (Ring.v 0 * (Ring.v 0 * (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2))) rfl rfl rfl)
      rw [e] at hn hN ⊢
      have ⟨h1, l1⟩ := lt_mul_prime hq hn
      have ⟨h2, l2⟩ := lt_mul_prime hq h1
      have ⟨i, hi⟩ := even_of_rep2_aux hq hk N (a' * a' + b' * b')
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_trans l2 l1) hN)) h2 ⟨a', b', rfl⟩
      exact ⟨i + 1, exactPow_succ (exactPow_succ hi)⟩

/-- A prime is `2`, a `4k + 1` or a `4k + 3`. -/
theorem prime_cases {p : Nat} (hp : IsPrime p) : p = 2 ∨ (∃ k, p = 4 * k + 1) ∨ ∃ k, p = 4 * k + 3 := by
  obtain ⟨h, hh⟩ := even_or_odd p
  cases hh with
  | inl he =>
    exact Or.inl (prime_dvd_prime prime_two hp ⟨h, he⟩).symm
  | inr ho =>
    obtain ⟨k, hk⟩ := even_or_odd h
    cases hk with
    | inl e => exact Or.inr (Or.inl ⟨k, by rw [ho, e]; exact nat_eq_of_check (nenv [k]) (2 * (2 * Ring.v 0) + 1) (4 * Ring.v 0 + 1) rfl rfl rfl⟩)
    | inr e => exact Or.inr (Or.inr ⟨k, by rw [ho, e]; exact nat_eq_of_check (nenv [k]) (2 * (2 * Ring.v 0 + 1) + 1) (4 * Ring.v 0 + 3) rfl rfl rfl⟩)

/-- `2` and the primes `4k + 1` are sums of two squares. -/
theorem rep2_prime {p : Nat} (hp : IsPrime p) : Rep2 p ∨ ∃ k, p = 4 * k + 3 :=
  (prime_cases hp).elim (fun e => Or.inl (e ▸ rep2_two))
    (fun h => h.elim (fun ⟨_, hk⟩ => Or.inl (Gauss.two_squares_gauss hp hk)) Or.inr)

theorem rep2_of_even_aux : ∀ N n, n ≤ N → 0 < n →
    (∀ q, IsPrime q → (∃ k, q = 4 * k + 3) → ∃ e, ExactPow q (2 * e) n) → Rep2 n
  | 0, _, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, h =>
    match Nat.decEq n 1 with
    | isTrue e => e ▸ rep2_one
    | isFalse hne => by
      obtain ⟨p, hp, n', hn'⟩ := exists_prime_dvd n (one_lt_of_pos_ne_one hn hne)
      subst hn'
      have ⟨h1, l1⟩ := lt_mul_prime hp hn
      cases rep2_prime hp with
      | inl hr =>
        refine rep2_mul hr (rep2_of_even_aux N n' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le l1 hN)) h1 ?_)
        intro q hq hk
        have ⟨e, he⟩ := h q hq hk
        cases Nat.decEq p q with
        | isFalse hpq => exact ⟨e, exactPow_cancel hp hq hpq h1 he⟩
        | isTrue hpq =>
          subst hpq
          have ⟨a, b, hab⟩ := hr
          have ⟨k, hk⟩ := hk
          exact absurd (hab.trans hk) (not_sum_two_sq a b k)
      | inr h3 =>
        have ⟨e, he⟩ := h p hp h3
        cases e with
        | zero =>
          have ⟨c, ec, hc⟩ := he
          exact absurd ⟨n', ((Nat.one_mul c).symm.trans ec.symm)⟩ hc
        | succ i =>
          have hi : ExactPow p (2 * i + 1) n' := exactPow_pred hp he
          have ⟨c, ec, _⟩ := hi
          have ⟨n'', hn''⟩ : Divides p n' := ec ▸ dvd_pow_succ p (2 * i) c
          subst hn''
          have ⟨h2, l2⟩ := lt_mul_prime hp h1
          have ⟨a, b, hab⟩ := rep2_of_even_aux N n'' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_trans l2 l1) hN)) h2 (by
            intro q hq hk
            cases Nat.decEq p q with
            | isTrue hpq => subst hpq; exact ⟨i, exactPow_pred hp hi⟩
            | isFalse hpq =>
              have ⟨e', he'⟩ := h q hq hk
              exact ⟨e', exactPow_cancel hp hq hpq h2 (exactPow_cancel hp hq hpq h1 he')⟩)
          exact ⟨p * a, p * b, by
            rw [← hab]
            exact nat_eq_of_check (nenv [p, a, b]) (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 1) + Ring.v 0 * Ring.v 2 * (Ring.v 0 * Ring.v 2))
              (Ring.v 0 * (Ring.v 0 * (Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2))) rfl rfl rfl⟩

/-- **The characterization of sums of two squares**: a positive `n` is a sum of two squares iff every
prime `4k + 3` divides it to an even power. -/
theorem two_squares_iff {n : Nat} (hn : 0 < n) :
    (∃ a b : Nat, a * a + b * b = n) ↔
      ∀ q, IsPrime q → (∃ k, q = 4 * k + 3) → ∃ e, ExactPow q (2 * e) n :=
  ⟨fun h _ hq ⟨_, hk⟩ => even_of_rep2_aux hq hk n n (Nat.le_refl n) hn h,
   rep2_of_even_aux n n (Nat.le_refl n) hn⟩

theorem prodL_pos : ∀ l, AllPrime l → 0 < prodL l
  | [], _ => Nat.zero_lt_one
  | _ :: xs, ⟨hx, hxs⟩ => Nat.mul_pos (prime_pos hx) (prodL_pos xs hxs)

/-- The same, read off a factorization into primes: every prime `4k + 3` occurs an even number of
times. -/
theorem two_squares_iff_count {l : List Nat} (hl : AllPrime l) :
    (∃ a b : Nat, a * a + b * b = prodL l) ↔
      ∀ q, IsPrime q → (∃ k, q = 4 * k + 3) → ∃ e, countL q l = 2 * e :=
  (two_squares_iff (prodL_pos l hl)).trans
    ⟨fun h q hq hk => let ⟨e, he⟩ := h q hq hk; ⟨e, exactPow_unique hq (exactPow_count hq l hl) he⟩,
     fun h q hq hk => let ⟨e, he⟩ := h q hq hk; ⟨e, he ▸ exactPow_count hq l hl⟩⟩

end TwoSq

end Geometry
