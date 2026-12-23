import Geometry.«63_TheDoubledRegistersIntegersSplitAPrimeIntoTwoSquares»

/-!
# 64 — Four squares reach every number

(Title approved by the author 2026-12-23. Lagrange's four-square theorem by the four-square
identity and descent, the first of the two routes chosen by the author 2026-12-22.) No axioms.

* **Euler's four-square identity** (`Four.euler_identity`, the multiplicativity of the quaternion norm written out,
  over module 20's integers): products of sums of four squares are sums of four squares; so, by
  the factorization into primes of module 23, it suffices to treat the primes (`Four.rep4_of_primes`).
* **`x² + y² + 1` is a multiple `m p` with `1 ≤ m < p`** for an odd prime `p = 2h + 1`
  (`Four.sum_sq_add_one`): the `h + 1` values `x² mod p` are distinct, and so are the `h + 1` values
  `−1 − y² mod p`; `p + 1` values below `p` without duplicates in each list must meet
  (`Four.length_le_of_sub`, a pigeonhole on lists).
* **The descent** (`Four.descent`): an even multiple halves (`Four.halve`, pairing entries of equal
  parity, `Four.pair_half`); an odd multiple `m` reduces each entry modulo `m` to at most
  `(m − 1)/2` (module 63's rounding), and the four-square identity divides by `m²`, leaving a multiple
  `r p` with `1 ≤ r < m` (`Four.odd_step`).
* **Every prime is a sum of four squares** (`Four.rep4_prime`), and so is **every natural**
  (`Four.four_squares`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Squares

namespace Four

/-! ## Sums of four squares -/

/-- `a² + b² + c² + d²`. -/
def sq4 (a b c d : Weight) : Weight := zadd (zadd (zadd (zmul a a) (zmul b b)) (zmul c c)) (zmul d d)

/-- `n` is a sum of four squares of integers. -/
def Rep4 (n : Nat) : Prop := ∃ a b c d : Weight, Isometric (sq4 a b c d) (zofNat n)

theorem rep4_def (n : Nat) : Rep4 n = ∃ a b c d : Weight, Isometric (sq4 a b c d) (zofNat n) := rfl

theorem rep4_zero : Rep4 0 := ⟨zofNat 0, zofNat 0, zofNat 0, zofNat 0, Ring.eqv_of_check zcring (Ring.env zcring []) (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) (0) rfl⟩

theorem rep4_one : Rep4 1 := ⟨zofNat 1, zofNat 0, zofNat 0, zofNat 0, Ring.eqv_of_check zcring (Ring.env zcring []) (1 * 1 + 0 * 0 + 0 * 0 + 0 * 0) (1) rfl⟩

theorem rep4_two : Rep4 2 := ⟨zofNat 1, zofNat 1, zofNat 0, zofNat 0,
  isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring []) (1 * 1 + 1 * 1 + 0 * 0 + 0 * 0) (1 + 1) rfl) (zofNat_add 1 1)⟩

/-- **Euler's four-square identity**, over the integers:
`(ae + bf + cg + dh)² + (af − be + ch − dg)² + (ag − bh − ce + df)² + (ah + bg − cf − de)²` is the product of
the two sums of squares (the norms of two quaternions, `x̄ y` having the four components). -/
theorem euler_identity (a b c d e f g h : Weight) :
    Isometric (sq4 (Ring.eval zcring (Ring.env zcring [a, b, c, d, e, f, g, h]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7))
      (Ring.eval zcring (Ring.env zcring [a, b, c, d, e, f, g, h]) (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6)))
      (Ring.eval zcring (Ring.env zcring [a, b, c, d, e, f, g, h]) (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5))
      (Ring.eval zcring (Ring.env zcring [a, b, c, d, e, f, g, h]) (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))))
      (zmul (sq4 a b c d) (sq4 e f g h)) :=
  Ring.eqv_of_check zcring (Ring.env zcring [a, b, c, d, e, f, g, h]) (((Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7) * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7) + (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6)) * (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6)) + (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5) * (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5) + (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4)) * (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4)))) (((Ring.v 0) * (Ring.v 0) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3)) * ((Ring.v 4) * (Ring.v 4) + (Ring.v 5) * (Ring.v 5) + (Ring.v 6) * (Ring.v 6) + (Ring.v 7) * (Ring.v 7))) rfl

/-- Hence a product of sums of four squares is a sum of four squares. -/
theorem rep4_mul {m n : Nat} (hm : Rep4 m) (hn : Rep4 n) : Rep4 (m * n) :=
  let ⟨a, b, c, d, h1⟩ := hm
  let ⟨e, f, g, h, h2⟩ := hn
  ⟨_, _, _, _, isometric_trans (euler_identity a b c d e f g h) (isometric_trans (zmul_congr h1 h2) (zofNat_mul m n))⟩

theorem rep4_prodL (hpr : ∀ p, IsPrime p → Rep4 p) : ∀ l : List Nat, AllPrime l → Rep4 (prodL l)
  | [], _ => rep4_one
  | x :: xs, ⟨hx, hxs⟩ => rep4_mul (hpr x hx) (rep4_prodL hpr xs hxs)

/-- From the primes to every natural. -/
theorem rep4_of_primes (hpr : ∀ p, IsPrime p → Rep4 p) (n : Nat) : Rep4 n :=
  match n with
  | 0 => rep4_zero
  | n + 1 =>
    let ⟨l, hl, e⟩ := exists_prime_factorization (n + 1) (Nat.zero_lt_succ n)
    e ▸ rep4_prodL hpr l hl

/-- In the naturals. -/
theorem nat_of_rep4 {n : Nat} (h : Rep4 n) : ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n :=
  let ⟨a, b, c, d, hs⟩ := h
  ⟨Gauss.mag a, Gauss.mag b, Gauss.mag c, Gauss.mag d, (zofNat_iso_iff _ _).1 (isometric_trans
    (isometric_symm (isometric_trans (zadd_congr (zadd_congr (zadd_congr
      (zmul_self_of_isPM (Gauss.isPM_mag a)) (zmul_self_of_isPM (Gauss.isPM_mag b)))
      (zmul_self_of_isPM (Gauss.isPM_mag c))) (zmul_self_of_isPM (Gauss.isPM_mag d)))
      (isometric_trans (zadd_congr (zadd_congr (zofNat_add _ _) (isometric_refl _)) (isometric_refl _))
        (isometric_trans (zadd_congr (zofNat_add _ _) (isometric_refl _)) (zofNat_add _ _))))) hs)⟩

theorem rep4_of_nat {n a b c d : Nat} (h : a * a + b * b + c * c + d * d = n) : Rep4 n :=
  ⟨zofNat a, zofNat b, zofNat c, zofNat d, isometric_trans
    ((eval_zofNat (nenv [a, b, c, d]) (((Ring.v 0) * (Ring.v 0) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3))) rfl)) (isometric_of_eq
      (congrArg (fun k => zofNat k false) h) (congrArg (fun k => zofNat k true) h))⟩

/-! ## `x² + y² + 1 ≡ 0` modulo an odd prime, by pigeonhole -/

/-- `[0, 1, …, n]`, from the top. -/
def r0 : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 1) :: r0 n

theorem mem_r0 : ∀ {n m : Nat}, m ∈ r0 n ↔ m ≤ n
  | 0, m => ⟨fun h => Nat.le_of_eq ((mem_cons_iff.1 h).elim id (fun h => absurd h not_mem_nil)),
      fun h => by rw [Nat.eq_zero_of_le_zero h]; exact List.Mem.head _⟩
  | n + 1, m => ⟨fun h => (mem_cons_iff.1 h).elim (fun e => Nat.le_of_eq e) (fun h' => Nat.le_succ_of_le (mem_r0.1 h')),
      fun h => match Nat.lt_or_ge m (n + 1) with
        | Or.inl hlt => List.Mem.tail _ (mem_r0.2 (Nat.le_of_lt_succ hlt))
        | Or.inr hge => by rw [Nat.le_antisymm h hge]; exact List.Mem.head _⟩

theorem nodup_r0 : ∀ n, Nodup (r0 n)
  | 0 => ⟨not_mem_nil, trivial⟩
  | n + 1 => ⟨fun h => Nat.not_succ_le_self n (mem_r0.1 h), nodup_r0 n⟩

theorem length_r0 : ∀ n, (r0 n).length = n + 1
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (length_r0 n)

/-- **A list without duplicates inside another is no longer.** -/
theorem length_le_of_sub : ∀ (M L : List Nat), Nodup M → (∀ m, m ∈ M → m ∈ L) → M.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | m :: M, L, hM, hsub => by
    have hmL := hsub m (List.Mem.head _)
    have ih := length_le_of_sub M (rem Nat.beq m L) hM.2
      (fun m' hm' => mem_rem_of Nat.beq natbeq_iff (hsub m' (List.Mem.tail _ hm')) (fun e => hM.1 (e ▸ hm')))
    rw [← length_rem Nat.beq natbeq_iff hmL]
    exact Nat.succ_le_succ ih

theorem any_true {α : Type} (q : α → Bool) : ∀ {l : List α}, l.any q = true → ∃ a, a ∈ l ∧ q a = true
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    cases ha : q a with
    | true => exact ⟨a, List.Mem.head _, ha⟩
    | false =>
      have h' : l.any q = true := by
        have : (q a || l.any q) = true := h
        rw [ha] at this; exact this
      have ⟨b, hb, hq⟩ := any_true q h'
      exact ⟨b, List.Mem.tail _ hb, hq⟩

theorem any_of_mem {α : Type} (q : α → Bool) {a : α} : ∀ {l : List α}, a ∈ l → q a = true → l.any q = true
  | [], h, _ => absurd h not_mem_nil
  | b :: l, h, hq => by
    show (q b || l.any q) = true
    cases (mem_cons_iff.1 h) with
    | inl e => rw [← e, hq]; rfl
    | inr h' => rw [any_of_mem q h' hq]; cases q b <;> rfl

theorem length_append' {α : Type} : ∀ (l₁ l₂ : List α), (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], l₂ => (Nat.zero_add _).symm
  | _ :: l₁, l₂ => (congrArg (· + 1) (length_append' l₁ l₂)).trans (Nat.add_right_comm _ _ _)

/-- Two squares at most `h` with equal residues are equal, for `p = 2h + 1` prime. -/
theorem sq_res_inj {p h : Nat} (hp : IsPrime p) (hph : p = 2 * h + 1) {x x' : Nat} (hx : x ≤ h) (hx' : x' ≤ h)
    (hc : Cong p (x * x) (x' * x')) : x = x' := by
  have key : ∀ {u w : Nat}, u ≤ w → w ≤ h → Cong p (u * u) (w * w) → u = w := by
    intro u w huw hw hcu
    obtain ⟨c, hcw⟩ := Nat.le.dest huw
    subst hcw
    have e : (u + c) * (u + c) = u * u + c * (2 * u + c) := nat_eq_of_check (nenv [u, c]) ((Ring.v 0 + Ring.v 1) * (Ring.v 0 + Ring.v 1)) (Ring.v 0 * Ring.v 0 + Ring.v 1 * (2 * Ring.v 0 + Ring.v 1)) rfl rfl rfl
    rw [e] at hcu
    have hd : Divides p (c * (2 * u + c)) :=
      dvd_of_cong_zero (prime_pos hp) (cong_add_left_cancel (cong_symm (cong_trans hcu (cong_of_eq (Nat.add_zero _).symm))))
    have hlt : 2 * u + c < p := by
      rw [hph]
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_eq (nat_eq_of_check (nenv [u, c]) (2 * Ring.v 0 + Ring.v 1) (Ring.v 0 + (Ring.v 0 + Ring.v 1)) rfl rfl rfl))
        (Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_right u c) hw) hw) (Nat.le_of_eq (Nat.two_mul h).symm)))
    cases prime_dvd_mul hp hd with
    | inl hpc =>
      cases c with
      | zero => exact (Nat.add_zero u).symm
      | succ c' => exact absurd hpc (not_dvd_of_pos_lt (Nat.le_add_left 1 c')
          (Nat.lt_of_le_of_lt (Nat.le_add_left (c' + 1) (2 * u)) hlt))
    | inr hp2 =>
      cases c with
      | zero => exact (Nat.add_zero u).symm
      | succ c' => exact absurd hp2 (not_dvd_of_pos_lt (Nat.le_add_left 1 _) hlt)
  cases Nat.le_total x x' with
  | inl hle => exact key hle hx' hc
  | inr hle => exact (key hle hx (cong_symm hc)).symm

theorem sub_inj {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) (h : n - a = n - b) : a = b := by
  obtain ⟨a', ha'⟩ := Nat.le.dest ha
  obtain ⟨b', hb'⟩ := Nat.le.dest hb
  have e1 : n - a = a' := by rw [← ha']; exact add_sub_left' a a'
  have e2 : n - b = b' := by rw [← hb']; exact add_sub_left' b b'
  rw [e1, e2] at h
  subst h
  exact add_right_cancel' (ha'.trans hb'.symm)

/-- **`x² + y² + 1` is a multiple `m p` with `1 ≤ m < p`**, for an odd prime `p`. -/
theorem sum_sq_add_one {p h : Nat} (hp : IsPrime p) (hph : p = 2 * h + 1) (h1 : 1 ≤ h) :
    ∃ m x y : Nat, 1 ≤ m ∧ m < p ∧ x * x + y * y + 1 = p * m := by
  have hp0 := prime_pos hp
  let A := mapL (fun x => res hp0 (x * x)) (r0 h)
  let B := mapL (fun y => (p - 1) - res hp0 (y * y)) (r0 h)
  have hlt_p : ∀ r, r < p → r ≤ p - 1 := fun r hr => by rw [hph] at hr ⊢; exact Nat.le_of_lt_succ hr
  have hA : Nodup A := nodup_mapL _ (nodup_r0 h) (fun x x' hx hx' e => sq_res_inj hp hph (mem_r0.1 hx) (mem_r0.1 hx')
    (cong_trans (cong_res hp0 _) (cong_trans (cong_of_eq e) (cong_symm (cong_res hp0 _)))))
  have hB : Nodup B := nodup_mapL _ (nodup_r0 h) (fun y y' hy hy' e => sq_res_inj hp hph (mem_r0.1 hy) (mem_r0.1 hy')
    (cong_trans (cong_res hp0 _) (cong_trans (cong_of_eq (sub_inj (hlt_p _ (res_lt hp0 _)) (hlt_p _ (res_lt hp0 _)) e))
      (cong_symm (cong_res hp0 _)))))
  cases hany : A.any (fun a => B.any (Nat.beq a)) with
  | true =>
    obtain ⟨a, ha, hab⟩ := any_true _ hany
    obtain ⟨b, hb, hba⟩ := any_true _ hab
    obtain ⟨x, hx, ex⟩ := mem_mapL _ ha
    obtain ⟨y, hy, ey⟩ := mem_mapL _ hb
    have eab : a = b := Nat.eq_of_beq_eq_true hba
    have hry := hlt_p _ (res_lt hp0 (y * y))
    have hsum : res hp0 (x * x) + res hp0 (y * y) + 1 = p := by
      rw [ex, eab, ← ey]
      obtain ⟨t, ht⟩ := Nat.le.dest hry
      rw [← ht, add_sub_left', Nat.add_comm t, ht, hph]
      rfl
    have hc : Cong p (x * x + y * y + 1) 0 :=
      cong_trans (cong_add (cong_add (cong_res hp0 _) (cong_res hp0 _)) (cong_refl p 1))
        (cong_trans (cong_of_eq hsum) ⟨0, 1, by rw [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]⟩)
    obtain ⟨m, hm⟩ := dvd_of_cong_zero hp0 hc
    have hxh := mem_r0.1 hx
    have hyh := mem_r0.1 hy
    have hbound : p * m < p * p := by
      rw [← hm]
      have hle : x * x + y * y + 1 ≤ h * h + h * h + 1 :=
        Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul hxh hxh) (Nat.mul_le_mul hyh hyh))
      refine Nat.lt_of_le_of_lt hle ?_
      rw [hph]
      have hpos : 0 < 2 * (h * h) + 4 * h :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl : 1 ≤ 4) h1))
          (Nat.le_add_left _ _)
      have e : (2 * h + 1) * (2 * h + 1) = h * h + h * h + 1 + (2 * (h * h) + 4 * h) := nat_eq_of_check (nenv [h]) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1)) (Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0 + 1 + (2 * (Ring.v 0 * Ring.v 0) + 4 * Ring.v 0)) rfl rfl rfl
      rw [e]
      exact Nat.lt_add_of_pos_right hpos
    refine ⟨m, x, y, ?_, ?_, hm⟩
    · cases m with
      | zero => exact absurd hm (fun h' => Nat.noConfusion h')
      | succ m' => exact Nat.le_add_left 1 m'
    · exact match Nat.lt_or_ge m p with
      | Or.inl hlt => hlt
      | Or.inr hge => absurd hbound (Nat.not_lt_of_le (Nat.mul_le_mul (Nat.le_refl p) hge))
  | false =>
    have hdisj : ∀ a, a ∈ A → a ∈ B → False := fun a ha hb => by
      have : A.any (fun a => B.any (Nat.beq a)) = true :=
        any_of_mem _ ha (any_of_mem _ hb (beq_self a))
      rw [hany] at this; exact Bool.noConfusion this
    have hsub : ∀ a, a ∈ A ++ B → a ∈ r0 (p - 1) := fun a hab => mem_r0.2 (by
      cases mem_append'.1 hab with
      | inl ha => obtain ⟨x, _, ex⟩ := mem_mapL _ ha; rw [← ex]; exact hlt_p _ (res_lt hp0 _)
      | inr hb => obtain ⟨y, _, ey⟩ := mem_mapL _ hb; rw [← ey]; exact Nat.sub_le _ _)
    have hlen := length_le_of_sub (A ++ B) (r0 (p - 1)) (nodup_append hA hB hdisj) hsub
    rw [length_append', length_mapL, length_mapL, length_r0, length_r0, hph] at hlen
    exact absurd hlen (by
      show ¬ (h + 1 + (h + 1) ≤ 2 * h + 1 - 1 + 1)
      rw [show h + 1 + (h + 1) = 2 * h + 1 + 1 from nat_eq_of_check (nenv [h]) (Ring.v 0 + 1 + (Ring.v 0 + 1)) (2 * Ring.v 0 + 1 + 1) rfl rfl rfl]
      exact Nat.not_succ_le_self _)

/-! ## Halving an even multiple -/

theorem two_ne_odd : ∀ N M : Nat, 2 * N ≠ 2 * M + 1
  | 0, _, h => Nat.noConfusion h
  | N + 1, 0, h => Nat.noConfusion (Nat.succ.inj (show 2 * N + 1 + 1 = 0 + 1 from h))
  | N + 1, M + 1, h => two_ne_odd N M (Nat.succ.inj (Nat.succ.inj (show 2 * N + 1 + 1 = 2 * M + 1 + 1 + 1 from h)))

/-- Two numbers of the same parity: their half-sum and half-difference. -/
theorem pair_half {u v q q' : Nat} (e : Nat) (hu : u = 2 * q + e) (hv : v = 2 * q' + e) :
    ∃ s t : Nat, 2 * (s * s + t * t) = u * u + v * v := by
  subst hu; subst hv
  cases Nat.le_total q q' with
  | inl hle =>
    obtain ⟨t, ht⟩ := Nat.le.dest hle
    subst ht
    exact ⟨2 * q + t + e, t, nat_eq_of_check (nenv [q, t, e]) (2 * ((2 * Ring.v 0 + Ring.v 1 + Ring.v 2) * (2 * Ring.v 0 + Ring.v 1 + Ring.v 2) + Ring.v 1 * Ring.v 1)) ((2 * Ring.v 0 + Ring.v 2) * (2 * Ring.v 0 + Ring.v 2) + (2 * (Ring.v 0 + Ring.v 1) + Ring.v 2) * (2 * (Ring.v 0 + Ring.v 1) + Ring.v 2)) rfl rfl rfl⟩
  | inr hle =>
    obtain ⟨t, ht⟩ := Nat.le.dest hle
    subst ht
    exact ⟨2 * q' + t + e, t, nat_eq_of_check (nenv [q', t, e]) (2 * ((2 * Ring.v 0 + Ring.v 1 + Ring.v 2) * (2 * Ring.v 0 + Ring.v 1 + Ring.v 2) + Ring.v 1 * Ring.v 1)) ((2 * (Ring.v 0 + Ring.v 1) + Ring.v 2) * (2 * (Ring.v 0 + Ring.v 1) + Ring.v 2) + (2 * Ring.v 0 + Ring.v 2) * (2 * Ring.v 0 + Ring.v 2)) rfl rfl rfl⟩

/-- **Halving**: if `2N` is a sum of four squares, so is `N`. -/
theorem halve {N : Nat} (h : ∃ a b c d : Nat, a * a + b * b + c * c + d * d = 2 * N) :
    ∃ a b c d : Nat, a * a + b * b + c * c + d * d = N := by
  obtain ⟨a, b, c, d, hs⟩ := h
  obtain ⟨q1, h1⟩ := even_or_odd a
  obtain ⟨q2, h2⟩ := even_or_odd b
  obtain ⟨q3, h3⟩ := even_or_odd c
  obtain ⟨q4, h4⟩ := even_or_odd d
  cases h1 with
  | inl h1 =>
    subst h1
    cases h2 with
    | inl h2 =>
      subst h2
      cases h3 with
      | inl h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1)) (v := (2 * q2)) (q := q1) (q' := q2) 0 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q3)) (v := (2 * q4)) (q := q3) (q' := q4) 0 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1)) + ((2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3) * (2 * Ring.v 3))) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3) * (2 * Ring.v 3)) rfl rfl rfl
        | inr h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 3) + 1) rfl rfl rfl)) (two_ne_odd _ _)
      | inr h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3) * (2 * Ring.v 3)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 2) + 1) rfl rfl rfl)) (two_ne_odd _ _)
        | inr h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1)) (v := (2 * q2)) (q := q1) (q' := q2) 0 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q3 + 1)) (v := (2 * q4 + 1)) (q := q3) (q' := q4) 1 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1)) + ((2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1))) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) rfl rfl rfl
    | inr h2 =>
      subst h2
      cases h3 with
      | inl h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3) * (2 * Ring.v 3)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 1) + 1) rfl rfl rfl)) (two_ne_odd _ _)
        | inr h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1)) (v := (2 * q3)) (q := q1) (q' := q3) 0 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q2 + 1)) (v := (2 * q4 + 1)) (q := q2) (q' := q4) 1 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 2) * (2 * Ring.v 2)) + ((2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1))) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) rfl rfl rfl
      | inr h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1)) (v := (2 * q4)) (q := q1) (q' := q4) 0 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q2 + 1)) (v := (2 * q3 + 1)) (q := q2) (q' := q3) 1 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 3) * (2 * Ring.v 3)) + ((2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1))) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3) * (2 * Ring.v 3)) rfl rfl rfl
        | inr h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0) * (2 * Ring.v 0) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 1 + 2 * Ring.v 2 + 2 * Ring.v 3 + 1) + 1) rfl rfl rfl)) (two_ne_odd _ _)
  | inr h1 =>
    subst h1
    cases h2 with
    | inl h2 =>
      subst h2
      cases h3 with
      | inl h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3) * (2 * Ring.v 3)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 0) + 1) rfl rfl rfl)) (two_ne_odd _ _)
        | inr h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1 + 1)) (v := (2 * q4 + 1)) (q := q1) (q' := q4) 1 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q2)) (v := (2 * q3)) (q := q2) (q' := q3) 0 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) + ((2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2) * (2 * Ring.v 2))) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) rfl rfl rfl
      | inr h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1 + 1)) (v := (2 * q3 + 1)) (q := q1) (q' := q3) 1 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q2)) (v := (2 * q4)) (q := q2) (q' := q4) 0 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1)) + ((2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 3) * (2 * Ring.v 3))) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3) * (2 * Ring.v 3)) rfl rfl rfl
        | inr h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1) * (2 * Ring.v 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 0 + 2 * Ring.v 2 + 2 * Ring.v 3 + 1) + 1) rfl rfl rfl)) (two_ne_odd _ _)
    | inr h2 =>
      subst h2
      cases h3 with
      | inl h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1 + 1)) (v := (2 * q2 + 1)) (q := q1) (q' := q2) 1 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q3)) (v := (2 * q4)) (q := q3) (q' := q4) 0 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1)) + ((2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3) * (2 * Ring.v 3))) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3) * (2 * Ring.v 3)) rfl rfl rfl
        | inr h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2) * (2 * Ring.v 2) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 0 + 2 * Ring.v 1 + 2 * Ring.v 3 + 1) + 1) rfl rfl rfl)) (two_ne_odd _ _)
      | inr h3 =>
        subst h3
        cases h4 with
        | inl h4 =>
          subst h4
          exact absurd (hs.symm.trans (nat_eq_of_check (nenv [q1, q2, q3, q4]) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3) * (2 * Ring.v 3)) (2 * (2 * (Ring.v 0 * Ring.v 0) + 2 * (Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2) + 2 * (Ring.v 3 * Ring.v 3) + 2 * Ring.v 0 + 2 * Ring.v 1 + 2 * Ring.v 2 + 1) + 1) rfl rfl rfl)) (two_ne_odd _ _)
        | inr h4 =>
          subst h4
          obtain ⟨s1, t1, hp1⟩ := pair_half (u := (2 * q1 + 1)) (v := (2 * q2 + 1)) (q := q1) (q' := q2) 1 rfl rfl
          obtain ⟨s2, t2, hp2⟩ := pair_half (u := (2 * q3 + 1)) (v := (2 * q4 + 1)) (q := q3) (q' := q4) 1 rfl rfl
          refine ⟨s1, t1, s2, t2, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) ?_⟩
          rw [show 2 * (s1 * s1 + t1 * t1 + s2 * s2 + t2 * t2) = 2 * (s1 * s1 + t1 * t1) + 2 * (s2 * s2 + t2 * t2) from nat_eq_of_check (nenv [s1, t1, s2, t2]) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1 + Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) (2 * (Ring.v 0 * Ring.v 0 + Ring.v 1 * Ring.v 1) + 2 * (Ring.v 2 * Ring.v 2 + Ring.v 3 * Ring.v 3)) rfl rfl rfl, hp1, hp2, ← hs]
          exact nat_eq_of_check (nenv [q1, q2, q3, q4]) (((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1)) + ((2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1))) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1) + (2 * Ring.v 1 + 1) * (2 * Ring.v 1 + 1) + (2 * Ring.v 2 + 1) * (2 * Ring.v 2 + 1) + (2 * Ring.v 3 + 1) * (2 * Ring.v 3 + 1)) rfl rfl rfl

/-! ## The odd step -/

theorem sq4_congr {a a' b b' c c' d d' : Weight} (ha : Isometric a a') (hb : Isometric b b') (hc : Isometric c c')
    (hd : Isometric d d') : Isometric (sq4 a b c d) (sq4 a' b' c' d') :=
  zadd_congr (zadd_congr (zadd_congr (zmul_congr ha ha) (zmul_congr hb hb)) (zmul_congr hc hc)) (zmul_congr hd hd)

/-- `sq4` of integers with magnitudes is the sum of the squared magnitudes. -/
theorem sq4_pm {a b c d : Weight} {A B C D : Nat} (ha : IsPM a A) (hb : IsPM b B) (hc : IsPM c C) (hd : IsPM d D) :
    Isometric (sq4 a b c d) (zofNat (A * A + B * B + C * C + D * D)) :=
  isometric_trans (zadd_congr (zadd_congr (zadd_congr (zmul_self_of_isPM ha) (zmul_self_of_isPM hb))
      (zmul_self_of_isPM hc)) (zmul_self_of_isPM hd))
    (isometric_trans (zadd_congr (zadd_congr (zofNat_add _ _) (isometric_refl _)) (isometric_refl _))
      (isometric_trans (zadd_congr (zofNat_add _ _) (isometric_refl _)) (zofNat_add _ _)))

theorem le_of_two_mul_le_odd {S q : Nat} (h : 2 * S ≤ 2 * q + 1) : S ≤ q :=
  match Nat.lt_or_ge q S with
  | Or.inl hlt => absurd (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hlt) h)
      (by rw [show 2 * (q + 1) = 2 * q + 1 + 1 from rfl]; exact Nat.not_succ_le_self _)
  | Or.inr hge => hge

theorem mul_self_zero {x : Nat} (h : x * x = 0) : x = 0 := Gauss.sq_eq_zero (b := 0) h

theorem sq_zero_of_sum {A B C D : Nat} (h : A * A + B * B + C * C + D * D = 0) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 :=
  have z : ∀ {x : Nat}, x ≤ A * A + B * B + C * C + D * D → x = 0 := fun hx => Nat.eq_zero_of_le_zero (Nat.le_trans hx (Nat.le_of_eq h))
  ⟨mul_self_zero (z (Nat.le_trans (Nat.le_add_right (A * A) (B * B)) (Nat.le_trans (Nat.le_add_right _ (C * C)) (Nat.le_add_right _ (D * D))))),
   mul_self_zero (z (Nat.le_trans (Nat.le_add_left (B * B) (A * A)) (Nat.le_trans (Nat.le_add_right _ (C * C)) (Nat.le_add_right _ (D * D))))),
   mul_self_zero (z (Nat.le_trans (Nat.le_add_left (C * C) (A * A + B * B)) (Nat.le_add_right _ (D * D)))),
   mul_self_zero (z (Nat.le_add_left (D * D) _))⟩

set_option maxRecDepth 100000 in
/-- **The odd step of the descent**: from `m p` with `m = 2q + 1`, `1 ≤ q`, `m < p`, a smaller multiple
`r p` with `1 ≤ r < m`. -/
theorem odd_step {p q : Nat} (hp : IsPrime p) (hq : 1 ≤ q) (hmp : 2 * q + 1 < p) (h : Rep4 ((2 * q + 1) * p)) :
    ∃ r, 1 ≤ r ∧ r < 2 * q + 1 ∧ Rep4 (r * p) := by
  obtain ⟨a, b, c, d, hs⟩ := h
  have hm0 : 0 < 2 * q + 1 := Nat.zero_lt_succ _
  obtain ⟨k1, s1, S1, ha, hp1, hS1⟩ := Gauss.round a hm0
  obtain ⟨k2, s2, S2, hb, hp2, hS2⟩ := Gauss.round b hm0
  obtain ⟨k3, s3, S3, hc, hp3, hS3⟩ := Gauss.round c hm0
  obtain ⟨k4, s4, S4, hd, hp4, hS4⟩ := Gauss.round d hm0
  -- write m for 2q + 1
  generalize hmdef : 2 * q + 1 = m at hs ha hb hc hd hS1 hS2 hS3 hS4 hmp hm0 ⊢
  have hsq : Isometric (sq4 a b c d) (sq4 (zadd (zmul k1 (zofNat m)) s1) (zadd (zmul k2 (zofNat m)) s2) (zadd (zmul k3 (zofNat m)) s3) (zadd (zmul k4 (zofNat m)) s4)) := sq4_congr ha hb hc hd
  have hsplit : Isometric (sq4 (zadd (zmul k1 (zofNat m)) s1) (zadd (zmul k2 (zofNat m)) s2)
      (zadd (zmul k3 (zofNat m)) s3) (zadd (zmul k4 (zofNat m)) s4))
      (zadd (zmul (zofNat m) (zadd (zmul (zofNat m) (sq4 k1 k2 k3 k4)) (zmul (zofNat 2) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7))))) (sq4 s1 s2 s3 s4)) :=
    Ring.eqv_of_check zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m]) ((((Ring.v 0 * Ring.v 8 + Ring.v 4)) * ((Ring.v 0 * Ring.v 8 + Ring.v 4)) + ((Ring.v 1 * Ring.v 8 + Ring.v 5)) * ((Ring.v 1 * Ring.v 8 + Ring.v 5)) + ((Ring.v 2 * Ring.v 8 + Ring.v 6)) * ((Ring.v 2 * Ring.v 8 + Ring.v 6)) + ((Ring.v 3 * Ring.v 8 + Ring.v 7)) * ((Ring.v 3 * Ring.v 8 + Ring.v 7)))) (Ring.v 8 * (Ring.v 8 * (((Ring.v 0) * (Ring.v 0) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3))) + 2 * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7)) + ((Ring.v 4) * (Ring.v 4) + (Ring.v 5) * (Ring.v 5) + (Ring.v 6) * (Ring.v 6) + (Ring.v 7) * (Ring.v 7))) rfl
  -- the reduced squares are a multiple of m
  have hSS := sq4_pm hp1 hp2 hp3 hp4
  have hmul : Isometric (sq4 s1 s2 s3 s4)
      (zmul (zofNat m) (zadd (zofNat p) (zneg (zadd (zmul (zofNat m) (sq4 k1 k2 k3 k4)) (zmul (zofNat 2) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7))))))) := by
    have e1 : Isometric (zofNat (m * p)) (zadd (zmul (zofNat m) (zadd (zmul (zofNat m) (sq4 k1 k2 k3 k4)) (zmul (zofNat 2) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7))))) (sq4 s1 s2 s3 s4)) :=
      isometric_trans (isometric_symm hs) (isometric_trans hsq hsplit)
    generalize hX : zadd (zmul (zofNat m) (sq4 k1 k2 k3 k4)) (zmul (zofNat 2) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7))) = X at e1 ⊢
    refine isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat m, X, sq4 s1 s2 s3 s4]) (Ring.v 2) ((Ring.v 0 * Ring.v 1 + Ring.v 2) + -(Ring.v 0 * Ring.v 1)) rfl) ?_
    refine isometric_trans (zadd_congr (isometric_symm (isometric_trans (zofNat_mul m p) e1)) (isometric_refl _)) ?_
    exact Ring.eqv_of_check zcring (Ring.env zcring [zofNat m, zofNat p, X]) (Ring.v 0 * Ring.v 1 + -(Ring.v 0 * Ring.v 2)) (Ring.v 0 * (Ring.v 1 + -Ring.v 2)) rfl
  obtain ⟨r, hr, hrz⟩ : ∃ r, S1 * S1 + S2 * S2 + S3 * S3 + S4 * S4 = m * r ∧
      Isometric (sq4 s1 s2 s3 s4) (zmul (zofNat m) (zofNat r)) := by
    generalize hRd : zadd (zofNat p) (zneg (zadd (zmul (zofNat m) (sq4 k1 k2 k3 k4)) (zmul (zofNat 2) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7))))) = R at hmul
    cases Gauss.isPM_mag R with
    | inl hpos =>
      have hz := isometric_trans hmul (zmul_congr (isometric_refl _) hpos)
      exact ⟨_, (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm hSS) (isometric_trans hz (zofNat_mul _ _))), hz⟩
    | inr hneg =>
      have hz := isometric_trans (isometric_symm hSS) (isometric_trans hmul (zmul_congr (isometric_refl _) hneg))
      have h0 : S1 * S1 + S2 * S2 + S3 * S3 + S4 * S4 + m * Gauss.mag R = 0 + 0 :=
        isometric_trans hz (isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat m, zofNat (Gauss.mag R)])
          (Ring.v 0 * -Ring.v 1) (-(Ring.v 0 * Ring.v 1)) rfl) (zneg_congr (zofNat_mul _ _)))
      have hz0 : S1 * S1 + S2 * S2 + S3 * S3 + S4 * S4 = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h0))
      exact ⟨0, hz0.trans (Nat.mul_zero m).symm, isometric_trans hSS (by rw [hz0]; exact Ring.eqv_of_check zcring (Ring.env zcring [zofNat m]) 0 (Ring.v 0 * 0) rfl)⟩
  -- r < m
  have hS : ∀ {S : Nat}, 2 * S ≤ m → S ≤ q := fun h => le_of_two_mul_le_odd (by rw [hmdef]; exact h)
  have hrm : r < m := by
    have hle : m * r ≤ q * q + q * q + q * q + q * q := hr ▸ Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (hS hS1) (hS hS1)) (Nat.mul_le_mul (hS hS2) (hS hS2))) (Nat.mul_le_mul (hS hS3) (hS hS3)))
      (Nat.mul_le_mul (hS hS4) (hS hS4))
    have hlt : q * q + q * q + q * q + q * q < m * m := by
      rw [← hmdef]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ (4 * q))
        (Nat.le_of_eq (nat_eq_of_check (nenv [q]) (Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0 + 1 + 4 * Ring.v 0) ((2 * Ring.v 0 + 1) * (2 * Ring.v 0 + 1)) rfl rfl rfl)))
    exact match Nat.lt_or_ge r m with
      | Or.inl h => h
      | Or.inr hge => absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl m) hge) hle) hlt) (Nat.lt_irrefl _)
  -- r ≥ 1
  have hr1 : 1 ≤ r := by
    cases r with
    | succ r' => exact Nat.le_add_left 1 r'
    | zero =>
      have ⟨e1, e2, e3, e4⟩ := sq_zero_of_sum (hr.trans (Nat.mul_zero m))
      have z1 := eqv_zero_of_isPM_zero (e1 ▸ hp1)
      have z2 := eqv_zero_of_isPM_zero (e2 ▸ hp2)
      have z3 := eqv_zero_of_isPM_zero (e3 ▸ hp3)
      have z4 := eqv_zero_of_isPM_zero (e4 ▸ hp4)
      have hk := sq4_pm (Gauss.isPM_mag k1) (Gauss.isPM_mag k2) (Gauss.isPM_mag k3) (Gauss.isPM_mag k4)
      have hall : Isometric (zofNat (m * p)) (zmul (zofNat (m * m)) (zofNat (Gauss.mag k1 * Gauss.mag k1 + Gauss.mag k2 * Gauss.mag k2 + Gauss.mag k3 * Gauss.mag k3 + Gauss.mag k4 * Gauss.mag k4))) :=
        isometric_trans (isometric_symm hs) (isometric_trans hsq (isometric_trans
          (sq4_congr (zadd_congr (isometric_refl _) z1) (zadd_congr (isometric_refl _) z2) (zadd_congr (isometric_refl _) z3) (zadd_congr (isometric_refl _) z4))
          (isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [k1, k2, k3, k4, zofNat m]) (((Ring.v 0 * Ring.v 4 + 0) * (Ring.v 0 * Ring.v 4 + 0) + (Ring.v 1 * Ring.v 4 + 0) * (Ring.v 1 * Ring.v 4 + 0) + (Ring.v 2 * Ring.v 4 + 0) * (Ring.v 2 * Ring.v 4 + 0) + (Ring.v 3 * Ring.v 4 + 0) * (Ring.v 3 * Ring.v 4 + 0))) ((Ring.v 4 * Ring.v 4) * ((Ring.v 0) * (Ring.v 0) + (Ring.v 1) * (Ring.v 1) + (Ring.v 2) * (Ring.v 2) + (Ring.v 3) * (Ring.v 3))) rfl) (zmul_congr (zofNat_mul m m) hk))))
      have hnat : m * p = m * m * (Gauss.mag k1 * Gauss.mag k1 + Gauss.mag k2 * Gauss.mag k2 + Gauss.mag k3 * Gauss.mag k3 + Gauss.mag k4 * Gauss.mag k4) :=
        (zofNat_iso_iff _ _).1 (isometric_trans hall (zofNat_mul _ _))
      have hpm : m * (Gauss.mag k1 * Gauss.mag k1 + Gauss.mag k2 * Gauss.mag k2 + Gauss.mag k3 * Gauss.mag k3 + Gauss.mag k4 * Gauss.mag k4) = p :=
        (Nat.eq_of_mul_eq_mul_left hm0 ((Distinction.mul_assoc' _ _ _).symm.trans hnat.symm))
      exact (hp.2 _ _ hpm).elim
        (fun e => by
          rw [e] at hmdef
          have h2 : 2 * q = 0 := Nat.succ.inj hmdef
          cases q with
          | zero => exact absurd hq (Nat.lt_irrefl 0)
          | succ q' => exact Nat.noConfusion h2)
        (fun e => absurd (hpm.symm.trans (by rw [e, Nat.mul_one])) (Nat.ne_of_gt hmp))
  -- the smaller multiple
  refine ⟨r, hr1, hrm, ?_⟩
  have hW := sq4_pm (Gauss.isPM_mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7 + Ring.v 9))) (Gauss.isPM_mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6)))) (Gauss.isPM_mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5))) (Gauss.isPM_mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))))
  have hbig : Isometric (zmul (zofNat (m * m)) (sq4 (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7 + Ring.v 9)) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))))) (zofNat (m * p * (m * r))) := by
    refine isometric_trans (zmul_congr (isometric_symm (zofNat_mul m m)) (isometric_refl _)) ?_
    refine isometric_trans (isometric_symm (Ring.eqv_of_check zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (((Ring.v 8 * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7) + Ring.v 8 * Ring.v 9) * (Ring.v 8 * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7) + Ring.v 8 * Ring.v 9) + (Ring.v 8 * (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) * (Ring.v 8 * (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) + (Ring.v 8 * (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) * (Ring.v 8 * (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) + (Ring.v 8 * (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))) * (Ring.v 8 * (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))))) ((Ring.v 8 * Ring.v 8) * ((Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7 + Ring.v 9) * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7 + Ring.v 9) + (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6)) * (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6)) + (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5) * (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5) + (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4)) * (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4)))) rfl)) ?_
    refine isometric_trans (sq4_congr (zadd_congr (isometric_refl _) (isometric_symm hrz)) (isometric_refl _) (isometric_refl _) (isometric_refl _)) ?_
    refine isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (((Ring.v 8 * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7) + ((Ring.v 4) * (Ring.v 4) + (Ring.v 5) * (Ring.v 5) + (Ring.v 6) * (Ring.v 6) + (Ring.v 7) * (Ring.v 7))) * (Ring.v 8 * (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7) + ((Ring.v 4) * (Ring.v 4) + (Ring.v 5) * (Ring.v 5) + (Ring.v 6) * (Ring.v 6) + (Ring.v 7) * (Ring.v 7))) + (Ring.v 8 * (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) * (Ring.v 8 * (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) + (Ring.v 8 * (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) * (Ring.v 8 * (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) + (Ring.v 8 * (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))) * (Ring.v 8 * (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))))) ((((Ring.v 0 * Ring.v 8 + Ring.v 4)) * ((Ring.v 0 * Ring.v 8 + Ring.v 4)) + ((Ring.v 1 * Ring.v 8 + Ring.v 5)) * ((Ring.v 1 * Ring.v 8 + Ring.v 5)) + ((Ring.v 2 * Ring.v 8 + Ring.v 6)) * ((Ring.v 2 * Ring.v 8 + Ring.v 6)) + ((Ring.v 3 * Ring.v 8 + Ring.v 7)) * ((Ring.v 3 * Ring.v 8 + Ring.v 7))) * ((Ring.v 4) * (Ring.v 4) + (Ring.v 5) * (Ring.v 5) + (Ring.v 6) * (Ring.v 6) + (Ring.v 7) * (Ring.v 7))) rfl) ?_
    refine isometric_trans (zmul_congr (isometric_trans (isometric_symm hsq) hs) (isometric_trans hrz (zofNat_mul m r))) ?_
    exact zofNat_mul _ _
  have hnat : m * m * (Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7 + Ring.v 9)) * Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 4 + Ring.v 1 * Ring.v 5 + Ring.v 2 * Ring.v 6 + Ring.v 3 * Ring.v 7 + Ring.v 9)) + Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) * Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 5 + -(Ring.v 1 * Ring.v 4) + Ring.v 2 * Ring.v 7 + -(Ring.v 3 * Ring.v 6))) + Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) * Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 6 + -(Ring.v 1 * Ring.v 7) + -(Ring.v 2 * Ring.v 4) + Ring.v 3 * Ring.v 5)) + Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4))) * Gauss.mag (Ring.eval zcring (Ring.env zcring [k1, k2, k3, k4, s1, s2, s3, s4, zofNat m, zofNat r]) (Ring.v 0 * Ring.v 7 + Ring.v 1 * Ring.v 6 + -(Ring.v 2 * Ring.v 5) + -(Ring.v 3 * Ring.v 4)))) = m * p * (m * r) :=
    (zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm (zofNat_mul _ _)) (isometric_trans (zmul_congr (isometric_refl _) (isometric_symm hW)) hbig))
  exact rep4_of_nat (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm0 hm0) (hnat.trans (nat_eq_of_check (nenv [m, p, r]) (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 2)) (Ring.v 0 * Ring.v 0 * (Ring.v 2 * Ring.v 1)) rfl rfl rfl)))

/-! ## The descent -/

theorem descent {p : Nat} (hp : IsPrime p) : ∀ n m, m ≤ n → 1 ≤ m → m < p → Rep4 (m * p) → Rep4 p := by
  intro n
  induction n with
  | zero => intro m hmn hm1 _ _; exact absurd (Nat.le_trans hm1 hmn) (Nat.not_succ_le_zero 0)
  | succ n ih =>
    intro m hmn hm1 hmp hrep
    cases m with
    | zero => exact absurd hm1 (Nat.not_succ_le_zero 0)
    | succ m' =>
      cases m' with
      | zero => rw [Nat.one_mul] at hrep; exact hrep
      | succ m'' =>
        obtain ⟨q, hq⟩ := even_or_odd (m'' + 1 + 1)
        cases hq with
        | inl he =>
          have hq1 : 1 ≤ q := by
            cases q with
            | zero => exact absurd he (fun h => Nat.noConfusion h)
            | succ q' => exact Nat.le_add_left 1 q'
          have hqm : q < m'' + 1 + 1 := by
            rw [he]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hq1) (Nat.le_of_eq (Nat.two_mul q).symm)
          have h2 := halve (N := q * p) (by
            rw [he] at hrep
            have ⟨a, b, c, d, hs⟩ := nat_of_rep4 hrep
            exact ⟨a, b, c, d, hs.trans (Distinction.mul_assoc' 2 q p)⟩)
          have ⟨a, b, c, d, hs⟩ := h2
          exact ih q (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hqm hmn)) hq1 (Nat.lt_trans hqm hmp) (rep4_of_nat hs)
        | inr ho =>
          have hq1 : 1 ≤ q := by
            cases q with
            | zero => exact absurd (Nat.succ.inj ho) (fun h => Nat.noConfusion h)
            | succ q' => exact Nat.le_add_left 1 q'
          rw [ho] at hrep hmp hmn
          obtain ⟨r, hr1, hrm, hrep'⟩ := odd_step hp hq1 hmp hrep
          exact ih r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrm hmn)) hr1 (Nat.lt_trans hrm hmp) hrep'

/-- **Every prime is a sum of four squares.** -/
theorem rep4_prime {p : Nat} (hp : IsPrime p) : Rep4 p := by
  obtain ⟨h, hh⟩ := even_or_odd p
  cases hh with
  | inl he =>
    have h1 : h = 1 := (hp.2 2 h he.symm).elim (fun e => absurd (Nat.succ.inj e) (fun h => Nat.noConfusion h)) id
    rw [he, h1]; exact rep4_two
  | inr ho =>
    have h1 : 1 ≤ h := by
      cases h with
      | zero => rw [ho] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
      | succ h' => exact Nat.le_add_left 1 h'
    obtain ⟨m, x, y, hm1, hmp, hxy⟩ := sum_sq_add_one hp ho h1
    exact descent hp m m (Nat.le_refl m) hm1 hmp (rep4_of_nat (a := x) (b := y) (c := 1) (d := 0) (hxy.trans (Nat.mul_comm p m)))

/-- **Lagrange's four-square theorem**: every natural is a sum of four squares. -/
theorem four_squares (n : Nat) : ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n :=
  nat_of_rep4 (rep4_of_primes (fun _ hp => rep4_prime hp) n)

end Four

end Geometry

