import Geometry.«46_SelfRelationHasThreeSpatialAxesAndOneParametricAxis»

/-!
# 74 — The whole tower never stops

(Title chosen by the author 2026-12-23. The author asked for a single object for the whole infinite tower, for Paper V.) No axioms.

Module 43 doubles a ring with conjugation `n` times, for every `n`, and shows that the parts of each level form a lattice of choices of
doublings. Here all levels are taken together.

* **One ring** (`StarRing.tower`): an element is an element of some level (`StarRing.Tower`), and two are equal when they agree carried up to a
  common level (`StarRing.TEqv`; then at every common level, `StarRing.tEqv_at`). It is again a ring with conjugation. It contains every
  level faithfully, each inside the next (`StarRing.incl_hom`), and it is universal: homomorphisms out of the levels that agree along the
  copies come from exactly one map out of the tower, again a homomorphism (`StarRing.tower_universal`).
* **One lattice** (`StarRing.tower_lattice`): every choice of doublings, finite or not, gives a part of the tower (`StarRing.TPart`). Shared elements are
  those of the shared choices, joined choices generate, opposite choices are complements, the bottom is the starting ring and the top is the
  tower; when `1 ≠ 0` inclusion of parts is inclusion of choices. Level `n` is the part of the first `n` doublings (`StarRing.level_part`).
* **The tower recurs in itself** (`StarRing.tower_in_itself`): the part of any choice that never stops making doublings is a copy of the whole tower;
  the map keeps the starting ring and sends the unit of the `m`-th doubling to that of the `m`-th doubling made. A choice of
  finitely many gives a copy of the level that counts them (`StarRing.tower_finite`).
* **Over the reals** (`Real.tower_facts`) it is neither commutative nor associative and has zero divisors.
-/

namespace Geometry

open NumberTheory

universe u v

namespace StarRing

variable {R : Type u} (K : StarRing R)

/-! ## The unending tower as one ring

An element of the unending tower is an element of some level; two are equal when they agree at a common later level. -/

/-- `x` of level `n`, seen at level `k`: carried up when `n ≤ k` (and `0` when `k < n`, which is never used). -/
def see (n : Nat) (x : CD R n) : (k : Nat) → CD R k
  | 0 => match Nat.decEq n 0 with
    | isTrue h => h ▸ x
    | isFalse _ => K.zero
  | k + 1 => match Nat.decEq n (k + 1) with
    | isTrue h => h ▸ x
    | isFalse _ => (K.iter k).inl (see n x k)

theorem see_self : (n : Nat) → (x : CD R n) → K.see n x n = x
  | 0, x => by unfold see; cases h : Nat.decEq 0 0 with
    | isTrue e => rfl
    | isFalse e => exact absurd rfl e
  | n + 1, x => by unfold see; cases h : Nat.decEq (n + 1) (n + 1) with
    | isTrue e => rfl
    | isFalse e => exact absurd rfl e

theorem see_succ {n k : Nat} (h : n ≤ k) (x : CD R n) : K.see n x (k + 1) = (K.iter k).inl (K.see n x k) := by
  show (match Nat.decEq n (k + 1) with | isTrue h => h ▸ x | isFalse _ => (K.iter k).inl (K.see n x k)) = _
  cases Nat.decEq n (k + 1) with
  | isTrue e => subst e; exact absurd h (Nat.not_succ_le_self k)
  | isFalse _ => rfl

theorem see_see {n m : Nat} (h : n ≤ m) (x : CD R n) {k : Nat} (hk : m ≤ k) : K.see m (K.see n x m) k = K.see n x k := by
  induction hk with
  | refl => exact K.see_self m _
  | step hk ih => rw [K.see_succ hk, ih, K.see_succ (Nat.le_trans h hk)]

theorem see_eqv_iff {n : Nat} (x y : CD R n) {k : Nat} (hk : n ≤ k) :
    (K.iter k).eqv (K.see n x k) (K.see n y k) ↔ (K.iter n).eqv x y := by
  induction hk with
  | refl => rw [K.see_self, K.see_self]
  | step hk ih => rw [K.see_succ hk, K.see_succ hk]; exact ⟨fun h => ih.1 h.1, fun h => (K.iter _).inl_congr (ih.2 h)⟩

theorem see_add {n : Nat} (x y : CD R n) {k : Nat} (hk : n ≤ k) :
    (K.iter k).eqv (K.see n ((K.iter n).add x y) k) ((K.iter k).add (K.see n x k) (K.see n y k)) := by
  induction hk with
  | refl => rw [K.see_self, K.see_self, K.see_self]; exact (K.iter n).refl _
  | @step k hk ih => rw [K.see_succ hk, K.see_succ hk, K.see_succ hk]
                     exact (K.iter k).double.trans ((K.iter k).inl_congr ih) ((K.iter k).double.symm ((K.iter k).inl_add _ _))

theorem see_mul {n : Nat} (x y : CD R n) {k : Nat} (hk : n ≤ k) :
    (K.iter k).eqv (K.see n ((K.iter n).mul x y) k) ((K.iter k).mul (K.see n x k) (K.see n y k)) := by
  induction hk with
  | refl => rw [K.see_self, K.see_self, K.see_self]; exact (K.iter n).refl _
  | @step k hk ih => rw [K.see_succ hk, K.see_succ hk, K.see_succ hk]
                     exact (K.iter k).double.trans ((K.iter k).inl_congr ih) ((K.iter k).double.symm ((K.iter k).inl_mul _ _))

theorem see_neg {n : Nat} (x : CD R n) {k : Nat} (hk : n ≤ k) :
    (K.iter k).eqv (K.see n ((K.iter n).neg x) k) ((K.iter k).neg (K.see n x k)) := by
  induction hk with
  | refl => rw [K.see_self, K.see_self]; exact (K.iter n).refl _
  | @step k hk ih => rw [K.see_succ hk, K.see_succ hk]
                     exact (K.iter k).double.trans ((K.iter k).inl_congr ih) ((K.iter k).double.symm ((K.iter k).inl_neg _))

theorem see_conj {n : Nat} (x : CD R n) {k : Nat} (hk : n ≤ k) :
    (K.iter k).eqv (K.see n ((K.iter n).conj x) k) ((K.iter k).conj (K.see n x k)) := by
  induction hk with
  | refl => rw [K.see_self, K.see_self]; exact (K.iter n).refl _
  | @step k hk ih => rw [K.see_succ hk, K.see_succ hk]
                     exact (K.iter k).double.trans ((K.iter k).inl_congr ih) ((K.iter k).double.symm ((K.iter k).inl_conj _))

theorem see_one (n : Nat) {k : Nat} (hk : n ≤ k) : K.see n (K.iter n).one k = (K.iter k).one := by
  induction hk with
  | refl => exact K.see_self n _
  | step hk ih => rw [K.see_succ hk, ih]; rfl

theorem see_zero (n : Nat) {k : Nat} (hk : n ≤ k) : K.see n (K.iter n).zero k = (K.iter k).zero := by
  induction hk with
  | refl => exact K.see_self n _
  | step hk ih => rw [K.see_succ hk, ih]; rfl

/-- **The elements of the unending tower**: an element of some level. -/
def Tower (R : Type u) : Type u := (n : Nat) × CD R n

/-- `a` seen at level `k`. -/
def seen (a : Tower R) (k : Nat) : CD R k := K.see a.1 a.2 k

/-- Equal at a common later level. -/
def TEqv (a b : Tower R) : Prop := ∃ k, a.1 ≤ k ∧ b.1 ≤ k ∧ (K.iter k).eqv (K.seen a k) (K.seen b k)

theorem tEqv_def (a b : Tower R) : K.TEqv a b = ∃ k, a.1 ≤ k ∧ b.1 ≤ k ∧ (K.iter k).eqv (K.seen a k) (K.seen b k) := rfl

/-- Equal at one common level is equal at every common level. -/
theorem tEqv_at {a b : Tower R} (h : K.TEqv a b) {k : Nat} (ha : a.1 ≤ k) (hb : b.1 ≤ k) :
    (K.iter k).eqv (K.seen a k) (K.seen b k) := by
  obtain ⟨j, ja, jb, e⟩ := h
  cases Nat.le_total j k with
  | inl l =>
    have t := (K.see_eqv_iff _ _ l).2 e
    unfold seen at t; rw [K.see_see ja _ l, K.see_see jb _ l] at t; exact t
  | inr l =>
    refine (K.see_eqv_iff _ _ l).1 ?_
    unfold seen; rw [K.see_see ha _ l, K.see_see hb _ l]; exact e

def tadd (a b : Tower R) : Tower R := ⟨a.1 + b.1, (K.iter (a.1 + b.1)).add (K.seen a _) (K.seen b _)⟩
def tmul (a b : Tower R) : Tower R := ⟨a.1 + b.1, (K.iter (a.1 + b.1)).mul (K.seen a _) (K.seen b _)⟩
def tneg (a : Tower R) : Tower R := ⟨a.1, (K.iter a.1).neg a.2⟩
def tconj (a : Tower R) : Tower R := ⟨a.1, (K.iter a.1).conj a.2⟩

theorem le_l {a b k : Nat} (h : a + b ≤ k) : a ≤ k := Nat.le_trans (Nat.le_add_right a b) h
theorem le_r {a b k : Nat} (h : a + b ≤ k) : b ≤ k := Nat.le_trans (Nat.le_add_left b a) h

theorem seen_add (a b : Tower R) {k : Nat} (h : a.1 + b.1 ≤ k) :
    (K.iter k).eqv (K.seen (K.tadd a b) k) ((K.iter k).add (K.seen a k) (K.seen b k)) := by
  have t := K.see_add (K.seen a (a.1 + b.1)) (K.seen b (a.1 + b.1)) h
  have ea : K.see (a.1 + b.1) (K.seen a (a.1 + b.1)) k = K.seen a k := K.see_see (Nat.le_add_right _ _) _ h
  have eb : K.see (a.1 + b.1) (K.seen b (a.1 + b.1)) k = K.seen b k := K.see_see (Nat.le_add_left _ _) _ h
  rw [ea, eb] at t; exact t

theorem seen_mul (a b : Tower R) {k : Nat} (h : a.1 + b.1 ≤ k) :
    (K.iter k).eqv (K.seen (K.tmul a b) k) ((K.iter k).mul (K.seen a k) (K.seen b k)) := by
  have t := K.see_mul (K.seen a (a.1 + b.1)) (K.seen b (a.1 + b.1)) h
  have ea : K.see (a.1 + b.1) (K.seen a (a.1 + b.1)) k = K.seen a k := K.see_see (Nat.le_add_right _ _) _ h
  have eb : K.see (a.1 + b.1) (K.seen b (a.1 + b.1)) k = K.seen b k := K.see_see (Nat.le_add_left _ _) _ h
  rw [ea, eb] at t; exact t

theorem seen_neg (a : Tower R) {k : Nat} (h : a.1 ≤ k) : (K.iter k).eqv (K.seen (K.tneg a) k) ((K.iter k).neg (K.seen a k)) :=
  K.see_neg a.2 h
theorem seen_conj (a : Tower R) {k : Nat} (h : a.1 ≤ k) : (K.iter k).eqv (K.seen (K.tconj a) k) ((K.iter k).conj (K.seen a k)) :=
  K.see_conj a.2 h

/-- **The unending tower is a ring with conjugation.** -/
def tower : StarRing (Tower R) where
  zero := ⟨0, K.zero⟩
  one := ⟨0, K.one⟩
  add := K.tadd
  mul := K.tmul
  neg := K.tneg
  conj := K.tconj
  eqv := K.TEqv
  refl a := ⟨a.1, Nat.le_refl _, Nat.le_refl _, (K.iter _).refl _⟩
  symm := fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, (K.iter k).symm e⟩
  trans := fun {a b c} h h' =>
    ⟨a.1 + b.1 + c.1, le_l (le_l (Nat.le_refl _)), le_r (Nat.le_refl _),
      (K.iter _).trans (K.tEqv_at h (le_l (le_l (Nat.le_refl _))) (le_r (le_l (Nat.le_refl _))))
        (K.tEqv_at h' (le_r (le_l (Nat.le_refl _))) (le_r (Nat.le_refl _)))⟩
  add_congr := fun {a a' b b'} h h' => by
    have hl : a.1 + b.1 ≤ (a.1 + b.1) + (a'.1 + b'.1) := Nat.le_add_right _ _
    have hr : a'.1 + b'.1 ≤ (a.1 + b.1) + (a'.1 + b'.1) := Nat.le_add_left _ _
    exact ⟨_, hl, hr, (K.iter _).trans (K.seen_add a b hl) ((K.iter _).trans
      ((K.iter _).add_congr (K.tEqv_at h (le_l hl) (le_l hr)) (K.tEqv_at h' (le_r hl) (le_r hr))) ((K.iter _).symm (K.seen_add a' b' hr)))⟩
  mul_congr := fun {a a' b b'} h h' => by
    have hl : a.1 + b.1 ≤ (a.1 + b.1) + (a'.1 + b'.1) := Nat.le_add_right _ _
    have hr : a'.1 + b'.1 ≤ (a.1 + b.1) + (a'.1 + b'.1) := Nat.le_add_left _ _
    exact ⟨_, hl, hr, (K.iter _).trans (K.seen_mul a b hl) ((K.iter _).trans
      ((K.iter _).mul_congr (K.tEqv_at h (le_l hl) (le_l hr)) (K.tEqv_at h' (le_r hl) (le_r hr))) ((K.iter _).symm (K.seen_mul a' b' hr)))⟩
  neg_congr := fun {a a'} ⟨k, ha, hb, e⟩ => ⟨k, ha, hb, (K.iter k).trans (K.seen_neg a ha)
    ((K.iter k).trans ((K.iter k).neg_congr e) ((K.iter k).symm (K.seen_neg a' hb)))⟩
  conj_congr := fun {a a'} ⟨k, ha, hb, e⟩ => ⟨k, ha, hb, (K.iter k).trans (K.seen_conj a ha)
    ((K.iter k).trans ((K.iter k).conj_congr e) ((K.iter k).symm (K.seen_conj a' hb)))⟩
  add_assoc a b c := by
    have hl : a.1 + b.1 + c.1 ≤ (a.1 + b.1 + c.1) + (a.1 + (b.1 + c.1)) := Nat.le_add_right _ _
    have hr : a.1 + (b.1 + c.1) ≤ (a.1 + b.1 + c.1) + (a.1 + (b.1 + c.1)) := Nat.le_add_left _ _
    let L := K.iter ((a.1 + b.1 + c.1) + (a.1 + (b.1 + c.1)))
    exact ⟨_, hl, hr, L.trans (K.seen_add (K.tadd a b) c hl) (L.trans (L.add_congr (K.seen_add a b (le_l hl)) (L.refl _))
      (L.trans (L.add_assoc _ _ _) (L.symm (L.trans (K.seen_add a (K.tadd b c) hr) (L.add_congr (L.refl _) (K.seen_add b c (le_r hr)))))))⟩
  add_comm a b := by
    have hl : a.1 + b.1 ≤ (a.1 + b.1) + (b.1 + a.1) := Nat.le_add_right _ _
    have hr : b.1 + a.1 ≤ (a.1 + b.1) + (b.1 + a.1) := Nat.le_add_left _ _
    let L := K.iter ((a.1 + b.1) + (b.1 + a.1))
    exact ⟨_, hl, hr, L.trans (K.seen_add a b hl) (L.trans (L.add_comm _ _) (L.symm (K.seen_add b a hr)))⟩
  add_zero a := by
    let L := K.iter a.1
    refine ⟨a.1, Nat.le_refl _, Nat.le_refl _, L.trans (K.seen_add a ⟨0, K.zero⟩ (Nat.le_refl _)) ?_⟩
    have z : K.seen ⟨0, K.zero⟩ a.1 = L.zero := K.see_zero 0 (Nat.zero_le _)
    rw [z]; exact L.add_zero _
  add_neg a := by
    have h : a.1 + a.1 ≤ a.1 + a.1 := Nat.le_refl _
    let L := K.iter (a.1 + a.1)
    refine ⟨a.1 + a.1, h, Nat.zero_le _, L.trans (K.seen_add a (K.tneg a) h) (L.trans (L.add_congr (L.refl _) (K.seen_neg a (le_l h))) ?_)⟩
    have z : K.seen ⟨0, K.zero⟩ (a.1 + a.1) = L.zero := K.see_zero 0 (Nat.zero_le _)
    rw [z]; exact L.add_neg _
  mul_one a := by
    let L := K.iter a.1
    refine ⟨a.1, Nat.le_refl _, Nat.le_refl _, L.trans (K.seen_mul a ⟨0, K.one⟩ (Nat.le_refl _)) ?_⟩
    have z : K.seen ⟨0, K.one⟩ a.1 = L.one := K.see_one 0 (Nat.zero_le _)
    rw [z]; exact L.mul_one _
  one_mul a := by
    let L := K.iter a.1
    have h : 0 + a.1 ≤ a.1 := Nat.le_of_eq (Nat.zero_add _)
    refine ⟨a.1, h, Nat.le_refl _, L.trans (K.seen_mul ⟨0, K.one⟩ a h) ?_⟩
    have z : K.seen ⟨0, K.one⟩ a.1 = L.one := K.see_one 0 (Nat.zero_le _)
    rw [z]; exact L.one_mul _
  mul_add a b c := by
    have hl : a.1 + (b.1 + c.1) ≤ (a.1 + (b.1 + c.1)) + ((a.1 + b.1) + (a.1 + c.1)) := Nat.le_add_right _ _
    have hr : (a.1 + b.1) + (a.1 + c.1) ≤ (a.1 + (b.1 + c.1)) + ((a.1 + b.1) + (a.1 + c.1)) := Nat.le_add_left _ _
    let L := K.iter ((a.1 + (b.1 + c.1)) + ((a.1 + b.1) + (a.1 + c.1)))
    exact ⟨_, hl, hr, L.trans (K.seen_mul a (K.tadd b c) hl) (L.trans (L.mul_congr (L.refl _) (K.seen_add b c (le_r hl)))
      (L.trans (L.mul_add _ _ _) (L.symm (L.trans (K.seen_add (K.tmul a b) (K.tmul a c) hr)
        (L.add_congr (K.seen_mul a b (le_l hr)) (K.seen_mul a c (le_r hr)))))))⟩
  add_mul a b c := by
    have hl : (a.1 + b.1) + c.1 ≤ ((a.1 + b.1) + c.1) + ((a.1 + c.1) + (b.1 + c.1)) := Nat.le_add_right _ _
    have hr : (a.1 + c.1) + (b.1 + c.1) ≤ ((a.1 + b.1) + c.1) + ((a.1 + c.1) + (b.1 + c.1)) := Nat.le_add_left _ _
    let L := K.iter (((a.1 + b.1) + c.1) + ((a.1 + c.1) + (b.1 + c.1)))
    exact ⟨_, hl, hr, L.trans (K.seen_mul (K.tadd a b) c hl) (L.trans (L.mul_congr (K.seen_add a b (le_l hl)) (L.refl _))
      (L.trans (L.add_mul _ _ _) (L.symm (L.trans (K.seen_add (K.tmul a c) (K.tmul b c) hr)
        (L.add_congr (K.seen_mul a c (le_l hr)) (K.seen_mul b c (le_r hr)))))))⟩
  conj_conj a := by
    let L := K.iter a.1
    have h := Nat.le_refl a.1
    exact ⟨a.1, h, h, L.trans (K.seen_conj (K.tconj a) h) (L.trans (L.conj_congr (K.seen_conj a h)) (L.conj_conj _))⟩
  conj_add a b := by
    have h : a.1 + b.1 ≤ a.1 + b.1 := Nat.le_refl _
    let L := K.iter (a.1 + b.1)
    exact ⟨_, h, h, L.trans (K.seen_conj (K.tadd a b) h) (L.trans (L.conj_congr (K.seen_add a b h)) (L.trans (L.conj_add _ _)
      (L.symm (L.trans (K.seen_add (K.tconj a) (K.tconj b) h) (L.add_congr (K.seen_conj a (le_l h)) (K.seen_conj b (le_r h)))))))⟩
  conj_mul a b := by
    have hl : a.1 + b.1 ≤ (a.1 + b.1) + (b.1 + a.1) := Nat.le_add_right _ _
    have hr : b.1 + a.1 ≤ (a.1 + b.1) + (b.1 + a.1) := Nat.le_add_left _ _
    let L := K.iter ((a.1 + b.1) + (b.1 + a.1))
    exact ⟨_, hl, hr, L.trans (K.seen_conj (K.tmul a b) hl) (L.trans (L.conj_congr (K.seen_mul a b hl)) (L.trans (L.conj_mul _ _)
      (L.symm (L.trans (K.seen_mul (K.tconj b) (K.tconj a) hr) (L.mul_congr (K.seen_conj b (le_l hr)) (K.seen_conj a (le_r hr)))))))⟩
  conj_one := ⟨0, Nat.le_refl _, Nat.le_refl _, K.conj_one⟩

/-! ## Every level is in it -/

/-- Level `n` in the tower. -/
def incl (n : Nat) (x : CD R n) : Tower R := ⟨n, x⟩

/-- **The tower contains every level**, faithfully and with all its operations, each inside the next. -/
theorem incl_hom (n : Nat) :
    (∀ x y, K.tower.eqv (incl n x) (incl n y) ↔ (K.iter n).eqv x y) ∧
    K.tower.eqv (incl n (K.iter n).one) K.tower.one ∧
    (∀ x y, K.tower.eqv (incl n ((K.iter n).add x y)) (K.tower.add (incl n x) (incl n y))) ∧
    (∀ x y, K.tower.eqv (incl n ((K.iter n).mul x y)) (K.tower.mul (incl n x) (incl n y))) ∧
    (∀ x, K.tower.eqv (incl n ((K.iter n).neg x)) (K.tower.neg (incl n x))) ∧
    (∀ x, K.tower.eqv (incl n ((K.iter n).conj x)) (K.tower.conj (incl n x))) ∧
    ∀ x, K.tower.eqv (incl (n + 1) ((K.iter n).inl x)) (incl n x) := by
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ⟨n, Nat.le_refl _, Nat.le_refl _, (K.see_eqv_iff _ _ (Nat.le_refl _)).2 h⟩⟩,
    ⟨n, Nat.le_refl _, Nat.zero_le _, ?_⟩, fun x y => ?_, fun x y => ?_, fun _ => K.tower.refl _, fun _ => K.tower.refl _, fun x => ?_⟩
  · exact (K.see_eqv_iff _ _ (Nat.le_refl _)).1 (K.tEqv_at h (Nat.le_refl _) (Nat.le_refl _))
  · have a : K.seen (incl n (K.iter n).one) n = (K.iter n).one := K.see_self n _
    have b : K.seen K.tower.one n = (K.iter n).one := K.see_one 0 (Nat.zero_le _)
    rw [a, b]; exact (K.iter n).refl _
  · exact ⟨n + n, Nat.le_add_right _ _, Nat.le_refl _, (K.iter _).trans (K.see_add x y (Nat.le_add_right _ _))
      ((K.iter _).symm (K.seen_add (incl n x) (incl n y) (Nat.le_refl _)))⟩
  · exact ⟨n + n, Nat.le_add_right _ _, Nat.le_refl _, (K.iter _).trans (K.see_mul x y (Nat.le_add_right _ _))
      ((K.iter _).symm (K.seen_mul (incl n x) (incl n y) (Nat.le_refl _)))⟩
  · refine ⟨n + 1, Nat.le_refl _, Nat.le_succ n, ?_⟩
    have a : K.seen (incl (n + 1) ((K.iter n).inl x)) (n + 1) = (K.iter n).inl x := K.see_self (n + 1) _
    have b : K.seen (incl n x) (n + 1) = (K.iter n).inl (K.see n x n) := K.see_succ (Nat.le_refl n) x
    rw [a, b, K.see_self]; exact (K.iter (n + 1)).refl _

/-- The zeros of the levels are the zero of the tower. -/
theorem incl_zero : (n : Nat) → K.tower.eqv (incl n (K.iter n).zero) K.tower.zero
  | 0 => K.tower.refl _
  | n + 1 => K.tower.trans ((K.incl_hom n).2.2.2.2.2.2 (K.iter n).zero) (incl_zero n)

/-- `f` respects equality, `1`, sums, products, negatives and conjugates. -/
def IsHom {A : Type u} {B : Type v} (X : StarRing A) (Y : StarRing B) (f : A → B) : Prop :=
  (∀ x y, X.eqv x y → Y.eqv (f x) (f y)) ∧ Y.eqv (f X.one) Y.one ∧
  (∀ x y, Y.eqv (f (X.add x y)) (Y.add (f x) (f y))) ∧ (∀ x y, Y.eqv (f (X.mul x y)) (Y.mul (f x) (f y))) ∧
  (∀ x, Y.eqv (f (X.neg x)) (Y.neg (f x))) ∧ (∀ x, Y.eqv (f (X.conj x)) (Y.conj (f x)))

/-- **The universal property**: homomorphisms out of the levels that agree along the copies come from exactly one map out of the tower; it is
a homomorphism, and faithful when they are. -/
theorem tower_universal {W : Type v} (L : StarRing W) (f : (n : Nat) → CD R n → W)
    (fh : ∀ n, IsHom (K.iter n) L (f n)) (fi : ∀ n x, L.eqv (f (n + 1) ((K.iter n).inl x)) (f n x)) :
    ∃ g : Tower R → W, IsHom K.tower L g ∧ (∀ n x, L.eqv (g (incl n x)) (f n x)) ∧
      ((∀ n x y, L.eqv (f n x) (f n y) → (K.iter n).eqv x y) → ∀ a b, L.eqv (g a) (g b) → K.tower.eqv a b) ∧
      ∀ g' : Tower R → W, (∀ n x, L.eqv (g' (incl n x)) (f n x)) → ∀ a, L.eqv (g' a) (g a) := by
  have up : ∀ {n : Nat} (x : CD R n) {k : Nat}, n ≤ k → L.eqv (f k (K.see n x k)) (f n x) := by
    intro n x k hk
    induction hk with
    | refl => rw [K.see_self]; exact L.refl _
    | step hk ih => rw [K.see_succ hk]; exact L.trans (fi _ _) ih
  refine ⟨fun a => f a.1 a.2, ⟨fun a b ⟨k, ha, hb, e⟩ => L.trans (L.symm (up a.2 ha)) (L.trans ((fh k).1 _ _ e) (up b.2 hb)),
    (fh 0).2.1, fun a b => ?_, fun a b => ?_, fun a => (fh a.1).2.2.2.2.1 _, fun a => (fh a.1).2.2.2.2.2 _⟩,
    fun _ _ => L.refl _, fun inj a b e => ?_, fun _ h a => h a.1 a.2⟩
  · exact L.trans ((fh _).2.2.1 _ _) (L.add_congr (up a.2 (Nat.le_add_right _ _)) (up b.2 (Nat.le_add_left _ _)))
  · exact L.trans ((fh _).2.2.2.1 _ _) (L.mul_congr (up a.2 (Nat.le_add_right _ _)) (up b.2 (Nat.le_add_left _ _)))
  · exact ⟨a.1 + b.1, Nat.le_add_right _ _, Nat.le_add_left _ _, inj _ _ _
      (L.trans (up a.2 (Nat.le_add_right _ _)) (L.trans e (L.symm (up b.2 (Nat.le_add_left _ _)))))⟩

/-! ## One lattice -/

/-- **The part of the tower made by the doublings chosen in `S`.** -/
def TPart (S : Nat → Bool) (a : Tower R) : Prop := K.Part S a.1 a.2

theorem part_see (S : Nat → Bool) {n : Nat} (x : CD R n) {k : Nat} (hk : n ≤ k) : K.Part S k (K.see n x k) ↔ K.Part S n x := by
  induction hk with
  | refl => rw [K.see_self]
  | @step k hk ih => rw [K.see_succ hk]
                     exact ⟨fun p => ih.1 p.1, fun p => ⟨ih.2 p, (K.part_isSub S k).zero, fun _ => (K.iter k).refl _⟩⟩

theorem tPart_isSub (S : Nat → Bool) : K.tower.IsSub (K.TPart S) where
  congr := fun {a b} ⟨k, ha, hb, e⟩ p => (K.part_see S b.2 hb).1 ((K.part_isSub S k).congr e ((K.part_see S a.2 ha).2 p))
  zero := trivial
  one := trivial
  add := fun {a b} p q => (K.part_isSub S _).add ((K.part_see S a.2 (Nat.le_add_right _ _)).2 p) ((K.part_see S b.2 (Nat.le_add_left _ _)).2 q)
  mul := fun {a b} p q => (K.part_isSub S _).mul ((K.part_see S a.2 (Nat.le_add_right _ _)).2 p) ((K.part_see S b.2 (Nat.le_add_left _ _)).2 q)
  neg := fun p => (K.part_isSub S _).neg p
  conj := fun p => (K.part_isSub S _).conj p

/-- A part closed in the tower is closed at each level. -/
theorem isSub_incl {P : Tower R → Prop} (hP : K.tower.IsSub P) (n : Nat) : (K.iter n).IsSub (fun x => P (incl n x)) :=
  let ⟨e, o, a, m, g, c, _⟩ := K.incl_hom n
  { congr := fun h p => hP.congr ((e _ _).2 h) p
    zero := hP.congr (K.tower.symm (show K.tower.eqv (incl n (K.iter n).zero) K.tower.zero from
      ⟨n, Nat.le_refl _, Nat.zero_le _, by
        have a : K.seen (incl n (K.iter n).zero) n = (K.iter n).zero := K.see_self n _
        have b : K.seen K.tower.zero n = (K.iter n).zero := K.see_zero 0 (Nat.zero_le _)
        rw [a, b]; exact (K.iter n).refl _⟩)) hP.zero
    one := hP.congr (K.tower.symm o) hP.one
    add := fun p q => hP.congr (K.tower.symm (a _ _)) (hP.add p q)
    mul := fun p q => hP.congr (K.tower.symm (m _ _)) (hP.mul p q)
    neg := fun p => hP.congr (K.tower.symm (g _)) (hP.neg p)
    conj := fun p => hP.congr (K.tower.symm (c _)) (hP.conj p) }

/-- **The unending tower is one lattice of doublings**, indexed by all choices, finite or not. Shared elements are those of the shared
choices; the joined choices give the least closed part containing both; the choice of everything gives the tower, the choice of nothing
the starting ring; opposite choices are complements; and, when `1 ≠ 0`, inclusion of parts is inclusion of choices. -/
theorem tower_lattice (S T : Nat → Bool) :
    (∀ a, K.TPart (fun k => S k && T k) a ↔ K.TPart S a ∧ K.TPart T a) ∧
    ((∀ a, K.TPart S a ∨ K.TPart T a → K.TPart (fun k => S k || T k) a) ∧ ∀ P, K.tower.IsSub P → (∀ a, K.TPart S a → P a) →
      (∀ a, K.TPart T a → P a) → ∀ a, K.TPart (fun k => S k || T k) a → P a) ∧
    (∀ a, K.TPart (fun _ => true) a) ∧
    (∀ a, K.TPart (fun _ => false) a ↔ ∃ r : R, K.tower.eqv (incl 0 r) a) ∧
    ((∀ a, K.TPart S a ∧ K.TPart (fun k => !S k) a ↔ K.TPart (fun _ => false) a) ∧ ∀ P, K.tower.IsSub P → (∀ a, K.TPart S a → P a) →
      (∀ a, K.TPart (fun k => !S k) a → P a) → ∀ a, P a) ∧
    (¬ K.eqv K.one K.zero → ((∀ a, K.TPart S a → K.TPart T a) ↔ ∀ k, S k = true → T k = true)) := by
  refine ⟨fun a => K.part_and_iff S T a.1 a.2, ⟨fun a h => h.elim (K.part_le_or S T a.1 a.2).1 (K.part_le_or S T a.1 a.2).2,
    fun P hP hS hT a p => K.part_or_least S T a.1 (K.isSub_incl hP a.1) (fun x => hS ⟨a.1, x⟩) (fun x => hT ⟨a.1, x⟩) a.2 p⟩,
    fun a => K.part_all a.1 a.2, fun a => ⟨fun p => ?_, fun ⟨r, e⟩ => (K.tPart_isSub _).congr e trivial⟩,
    ⟨fun a => (K.part_compl S a.1).1 a.2, fun P hP hS hT a => (K.part_compl S a.1).2 (K.isSub_incl hP a.1) (fun x => hS ⟨a.1, x⟩) (fun x => hT ⟨a.1, x⟩) a.2⟩,
    fun h1 => ⟨fun h k s => ?_, fun h a => K.part_mono a.1 (fun k _ => h k) a.2⟩⟩
  · -- descend from level `a.1` to the bottom
    obtain ⟨n, x⟩ := a
    induction n with
    | zero => exact ⟨x, K.tower.refl _⟩
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih x.1 p.1
      refine ⟨r, K.tower.trans hr (K.tower.trans (K.tower.symm ((K.incl_hom n).2.2.2.2.2.2 x.1)) ?_)⟩
      exact ((K.incl_hom (n + 1)).1 _ _).2 ⟨(K.iter n).refl _, (K.iter n).symm (p.2.2 rfl)⟩
  · have hk : k < k + 1 := Nat.lt_succ_self k
    exact (K.gen_mem_iff (K.iter_one_ne h1) T k (k + 1) hk).1 (h ⟨k + 1, K.gen k (k + 1)⟩ ((K.gen_mem_iff (K.iter_one_ne h1) S k (k + 1) hk).2 s))

/-- **Level `n` is the part of the first `n` doublings.** -/
theorem level_part (n : Nat) (a : Tower R) : K.TPart (fun k => Nat.blt k n) a ↔ ∃ x : CD R n, K.tower.eqv (incl n x) a := by
  constructor
  · intro p
    cases Nat.le_total a.1 n with
    | inl l =>
      exact ⟨K.seen a n, n, Nat.le_refl _, l, by
        have e : K.seen (incl n (K.seen a n)) n = K.seen a n := K.see_self n _
        rw [e]; exact (K.iter n).refl _⟩
    | inr l =>
      obtain ⟨m, hm⟩ := Nat.le.dest l
      obtain ⟨j, x⟩ := a
      have hm : n + m = j := hm
      subst hm
      induction m with
      | zero => exact ⟨x, K.tower.refl _⟩
      | succ m ih =>
        obtain ⟨y, hy⟩ := ih x.1 p.1 (Nat.le_add_right _ _) rfl
        have f : Nat.blt (n + m) n = false := by
          cases h : Nat.blt (n + m) n with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_succ_le_self _ ∘ fun h' => Nat.le_trans h' (Nat.le_add_right n m))
        refine ⟨y, K.tower.trans hy (K.tower.trans (K.tower.symm ((K.incl_hom (n + m)).2.2.2.2.2.2 x.1)) ?_)⟩
        exact ((K.incl_hom (n + m + 1)).1 _ _).2 ⟨(K.iter _).refl _, (K.iter _).symm (p.2.2 f)⟩
  · intro ⟨x, e⟩
    exact (K.tPart_isSub _).congr e (K.part_mono n (fun k hk _ => Nat.ble_eq_true_of_le hk) x (K.part_all n x))

/-! ## The tower inside itself -/

/-- One step of the copy: take the doubling or skip it. -/
def thinStep (L : StarRing (CD R n)) {m : Nat} (f : CD R m → CD R n) : (b : Bool) → CD R (cond b (m + 1) m) → CD R n × CD R n
  | true, x => (f x.1, f x.2)
  | false, x => (f x, L.zero)

/-- The level that counts the choices of `S` below `n`, copied onto the part of `S` in level `n`. -/
def thin (S : Nat → Bool) : (n : Nat) → CD R (chosen S n) → CD R n
  | 0 => fun x => x
  | n + 1 => thinStep (K.iter n) (thin S n) (S n)

/-- What makes `f` a copy of level `m` onto the part `P` of level `n`. -/
structure IsCopy (m n : Nat) (P : CD R n → Prop) (f : CD R m → CD R n) : Prop where
  eqv_iff : ∀ x y, (K.iter m).eqv x y ↔ (K.iter n).eqv (f x) (f y)
  one : (K.iter n).eqv (f (K.iter m).one) (K.iter n).one
  zero : (K.iter n).eqv (f (K.iter m).zero) (K.iter n).zero
  add : ∀ x y, (K.iter n).eqv (f ((K.iter m).add x y)) ((K.iter n).add (f x) (f y))
  mul : ∀ x y, (K.iter n).eqv (f ((K.iter m).mul x y)) ((K.iter n).mul (f x) (f y))
  neg : ∀ x, (K.iter n).eqv (f ((K.iter m).neg x)) ((K.iter n).neg (f x))
  conj : ∀ x, (K.iter n).eqv (f ((K.iter m).conj x)) ((K.iter n).conj (f x))
  image : ∀ y, P y ↔ ∃ x, (K.iter n).eqv (f x) y

theorem thin_isCopy (S : Nat → Bool) : (n : Nat) → K.IsCopy (chosen S n) n (K.Part S n) (K.thin S n)
  | 0 => ⟨fun _ _ => Iff.rfl, K.refl _, K.refl _, fun _ _ => K.refl _, fun _ _ => K.refl _, fun _ => K.refl _, fun _ => K.refl _,
      fun y => ⟨fun _ => ⟨y, K.refl _⟩, fun _ => trivial⟩⟩
  | n + 1 => by
    have h := thin_isCopy S n
    let L := K.iter n
    have key : ∀ b : Bool, K.IsCopy (cond b (chosen S n + 1) (chosen S n)) (n + 1)
        (fun x => K.Part S n x.1 ∧ K.Part S n x.2 ∧ (b = false → L.eqv x.2 L.zero)) (thinStep L (K.thin S n) b) := by
      intro b
      cases b with
      | true =>
        exact ⟨fun x y => ⟨fun e => ⟨(h.eqv_iff _ _).1 e.1, (h.eqv_iff _ _).1 e.2⟩, fun e => ⟨(h.eqv_iff _ _).2 e.1, (h.eqv_iff _ _).2 e.2⟩⟩,
          ⟨h.one, h.zero⟩, ⟨h.zero, h.zero⟩, fun x y => ⟨h.add _ _, h.add _ _⟩,
          fun x y => ⟨L.trans (h.add _ _) (L.add_congr (h.mul _ _) (L.trans (h.neg _) (L.neg_congr (L.trans (h.mul _ _) (L.mul_congr (h.conj _) (L.refl _)))))),
            L.trans (h.add _ _) (L.add_congr (h.mul _ _) (L.trans (h.mul _ _) (L.mul_congr (L.refl _) (h.conj _))))⟩,
          fun x => ⟨h.neg _, h.neg _⟩, fun x => ⟨h.conj _, h.neg _⟩,
          fun y => ⟨fun p => let ⟨a, ha⟩ := (h.image y.1).1 p.1; let ⟨c, hc⟩ := (h.image y.2).1 p.2.1; ⟨(a, c), ha, hc⟩,
            fun ⟨x, e⟩ => ⟨(h.image _).2 ⟨x.1, e.1⟩, (h.image _).2 ⟨x.2, e.2⟩, fun f => Bool.noConfusion f⟩⟩⟩
      | false =>
        exact ⟨fun x y => ⟨fun e => L.inl_congr ((h.eqv_iff _ _).1 e), fun e => (h.eqv_iff _ _).2 e.1⟩,
          L.inl_congr h.one, L.inl_congr h.zero,
          fun x y => L.double.trans (L.inl_congr (h.add x y)) (L.double.symm (L.inl_add _ _)),
          fun x y => L.double.trans (L.inl_congr (h.mul x y)) (L.double.symm (L.inl_mul _ _)),
          fun x => L.double.trans (L.inl_congr (h.neg x)) (L.double.symm (L.inl_neg _)),
          fun x => L.double.trans (L.inl_congr (h.conj x)) (L.double.symm (L.inl_conj _)),
          fun y => ⟨fun p => let ⟨a, ha⟩ := (h.image y.1).1 p.1; ⟨a, ha, L.symm (p.2.2 rfl)⟩,
            fun ⟨x, e⟩ => ⟨(h.image _).2 ⟨x, e.1⟩, (K.part_isSub S n).congr e.2 (K.part_isSub S n).zero, fun _ => L.symm e.2⟩⟩⟩
    exact key (S n)

theorem chosen_succ_le (S : Nat → Bool) (n : Nat) : chosen S n ≤ chosen S (n + 1) := by
  show _ ≤ cond (S n) _ _
  cases S n with
  | true => exact Nat.le_succ _
  | false => exact Nat.le_refl _

theorem chosen_mono (S : Nat → Bool) {n k : Nat} (h : n ≤ k) : chosen S n ≤ chosen S k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (chosen_succ_le S _)

/-- The copies of successive levels fit together. -/
theorem thin_succ (S : Nat → Bool) (n m : Nat) (x : CD R m) (hm : m ≤ chosen S n) :
    (K.iter (n + 1)).eqv (K.thin S (n + 1) (K.see m x (chosen S (n + 1)))) ((K.iter n).inl (K.thin S n (K.see m x (chosen S n)))) := by
  have h := K.thin_isCopy S n
  have key : ∀ b : Bool, (K.iter n).double.eqv (thinStep (K.iter n) (K.thin S n) b (K.see m x (cond b (chosen S n + 1) (chosen S n))))
      ((K.iter n).inl (K.thin S n (K.see m x (chosen S n)))) := by
    intro b
    cases b with
    | true =>
      show (K.iter n).double.eqv (K.thin S n (K.see m x (chosen S n + 1)).1, K.thin S n (K.see m x (chosen S n + 1)).2) _
      rw [K.see_succ hm]; exact ⟨(K.iter n).refl _, h.zero⟩
    | false => exact (K.iter n).double.refl _
  exact key (S n)

theorem thin_seen (S : Nat → Bool) {n k : Nat} (hk : n ≤ k) (m : Nat) (x : CD R m) (hm : m ≤ chosen S n) :
    K.tower.eqv (incl k (K.thin S k (K.see m x (chosen S k)))) (incl n (K.thin S n (K.see m x (chosen S n)))) := by
  induction hk with
  | refl => exact K.tower.refl _
  | @step k hk ih =>
    exact K.tower.trans (((K.incl_hom (k + 1)).1 _ _).2 (K.thin_succ S k m x (Nat.le_trans hm (chosen_mono S hk))))
      (K.tower.trans ((K.incl_hom k).2.2.2.2.2.2 _) ih)

/-- When `S` chooses nothing from doubling `n` on, its part lies in level `n`. -/
theorem tPart_finite (S : Nat → Bool) (n : Nat) (hS : ∀ k, n ≤ k → S k = false) (a : Tower R) :
    K.TPart S a ↔ ∃ x : CD R n, K.Part S n x ∧ K.tower.eqv (incl n x) a := by
  constructor
  · intro p
    cases Nat.le_total a.1 n with
    | inl l =>
      exact ⟨K.seen a n, (K.part_see S a.2 l).2 p, n, Nat.le_refl _, l, by
        have e : K.seen (incl n (K.seen a n)) n = K.seen a n := K.see_self n _
        rw [e]; exact (K.iter n).refl _⟩
    | inr l =>
      obtain ⟨m, hm⟩ := Nat.le.dest l
      obtain ⟨j, x⟩ := a
      have hm : n + m = j := hm
      subst hm
      obtain ⟨y, py, e⟩ := (K.part_up S n m (fun k _ => hS (n + k) (Nat.le_add_right _ _)) x).1 p
      refine ⟨y, py, K.tower.trans (K.tower.symm (up_incl m y)) (((K.incl_hom (n + m)).1 _ _).2 e)⟩
  · intro ⟨x, p, e⟩
    exact (K.tPart_isSub S).congr e p
where
  up_incl {n : Nat} : (m : Nat) → (y : CD R n) → K.tower.eqv (incl (n + m) (K.up y m)) (incl n y)
    | 0, _ => K.tower.refl _
    | m + 1, y => K.tower.trans ((K.incl_hom (n + m)).2.2.2.2.2.2 _) (up_incl m y)

/-- **A finite choice gives a copy of a level**: if `S` chooses nothing from doubling `n` on, the part of `S` in the tower is a copy of
the level that counts its choices. -/
theorem tower_finite (S : Nat → Bool) (n : Nat) (hS : ∀ k, n ≤ k → S k = false) :
    ∃ f : CD R (chosen S n) → Tower R, (∀ x y, (K.iter (chosen S n)).eqv x y ↔ K.tower.eqv (f x) (f y)) ∧
      K.tower.eqv (f (K.iter (chosen S n)).one) K.tower.one ∧
      (∀ x y, K.tower.eqv (f ((K.iter (chosen S n)).add x y)) (K.tower.add (f x) (f y))) ∧
      (∀ x y, K.tower.eqv (f ((K.iter (chosen S n)).mul x y)) (K.tower.mul (f x) (f y))) ∧
      (∀ x, K.tower.eqv (f ((K.iter (chosen S n)).neg x)) (K.tower.neg (f x))) ∧
      (∀ x, K.tower.eqv (f ((K.iter (chosen S n)).conj x)) (K.tower.conj (f x))) ∧
      ∀ a, K.TPart S a ↔ ∃ x, K.tower.eqv (f x) a := by
  have h := K.thin_isCopy S n
  obtain ⟨ie, io, ia, im, ig, ic, _⟩ := K.incl_hom n
  let T := K.tower
  refine ⟨fun x => incl n (K.thin S n x), fun x y => (h.eqv_iff x y).trans (ie _ _).symm, T.trans ((ie _ _).2 h.one) io,
    fun x y => T.trans ((ie _ _).2 (h.add x y)) (ia _ _), fun x y => T.trans ((ie _ _).2 (h.mul x y)) (im _ _),
    fun x => T.trans ((ie _ _).2 (h.neg x)) (ig _), fun x => T.trans ((ie _ _).2 (h.conj x)) (ic _), fun a => ?_⟩
  refine (K.tPart_finite S n hS a).trans ⟨fun ⟨y, p, e⟩ => ?_, fun ⟨x, e⟩ => ⟨_, (h.image _).2 ⟨x, (K.iter n).refl _⟩, e⟩⟩
  obtain ⟨x, hx⟩ := (h.image y).1 p
  exact ⟨x, T.trans ((ie _ _).2 hx) e⟩

/-- The unit adjoined by doubling k, in the tower -/
def tunit (k : Nat) : Tower R := incl (k + 1) (K.iter k).ell

/-- `thin` sends the unit of the doubling counted by `chosen S k` to that of `k`. -/
theorem thin_ell (S : Nat → Bool) (k : Nat) (s : S k = true) :
    (K.iter (k + 1)).eqv (K.thin S (k + 1) (K.see (chosen S k + 1) (K.iter (chosen S k)).ell (chosen S (k + 1)))) (K.iter k).ell := by
  have h := K.thin_isCopy S k
  have key : ∀ b : Bool, b = true → (K.iter k).double.eqv
      (thinStep (K.iter k) (K.thin S k) b (K.see (chosen S k + 1) (K.iter (chosen S k)).ell (cond b (chosen S k + 1) (chosen S k)))) (K.iter k).ell := by
    intro b hb; subst hb
    have g : ∀ z : CD R (chosen S k + 1), z = (K.iter (chosen S k)).ell →
        (K.iter k).double.eqv (K.thin S k z.1, K.thin S k z.2) (K.iter k).ell := fun z e => by subst e; exact ⟨h.zero, h.one⟩
    exact g _ (K.see_self (chosen S k + 1) _)
  exact key (S k) s

/-- The copy of the tower onto the part of `S`, computed at the level `N m` where `S` has made at least `m` doublings. -/
def thinMap (S : Nat → Bool) (N : Nat → Nat) (a : Tower R) : Tower R := incl (N a.1) (K.thin S (N a.1) (K.seen a (chosen S (N a.1))))

/-- It can be computed at any level where `S` has made enough doublings. -/
theorem thinMap_at (S : Nat → Bool) (N : Nat → Nat) (hN : ∀ m, m ≤ chosen S (N m)) (a : Tower R) (k : Nat) (hk : a.1 ≤ chosen S k) :
    K.tower.eqv (K.thinMap S N a) (incl k (K.thin S k (K.seen a (chosen S k)))) := by
  cases Nat.le_total (N a.1) k with
  | inl l => exact K.tower.symm (K.thin_seen S l a.1 a.2 (hN a.1))
  | inr l => exact K.thin_seen S l a.1 a.2 hk

/-- It is a faithful homomorphism onto the part of `S`. -/
theorem thinMap_props (S : Nat → Bool) (N : Nat → Nat) (hN : ∀ m, m ≤ chosen S (N m)) :
    (∀ a b, K.tower.eqv a b ↔ K.tower.eqv (K.thinMap S N a) (K.thinMap S N b)) ∧ K.tower.eqv (K.thinMap S N K.tower.one) K.tower.one ∧
      (∀ a b, K.tower.eqv (K.thinMap S N (K.tower.add a b)) (K.tower.add (K.thinMap S N a) (K.thinMap S N b))) ∧
      (∀ a b, K.tower.eqv (K.thinMap S N (K.tower.mul a b)) (K.tower.mul (K.thinMap S N a) (K.thinMap S N b))) ∧
      (∀ a, K.tower.eqv (K.thinMap S N (K.tower.neg a)) (K.tower.neg (K.thinMap S N a))) ∧ (∀ a, K.tower.eqv (K.thinMap S N (K.tower.conj a)) (K.tower.conj (K.thinMap S N a))) ∧
      ∀ b, K.TPart S b ↔ ∃ a, K.tower.eqv (K.thinMap S N a) b := by
  let T := K.tower
  let g : (k : Nat) → Tower R → Tower R := fun k a => incl k (K.thin S k (K.seen a (chosen S k)))
  let f : Tower R → Tower R := fun a => g (N a.1) a
  -- `f a` can be computed at any level where `S` has chosen enough
  have fk : ∀ a k, a.1 ≤ chosen S k → T.eqv (f a) (g k a) := fun a k hk => by
    cases Nat.le_total (N a.1) k with
    | inl l => exact T.symm (K.thin_seen S l a.1 a.2 (hN a.1))
    | inr l => exact K.thin_seen S l a.1 a.2 hk
  have big : ∀ m, ∃ k, m ≤ chosen S k := fun m => ⟨N m, hN m⟩
  have cong : ∀ k (x y : CD R (chosen S k)), (K.iter (chosen S k)).eqv x y → T.eqv (incl k (K.thin S k x)) (incl k (K.thin S k y)) :=
    fun k x y e => ((K.incl_hom k).1 _ _).2 (((K.thin_isCopy S k).eqv_iff x y).1 e)
  refine ⟨fun a b => ?_, ?_, fun a b => ?_, fun a b => ?_, fun a => ?_, fun a => ?_, fun b => ?_⟩
  · obtain ⟨k, hk⟩ := big (a.1 + b.1)
    have ha := le_l hk
    have hb := le_r hk
    constructor
    · intro e
      exact T.trans (fk a k ha) (T.trans (cong k _ _ (K.tEqv_at e ha hb)) (T.symm (fk b k hb)))
    · intro e
      have e' : T.eqv (g k a) (g k b) := T.trans (T.symm (fk a k ha)) (T.trans e (fk b k hb))
      exact ⟨chosen S k, ha, hb, ((K.thin_isCopy S k).eqv_iff _ _).2 (((K.incl_hom k).1 _ _).1 e')⟩
  · refine T.trans (fk T.one 0 (Nat.le_refl 0)) ?_
    have e : g 0 T.one = T.one := congrArg (incl 0) (K.see_self 0 K.one)
    rw [e]; exact T.refl _
  · obtain ⟨k, hk⟩ := big (a.1 + b.1)
    refine T.trans (fk (T.add a b) k hk) (T.trans (cong k _ _ (K.seen_add a b hk)) ?_)
    refine T.trans (((K.incl_hom k).1 _ _).2 ((K.thin_isCopy S k).add _ _)) (T.trans ((K.incl_hom k).2.2.1 _ _) ?_)
    exact T.symm (T.add_congr (fk a k (le_l hk)) (fk b k (le_r hk)))
  · obtain ⟨k, hk⟩ := big (a.1 + b.1)
    refine T.trans (fk (T.mul a b) k hk) (T.trans (cong k _ _ (K.seen_mul a b hk)) ?_)
    refine T.trans (((K.incl_hom k).1 _ _).2 ((K.thin_isCopy S k).mul _ _)) (T.trans ((K.incl_hom k).2.2.2.1 _ _) ?_)
    exact T.symm (T.mul_congr (fk a k (le_l hk)) (fk b k (le_r hk)))
  · obtain ⟨k, hk⟩ := big a.1
    refine T.trans (fk (T.neg a) k hk) (T.trans (cong k _ _ (K.seen_neg a hk)) ?_)
    exact T.trans (((K.incl_hom k).1 _ _).2 ((K.thin_isCopy S k).neg _)) (T.symm (T.neg_congr (fk a k hk)))
  · obtain ⟨k, hk⟩ := big a.1
    refine T.trans (fk (T.conj a) k hk) (T.trans (cong k _ _ (K.seen_conj a hk)) ?_)
    exact T.trans (((K.incl_hom k).1 _ _).2 ((K.thin_isCopy S k).conj _)) (T.symm (T.conj_congr (fk a k hk)))
  · constructor
    · intro p
      obtain ⟨x, hx⟩ := ((K.thin_isCopy S b.1).image b.2).1 p
      refine ⟨incl (chosen S b.1) x, T.trans (fk _ b.1 (Nat.le_refl _)) ?_⟩
      have e : K.seen (incl (chosen S b.1) x) (chosen S b.1) = x := K.see_self _ _
      show T.eqv (incl b.1 (K.thin S b.1 (K.seen (incl (chosen S b.1) x) (chosen S b.1)))) b
      rw [e]; exact ((K.incl_hom b.1).1 _ _).2 hx
    · intro ⟨a, e⟩
      exact (K.tPart_isSub S).congr e (((K.thin_isCopy S (N a.1)).image _).2 ⟨_, (K.iter _).refl _⟩)


theorem chosen_at (S : Nat → Bool) (k : Nat) (s : S k = true) : chosen S (k + 1) = chosen S k + 1 := by
  show cond (S k) _ _ = _; rw [s]; rfl

/-- **The `m`-th unit goes to the unit of the `m`-th doubling that `S` makes.** -/
theorem thinMap_unit (S : Nat → Bool) (N : Nat → Nat) (hN : ∀ m, m ≤ chosen S (N m)) (k : Nat) (s : S k = true) :
    K.tower.eqv (K.thinMap S N (K.tunit (chosen S k))) (K.tunit k) :=
  K.tower.trans (K.thinMap_at S N hN _ (k + 1) (Nat.le_of_eq (chosen_at S k s).symm)) (((K.incl_hom (k + 1)).1 _ _).2 (K.thin_ell S k s))

/-- The starting ring stays where it is. -/
theorem thinMap_base (S : Nat → Bool) (N : Nat → Nat) (hN : ∀ m, m ≤ chosen S (N m)) (r : R) :
    K.tower.eqv (K.thinMap S N (incl 0 r)) (incl 0 r) := by
  refine K.tower.trans (K.thinMap_at S N hN _ 0 (Nat.le_refl 0)) ?_
  have e : K.seen (incl 0 r) (chosen S 0) = r := K.see_self 0 r
  show K.tower.eqv (incl 0 (K.seen (incl 0 r) (chosen S 0))) _
  rw [e]; exact K.tower.refl _

/-- The level where `S` has made `m` doublings, found by search (`natSearch`, 42). -/
theorem bound_exists (S : Nat → Bool) (h : ∀ m, ∃ k, m ≤ chosen S k) : ∃ N : Nat → Nat, ∀ m, m ≤ chosen S (N m) :=
  ⟨fun m => (natSearch _ (fun k => Nat.decLe m (chosen S k)) (h m)).1, fun m => (natSearch _ (fun k => Nat.decLe m (chosen S k)) (h m)).2⟩

/-- A choice that never stops makes any number of doublings. -/
theorem endless_chosen (S : Nat → Bool) (h : ∀ n, ∃ k, n ≤ k ∧ S k = true) : ∀ m, ∃ k, m ≤ chosen S k
  | 0 => ⟨0, Nat.le_refl _⟩
  | m + 1 => let ⟨n, hn⟩ := endless_chosen S h m; let ⟨k, hk, s⟩ := h n
    ⟨k + 1, by rw [chosen_at S k s]; exact Nat.succ_le_succ (Nat.le_trans hn (chosen_mono S hk))⟩

/-- **The unending tower recurs in itself**: if `S` never stops making doublings, its part is a copy of the whole tower, by a map that keeps
the starting ring and sends the unit of the `m`-th doubling to that of the `m`-th doubling `S` makes. -/
theorem tower_in_itself (S : Nat → Bool) (h : ∀ n, ∃ k, n ≤ k ∧ S k = true) :
    ∃ f : Tower R → Tower R, IsHom K.tower K.tower f ∧ (∀ a b, K.tower.eqv (f a) (f b) → K.tower.eqv a b) ∧
      (∀ b, K.TPart S b ↔ ∃ a, K.tower.eqv (f a) b) ∧ (∀ r : R, K.tower.eqv (f (incl 0 r)) (incl 0 r)) ∧
      ∀ k, S k = true → K.tower.eqv (f (K.tunit (chosen S k))) (K.tunit k) := by
  obtain ⟨N, hN⟩ := bound_exists S (endless_chosen S h)
  obtain ⟨e, o, a, m, g, c, i⟩ := K.thinMap_props S N hN
  exact ⟨K.thinMap S N, ⟨fun x y => (e x y).1, o, a, m, g, c⟩, fun x y => (e x y).2, i, K.thinMap_base S N hN, K.thinMap_unit S N hN⟩

/-- When `1 ≠ 0` the part is the whole tower only if `S` makes every doubling: it misses the unit of each doubling it skips. -/
theorem part_total_iff (h1 : ¬ K.eqv K.one K.zero) (S : Nat → Bool) : (∀ a, K.TPart S a) ↔ ∀ k, S k = true :=
  ⟨fun h k => ((K.tower_lattice (fun _ => true) S).2.2.2.2.2 h1).1 (fun a _ => h a) k rfl,
   fun h a => ((K.tower_lattice (fun _ => true) S).2.2.2.2.2 h1).2 (fun k _ => h k) a ((K.tower_lattice S S).2.2.1 a)⟩
theorem part_misses (h1 : ¬ K.eqv K.one K.zero) (S : Nat → Bool) (k : Nat) (s : S k = false) : ¬ K.TPart S (K.tunit k) :=
  fun p => K.iter_one_ne h1 k (p.2.2 s)

end StarRing

namespace Real
open NumberTheory.Real StarRing

/-- **The unending tower over the reals**: neither commutative nor associative, with zero divisors, although `1 ≠ 0`. -/
theorem tower_facts : ¬ star.tower.eqv star.tower.one star.tower.zero ∧ ¬ star.tower.Comm ∧ ¬ star.tower.Assoc ∧
    ∃ a b, star.tower.eqv (star.tower.mul a b) star.tower.zero ∧ ¬ star.tower.eqv a star.tower.zero ∧ ¬ star.tower.eqv b star.tower.zero := by
  have z : ∀ n, star.tower.eqv (incl n (cd n).zero) star.tower.zero := fun n => by
    induction n with
    | zero => exact star.tower.refl _
    | succ n ih => exact star.tower.trans ((star.incl_hom n).2.2.2.2.2.2 (cd n).zero) ih
  refine ⟨fun h => cd_one_not_eqv_zero 0 (((star.incl_hom 0).1 _ _).1 h), fun h => cd_not_comm 0 fun a b => ?_, fun h => cd_not_assoc 0 fun a b c => ?_, ?_⟩
  · have i := star.incl_hom 2
    exact (i.1 _ _).1 (star.tower.trans (i.2.2.2.1 a b) (star.tower.trans (h _ _) (star.tower.symm (i.2.2.2.1 b a))))
  · have i := star.incl_hom 3
    refine (i.1 _ _).1 (star.tower.trans (i.2.2.2.1 _ c) (star.tower.trans (star.tower.mul_congr (i.2.2.2.1 a b) (star.tower.refl _)) (star.tower.trans (h _ _ _) ?_)))
    exact star.tower.symm (star.tower.trans (i.2.2.2.1 a _) (star.tower.mul_congr (star.tower.refl _) (i.2.2.2.1 b c)))
  · obtain ⟨e, hx, hy⟩ := sed_zero_divisor
    have i := star.incl_hom 4
    have nz : ∀ {x : CD Real 4}, Pos (nsq 4 x) → ¬ star.tower.eqv (incl 4 x) star.tower.zero := fun hp h =>
      not_pos_zero (pos_congr (eqv_trans (nsq_congr 4 ((i.1 _ _).1 (star.tower.trans h (star.tower.symm (z 4))))) (nsq_zero 4)) hp)
    exact ⟨incl 4 _, incl 4 _, star.tower.trans (star.tower.symm (i.2.2.2.1 _ _)) (star.tower.trans ((i.1 _ _).2 e) (z 4)), nz hx, nz hy⟩
end Real

end Geometry
