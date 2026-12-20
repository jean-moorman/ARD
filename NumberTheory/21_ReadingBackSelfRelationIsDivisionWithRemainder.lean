import NumberTheory.«20_TheRatiosOfTheCoversOfSelfRelationAreTheFractionals»

/-!
# 21 — Reading back self-relation is division with remainder

* **Division, computed.** `divModAux b hb a` returns `(q, r)` with `a = b * q + r` and `r < b`,
  built by recursion on `a`: each step adjoins one to the remainder, and when the remainder
  reaches `b` it is carried into the quotient (`divModAux`, `div_mod_exists`).
* **Uniqueness.** The quotient and remainder are unique (`div_mod_unique`).
* **Reading back.** Every cover is a whole number of readings by `Seg b` and a remainder cover
  smaller than `b`: `Seg a ≅ (Seg b × Seg q) ⊕ Seg r` (`segDivIso`, `cover_division`), and the
  decomposition is unique (`cover_division_unique`). Division is the inverse of reading.
* **Divisibility** is having remainder zero, hence decidable (`divides_iff_rem_zero`,
  `decDivides`), and is closed under the operations Euclid's lemma needs (`divides_add`,
  `divides_mul_right`, `divides_of_add_left`).

Core's `div`/`mod` lemmas carry axioms (some `Classical.choice`), so none is used. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-- `d` divides `n`. -/
def Divides (d n : Nat) : Prop := ∃ c, n = d * c

/-- `Divides d n` unfolds to its defining statement. -/
theorem divides_def (d n : Nat) : Divides d n = ∃ c, n = d * c := rfl

/-! ## Division with remainder, computed -/

/-- Quotient and remainder of `a` by `b > 0`. -/
def divModAux (b : Nat) (hb : 0 < b) :
    (a : Nat) → {qr : Nat × Nat // a = b * qr.1 + qr.2 ∧ qr.2 < b}
  | 0 => ⟨(0, 0), rfl, hb⟩
  | a + 1 =>
    match divModAux b hb a with
    | ⟨(q, r), e, hr⟩ =>
      if h : r + 1 < b then
        ⟨(q, r + 1), (congrArg (· + 1) e).trans (Nat.add_assoc _ _ _), h⟩
      else
        have hrb : r + 1 = b := (Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr)).resolve_left h
        ⟨(q + 1, 0), (congrArg (· + 1) e).trans
          ((Nat.add_assoc _ _ _).trans (congrArg (b * q + ·) hrb)), hb⟩

/-- Division with remainder exists. -/
theorem div_mod_exists (a : Nat) {b : Nat} (hb : 0 < b) : ∃ q r, a = b * q + r ∧ r < b :=
  match divModAux b hb a with
  | ⟨(q, r), e, hr⟩ => ⟨q, r, e, hr⟩

theorem lt_mul_succ {b q r : Nat} (hr : r < b) : b * q + r < b * (q + 1) :=
  Nat.add_lt_add_left hr (b * q)

/-- Quotient and remainder are unique. -/
theorem div_mod_unique {b q r q' r' : Nat} (h : b * q + r = b * q' + r') (hr : r < b)
    (hr' : r' < b) : q = q' ∧ r = r' := by
  have hq : q = q' := by
    rcases Nat.lt_trichotomy q q' with hlt | heq | hgt
    · exact absurd h (Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_mul_succ hr)
        (Nat.le_trans (Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt)) (Nat.le_add_right _ _))))
    · exact heq
    · exact absurd h.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_mul_succ hr')
        (Nat.le_trans (Nat.mul_le_mul_left b (Nat.succ_le_of_lt hgt)) (Nat.le_add_right _ _))))
  subst hq
  exact ⟨rfl, add_left_cancel' _ _ _ h⟩

/-! ## Reading back -/

/-- A cover of size `b * q + r` is `q` readings by `Seg b` and a remainder `Seg r`. -/
def segDivIso (b q r : Nat) : Iso (Seg (b * q + r)) (Seg b × Seg q ⊕ Seg r) :=
  (segAddIso (b * q) r).trans (Iso.sumCongr (segMulIso b q) (Iso.refl _))

/-- Every cover is whole readings by `Seg b` and a remainder cover smaller than `b`. -/
theorem cover_division (a : Nat) {b : Nat} (hb : 0 < b) :
    ∃ q r, r < b ∧ Nonempty (Iso (Seg a) (Seg b × Seg q ⊕ Seg r)) :=
  let ⟨q, r, e, hr⟩ := div_mod_exists a hb
  ⟨q, r, hr, by rw [e]; exact ⟨segDivIso b q r⟩⟩

/-- The reading back is unique. -/
theorem cover_division_unique {a b q r q' r' : Nat} (hr : r < b) (hr' : r' < b)
    (h : Nonempty (Iso (Seg a) (Seg b × Seg q ⊕ Seg r)))
    (h' : Nonempty (Iso (Seg a) (Seg b × Seg q' ⊕ Seg r'))) : q = q' ∧ r = r' :=
  h.elim fun i => h'.elim fun j =>
    div_mod_unique ((nonempty_iso_seg_iff _ _).1
      ⟨(segDivIso b q r).trans (i.symm.trans (j.trans (segDivIso b q' r').symm))⟩) hr hr'

/-! ## Divisibility -/

/-- For `b > 0`, `b` divides `a` iff the remainder is zero. -/
theorem divides_iff_rem_zero (a : Nat) {b : Nat} (hb : 0 < b) :
    Divides b a ↔ (divModAux b hb a).val.2 = 0 :=
  match divModAux b hb a with
  | ⟨(q, r), e, hr⟩ =>
    ⟨fun ⟨c, hc⟩ => ((div_mod_unique (hc.symm.trans e : b * c + 0 = b * q + r) hb hr).2).symm,
     fun h0 => ⟨q, e.trans (congrArg (b * q + ·) h0)⟩⟩

theorem divides_zero_iff (a : Nat) : Divides 0 a ↔ a = 0 :=
  ⟨fun ⟨c, hc⟩ => hc.trans (Nat.zero_mul c), fun h => ⟨0, h⟩⟩

/-- Divisibility is decidable. -/
def decDivides : (b a : Nat) → Decidable (Divides b a)
  | 0, a => decidable_of_iff (a = 0) (divides_zero_iff a).symm
  | b + 1, a => decidable_of_iff _ (divides_iff_rem_zero a (Nat.zero_lt_succ b)).symm

theorem divides_refl (a : Nat) : Divides a a := ⟨1, (Nat.mul_one a).symm⟩

theorem divides_trans {a b c : Nat} : Divides a b → Divides b c → Divides a c :=
  fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, hy.trans ((congrArg (· * y) hx).trans (mul_assoc' a x y))⟩

theorem divides_mul_right {d x : Nat} (k : Nat) (h : Divides d x) : Divides d (x * k) :=
  let ⟨c, hc⟩ := h
  ⟨c * k, (congrArg (· * k) hc).trans (mul_assoc' d c k)⟩

theorem divides_add {d x y : Nat} (hx : Divides d x) (hy : Divides d y) : Divides d (x + y) :=
  let ⟨m, hm⟩ := hx
  let ⟨n, hn⟩ := hy
  ⟨m + n, (congrArg (· + y) hm).trans ((congrArg (d * m + ·) hn).trans (Nat.mul_add d m n).symm)⟩

/-- If `d` divides `x` and `x + y`, it divides `y`. -/
theorem divides_of_add_left {d x y : Nat} (hx : Divides d x) (hxy : Divides d (x + y)) :
    Divides d y := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hxy
  cases Nat.eq_zero_or_pos d with
  | inl hd =>
    subst hd
    have hx0 : x = 0 := hm.trans (Nat.zero_mul m)
    subst hx0
    exact ⟨0, (Nat.zero_add y).symm.trans (hn.trans (Nat.zero_mul n))⟩
  | inr hd =>
    have hmn : m ≤ n := (Nat.lt_or_ge n m).elim
      (fun hlt => absurd (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl d) hlt hd)
        (Nat.le_trans (Nat.le_of_eq hm.symm) (Nat.le_trans (Nat.le_add_right x y)
          (Nat.le_of_eq hn)))) (Nat.lt_irrefl _))
      id
    obtain ⟨k, hk⟩ := Nat.le.dest hmn
    refine ⟨k, add_left_cancel' (d * m) _ _ ?_⟩
    rw [← hm, hn, ← hk, Nat.mul_add, ← hm]

end NumberTheory
