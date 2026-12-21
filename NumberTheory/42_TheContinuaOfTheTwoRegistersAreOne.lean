import NumberTheory.«41_TheLimitsOfScaleAddressingAreScaleAddressing»

/-!
# 42 — The continua of the two registers are one

(Title proposed, to be approved by the author.)

Stage 3 of the isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`: the logarithm, and the two maps packaged. No
axioms.

* **Decisions as data.** An unbounded search over the naturals for a computed decision, whose
  termination is proved from an existence statement (`natSearch`), by recursion on accessibility.
  With it, positivity yields its witnesses as data (`Real.posIdx`, `Real.posBound`), and
  approximate splitting is a computed choice (`Real.split`: `PSum`, not `∨`).
* **Cuts and the order.** `q` lies below a real exactly when `q < x`, above exactly when `x < q`
  (`Real.below_iff_lt`, `Real.above_iff_lt`); between two reals lies a rational
  (`Real.exists_ofRat_between`); reals with the same rationals below them are equal
  (`Real.eqv_of_lt_iff`).
* **More on scale addressing** `E` (base `b > 1`): the Lipschitz steps
  `E(x + 1/2ᵐ) − E(x) ≤ C/2ᵐ` and `E(x) − E(x − 1/2ᵐ) ≤ C/2ᵐ` with a computed natural `C`
  (`Real.expR_add_dyadic_sub_le`, `Real.expR_sub_sub_dyadic_le`); reflection
  `E(x) < E(y) ⇒ x < y` (`Real.lt_of_expR_lt`, by approximate splitting as data); monotonicity
  (`Real.expR_le`); Bernoulli's growth `bᴴ ≥ 1 + Hδ` (`Real.one_add_le_pow`).
* **The logarithm is a decided cut** (module 34): `q` is lower when `E(q) < y`, upper when
  `y < E(q)` (`Real.logCut`); rational points below and above are computed from bounds found by
  search (`Real.logLo`, `Real.logHi`), and locatedness is decided by approximate splitting
  (`Real.logDCut`). `Real.logR y hy` is its real; `q < log y` exactly when `E(q) < y`
  (`Real.lt_logR_iff`, `Real.logR_lt_iff`).
* **Round trips:** `E(log y) = y` (`Real.expR_logR`) and `log(E x) = x` (`Real.logR_expR`); the
  logarithm respects equality and turns products into sums (`Real.logR_congr`, `Real.logR_mul`),
  and geometric means into arithmetic means (`Real.mid_logR`).
* **The isomorphism** `(ℝ, +) ≅ (ℝ>0, ×)` for every base `b > 1` (`Real.scale_iso`), with
  `ℝ>0 = {y // Pos y}` (`PosReal`); for the normalization `φ²` (`Real.one_lt_phi_sq`) it agrees
  with module 37 at the tower's points (`Real.scale_iso_phi_sq`).
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Search -/

/-- Search upward from `n` for a point where `P` holds, by recursion on accessibility. -/
def natSearchFrom (P : Nat → Prop) (d : ∀ n, Decidable (P n)) :
    (n : Nat) → Acc (fun a b : Nat => a = b + 1 ∧ ¬ P b) n → {m : Nat // P m} :=
  fun _ acc => Acc.rec (motive := fun _ _ => {m : Nat // P m})
    (fun n _ ih =>
      match d n with
      | isTrue h => ⟨n, h⟩
      | isFalse h => ih (n + 1) ⟨rfl, h⟩) acc

/-- The search from `n` terminates when `P` holds at `n + i`. -/
theorem natSearch_acc (P : Nat → Prop) {k : Nat} (hk : P k) :
    ∀ i n, n + i = k → Acc (fun a b : Nat => a = b + 1 ∧ ¬ P b) n
  | 0, n, e => Acc.intro n fun _ ⟨_, hn⟩ =>
      absurd (Eq.subst (motive := P) ((Nat.add_zero n).symm.trans e).symm hk) hn
  | i + 1, n, e => Acc.intro n fun _ ⟨ea, _⟩ =>
      ea ▸ natSearch_acc P hk i (n + 1) ((Nat.add_assoc n 1 i).trans
        ((congrArg (n + ·) (Nat.add_comm 1 i)).trans e))

/-- An unbounded search for a computed decision, terminating because a witness exists. -/
def natSearch (P : Nat → Prop) (d : ∀ n, Decidable (P n)) (h : ∃ k, P k) : {m : Nat // P m} :=
  natSearchFrom P d 0 (h.elim fun k hk => natSearch_acc P hk k 0 (Nat.zero_add k))

namespace SFrac

/-- The strict order of the rationals is decided. -/
def decLt (p q : SFrac) : Decidable (lt p q) :=
  match decLe q p with
  | isTrue h => isFalse fun hn => hn h
  | isFalse h => isTrue h

/-- Room above `a` below `b`, computed: `a + 1/2ʲ < b` for `j = den (b − a) + 1`. -/
theorem room_spec {a b : SFrac} (h : lt a b) :
    lt (add a (dyadic ((add b (neg a)).den + 1))) b :=
  lt_of_lt_of_le (add_lt_add_left a (dyadic_succ_lt _))
    (le_congr (eqv_refl _) (Ring.eqv_of_check cring (Ring.env cring [a, b])
      (Ring.v 0 + (Ring.v 1 - Ring.v 0)) (Ring.v 1) rfl)
      (add_le_add_left a (dyadic_le (sub_pos_of_lt h))))

end SFrac

namespace Real

open SFrac

/-! ## Positivity as data -/

/-- An index at which a positive real exceeds its tolerance, found by search. -/
def posIdx {x : Real} (h : Pos x) : {n : Nat // lt (dyadic n) (x.seq n)} :=
  natSearch _ (fun _ => SFrac.decLt _ _) h

/-- A dyadic lower bound of a positive real from some index on, as data. -/
def posBound {x : Real} (h : Pos x) :
    {p : Nat × Nat // ∀ m, p.2 ≤ m → le (dyadic p.1) (x.seq m)} :=
  let n := (posIdx h).1
  let j := (SFrac.add (x.seq n) (SFrac.neg (dyadic n))).den + 1
  ⟨(j + 1, n + j + 1), fun m hm =>
    have hj : lt (SFrac.add (dyadic n) (dyadic j)) (x.seq n) := room_spec (posIdx h).2
    have hjm : j + 1 ≤ m := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left j n)) hm
    have hroom : le (SFrac.add (SFrac.add (dyadic n) (dyadic m)) (dyadic (j + 1)))
        (SFrac.add (dyadic n) (dyadic j)) :=
      le_congr (SFrac.eqv_symm (SFrac.add_assoc _ _ _)) (SFrac.eqv_refl _)
        (add_le_add_left _ (le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j)
          (add_le_add (dyadic_anti hjm) (le_refl _))))
    le_of_lt (lt_of_add_lt_add_left (SFrac.add (dyadic n) (dyadic m))
      (lt_of_le_of_lt hroom (lt_of_lt_of_le hj (seq_le_add x n m))))⟩

/-- **Approximate splitting as data**: if `x < y`, then for every `z` a computed choice of
`x < z` or `z < y`. -/
def split {x y : Real} (h : Lt x y) (z : Real) : PSum (Lt x z) (Lt z y) :=
  let j := (posBound h).1.1
  let N := (posBound h).1.2
  let k := N + j + 5
  have hN := (posBound h).2
  have hk : le (dyadic j) (SFrac.add (y.seq k) (SFrac.neg (x.seq k))) :=
    hN (N + j + 4) (Nat.le_trans (Nat.le_add_right N j) (Nat.le_add_right _ _))
  have hxy : le (SFrac.add (x.seq k) (dyadic j)) (y.seq k) := le_add_of_le_sub hk
  have small : lt (SFrac.add (dyadic k) (dyadic k)) (dyadic (j + 1)) :=
    lt_of_le_of_lt (dyadic_add_le_of_le (j := j + 2)
      (Nat.le_trans (Nat.le_add_left (j + 3) N)
        ((Nat.add_assoc N j 3).symm ▸ Nat.add_le_add_left (Nat.le_add_right 3 2) (N + j))))
      (dyadic_succ_lt (j + 1))
  match decLe (z.seq k) (SFrac.add (x.seq k) (dyadic (j + 1))) with
  | isFalse hz =>
    PSum.inl (pos_sub_of_gap (n := k)
      (lt_of_lt_of_le (add_lt_add_left _ small) (le_of_lt hz)))
  | isTrue hz =>
    have e1 : SFrac.Eqv (SFrac.add (SFrac.add (x.seq k) (dyadic (j + 1))) (dyadic (j + 1)))
        (SFrac.add (x.seq k) (dyadic j)) :=
      SFrac.eqv_trans (SFrac.add_assoc _ _ _)
        (SFrac.add_congr (SFrac.eqv_refl _) (dyadic_add_dyadic j))
    have h2 : le (SFrac.add (z.seq k) (dyadic (j + 1))) (y.seq k) :=
      le_trans (add_le_add_right (dyadic (j + 1)) hz)
        (le_congr (SFrac.eqv_symm e1) (SFrac.eqv_refl _) hxy)
    have h3 : lt (SFrac.add (z.seq k) (SFrac.add (dyadic k) (dyadic k)))
        (SFrac.add (z.seq k) (dyadic (j + 1))) := add_lt_add_left (z.seq k) small
    PSum.inr (pos_sub_of_gap (n := k) (lt_of_lt_of_le h3 h2))

/-! ## Cuts and the order -/

/-- A real is at least any of its terms minus the tolerance. -/
theorem seq_sub_le (x : Real) (n : Nat) :
    Le (ofRat (SFrac.add (x.seq n) (SFrac.neg (dyadic n)))) x := fun k =>
  -- x_{k+1} − (x_n − d_n) ≥ −d_{k+1} ≥ −d_k
  have h : le (SFrac.add (x.seq n) (SFrac.neg (dyadic n))) (SFrac.add (x.seq (k + 1)) (dyadic (k + 1))) :=
    le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
        (Ring.env SFrac.cring [dyadic n, dyadic (k + 1), x.seq (k + 1)])
        (((Ring.v 0 + Ring.v 1) + Ring.v 2) - Ring.v 0) (Ring.v 2 + Ring.v 1) rfl)
      (add_le_add_right (SFrac.neg (dyadic n)) (seq_le_add x n (k + 1)))
  le_trans (neg_le_neg (dyadic_anti (Nat.le_succ k))) (SFrac.neg_le_sub_of_le h)

/-- A real is at most any of its terms plus the tolerance. -/
theorem le_seq_add (x : Real) (n : Nat) :
    Le x (ofRat (SFrac.add (x.seq n) (dyadic n))) := fun k =>
  -- (x_n + d_n) − x_{k+1} ≥ −d_{k+1} ≥ −d_k
  have h : le (x.seq (k + 1)) (SFrac.add (SFrac.add (x.seq n) (dyadic n)) (dyadic (k + 1))) :=
    le_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
        (Ring.env SFrac.cring [dyadic (k + 1), dyadic n, x.seq n])
        ((Ring.v 0 + Ring.v 1) + Ring.v 2) ((Ring.v 2 + Ring.v 1) + Ring.v 0) rfl)
      (seq_le_add x (k + 1) n)
  le_trans (neg_le_neg (dyadic_anti (Nat.le_succ k))) (SFrac.neg_le_sub_of_le h)

/-- `q` lies below `x` exactly when `q < x`. -/
theorem below_iff_lt (x : Real) (q : SFrac) : Below x q ↔ Lt (ofRat q) x :=
  ⟨fun ⟨n, hn⟩ =>
    -- q + d_n < x_n: room j with q + d_n + d_j < x_n, and x ≥ x_n − d_n
    let j := (SFrac.add (x.seq n) (SFrac.neg (SFrac.add q (dyadic n)))).den + 1
    have hj : lt (SFrac.add (SFrac.add q (dyadic n)) (dyadic j)) (x.seq n) := room_spec hn
    have h1 : Lt (ofRat q) (ofRat (SFrac.add (x.seq n) (SFrac.neg (dyadic n)))) :=
      (lt_ofRat_iff _ _).2 (lt_of_lt_of_le (lt_add_of_pos q (dyadic_pos j))
        (le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [q, dyadic n, dyadic j])
            (((Ring.v 0 + Ring.v 1) + Ring.v 2) - Ring.v 1) (Ring.v 0 + Ring.v 2) rfl)
          (SFrac.eqv_refl _) (add_le_add_right (SFrac.neg (dyadic n)) (le_of_lt hj))))
    lt_of_lt_of_le' h1 (seq_sub_le x n),
   fun h =>
    -- d_n < (x − q)_n = x_{n+1} − q, so q + d_{n+1} < x_{n+1}
    let n := (posIdx h).1
    have hn : lt (dyadic n) (SFrac.add (x.seq (n + 1)) (SFrac.neg q)) := (posIdx h).2
    ⟨n + 1, lt_of_le_of_lt (add_le_add_left q (dyadic_anti (Nat.le_succ n)))
      (lt_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [q, x.seq (n + 1)]) (Ring.v 0 + (Ring.v 1 - Ring.v 0)) (Ring.v 1) rfl)
        (add_lt_add_left q hn))⟩⟩

/-- `q` lies above `x` exactly when `x < q`. -/
theorem above_iff_lt (x : Real) (q : SFrac) : Above x q ↔ Lt x (ofRat q) :=
  ⟨fun ⟨n, hn⟩ =>
    let j := (SFrac.add q (SFrac.neg (SFrac.add (x.seq n) (dyadic n)))).den + 1
    have hj : lt (SFrac.add (SFrac.add (x.seq n) (dyadic n)) (dyadic j)) q := room_spec hn
    have h1 : Lt (ofRat (SFrac.add (x.seq n) (dyadic n))) (ofRat q) :=
      (lt_ofRat_iff _ _).2 (lt_of_lt_of_le (lt_add_of_pos _ (dyadic_pos j)) (le_of_lt hj))
    lt_of_le_of_lt' (le_seq_add x n) h1,
   fun h =>
    -- d_n < (q − x)_n = q − x_{n+1}, so x_{n+1} + d_{n+1} < q
    let n := (posIdx h).1
    have hn : lt (dyadic n) (SFrac.add q (SFrac.neg (x.seq (n + 1)))) := (posIdx h).2
    ⟨n + 1, lt_of_le_of_lt (add_le_add_left _ (dyadic_anti (Nat.le_succ n)))
      (lt_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [q, x.seq (n + 1)]) (Ring.v 1 + (Ring.v 0 - Ring.v 1)) (Ring.v 0) rfl)
        (add_lt_add_left (x.seq (n + 1)) hn))⟩⟩

/-! ## More on scale addressing -/

section More

variable {b : Real} (hb : Le one b)

/-- `E(x + 1/2ᵐ) = E(x) tₘ`. -/
theorem expR_add_dyadic (x : Real) (m : Nat) :
    Eqv (expR hb (add x (ofRat (dyadic m)))) (mul (expR hb x) (tower b m)) :=
  eqv_trans (expR_add hb x _) (mul_congr (eqv_refl _) (expR_dyadic hb m))

/-- The Lipschitz constant at `x`, a natural: `(bound b)^{M+1}` with `M = bound x + 1`. -/
def lipX (x : Real) : Nat := bound b ^ (expBound x + 1)

include hb in
/-- `E(x)(b − 1) ≤ lipX x`. -/
theorem expR_mul_le_lipX (x : Real) :
    Le (mul (expR hb x) (add b (neg one))) (ofRat (ofNat (lipX (b := b) x))) :=
  le_trans' (le_congr' (Ring.CRing.mul_comm cring _ _) (eqv_refl _)
      (mul_le_mul_of_nonNeg_left (expR_le_pow hb x) hb))
    (lip_bound hb (expBound x))

/-- **The Lipschitz step:** `E(x + 1/2ᵐ) − E(x) ≤ C/2ᵐ` with `C = lipX x`. -/
theorem expR_add_dyadic_sub_le (x : Real) (m : Nat) :
    Le (add (expR hb (add x (ofRat (dyadic m)))) (neg (expR hb x)))
      (ofRat (SFrac.mul (ofNat (lipX (b := b) x)) (dyadic m))) :=
  let E := expR hb x
  let t := tower b m
  -- E t − E = E (t − 1) ≤ E (b − 1) d ≤ C d
  have h1 : Le (mul E (add t (neg one))) (mul E (mul (add b (neg one)) (ofRat (dyadic m)))) :=
    mul_le_mul_of_nonNeg_left (tower_sub_one_le hb m) (nonNeg_of_pos (expR_pos hb x))
  have h2 : Le (mul (mul E (add b (neg one))) (ofRat (dyadic m)))
      (mul (ofRat (ofNat (lipX (b := b) x))) (ofRat (dyadic m))) :=
    le_congr' (Ring.CRing.mul_comm cring _ _) (Ring.CRing.mul_comm cring _ _)
      (mul_le_mul_of_nonNeg_left (expR_mul_le_lipX hb x) (nonNeg_ofRat (dyadic_nonneg m)))
  le_congr'
    (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [E, t]) (Ring.v 0 * (Ring.v 1 - 1))
        (Ring.v 0 * Ring.v 1 - Ring.v 0) rfl)
      (add_congr (eqv_symm (expR_add_dyadic hb x m)) (eqv_refl _)))
    (eqv_symm (ofRat_mul _ _))
    (le_trans' h1 (le_congr' (Ring.eqv_of_check cring
        (Ring.env cring [E, add b (neg one), ofRat (dyadic m)])
        ((Ring.v 0 * Ring.v 1) * Ring.v 2) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) rfl) (eqv_refl _) h2))

/-- **Reflection:** for `b > 1`, `E(x) < E(y)` gives `x < y`. -/
theorem lt_of_expR_lt (hb' : Lt one b) {x y : Real} (h : Lt (expR hb x) (expR hb y)) : Lt x y :=
  let ⟨k, hk⟩ := exists_dyadic_lt_of_pos h
  let C := lipX (b := b) x
  let m := k + C
  -- E(x + d_m) ≤ E(x) + C d_m ≤ E(x) + d_k < E(y)
  have hlip := expR_add_dyadic_sub_le hb x m
  have hC : le (SFrac.mul (ofNat C) (dyadic m)) (dyadic k) := mul_dyadic_le (le_two_pow C) k
  have hfar : Lt (expR hb (add x (ofRat (dyadic m)))) (expR hb y) :=
    -- E(y) − E(x + d) = (E(y) − E(x)) − (E(x + d) − E(x)) > d_k − d_k ≥ 0
    lt_of_le_of_lt' (le_congr' (Ring.eqv_of_check cring
        (Ring.env cring [expR hb (add x (ofRat (dyadic m))), expR hb x])
        ((Ring.v 0 - Ring.v 1) + Ring.v 1) (Ring.v 0) rfl) (eqv_refl _)
        (add_le_add_right' (expR hb x) (le_trans' hlip ((le_ofRat_iff _ _).2 hC))))
      (lt_congr' (Ring.eqv_of_check cring (Ring.env cring [ofRat (dyadic k), expR hb x])
          (Ring.v 0 + Ring.v 1) (Ring.v 0 + Ring.v 1) rfl)
        (Ring.eqv_of_check cring (Ring.env cring [expR hb y, expR hb x])
          ((Ring.v 0 - Ring.v 1) + Ring.v 1) (Ring.v 0) rfl)
        (lt_add_right' (expR hb x) hk |> fun h' => lt_congr' (Ring.CRing.add_comm cring _ _)
          (eqv_refl _) h' |> fun h'' => lt_congr' (Ring.CRing.add_comm cring _ _)
            (eqv_refl _) h''))
  have hgap : Lt (add x (ofRat (dyadic (m + 1)))) (add x (ofRat (dyadic m))) :=
    lt_congr' (Ring.CRing.add_comm cring _ _) (Ring.CRing.add_comm cring _ _)
      (lt_add_right' x ((lt_ofRat_iff _ _).2 (dyadic_succ_lt m)))
  match split hgap y with
  | PSum.inl hl =>
    -- x < x + d_{m+1} < y
    lt_trans' (lt_congr' (Ring.eqv_of_check cring (Ring.env cring [x]) (Ring.v 0 + 0) (Ring.v 0) rfl)
      (eqv_refl _) (lt_congr' (Ring.CRing.add_comm cring _ _) (Ring.CRing.add_comm cring _ _)
        (lt_add_right' x ((lt_ofRat_iff _ _).2 (dyadic_pos (m + 1))))
        |> fun h' => lt_congr' (eqv_refl _) (eqv_refl _) h')) hl
  | PSum.inr hr =>
    (lt_irrefl' (expR hb y) (lt_trans' (expR_lt hb hb' hr) hfar)).elim

/-- For `b > 1`, scale addressing is monotone. -/
theorem expR_le (hb' : Lt one b) {x y : Real} (h : Le x y) : Le (expR hb x) (expR hb y) :=
  le_of_not_lt fun hlt => not_lt_of_le h (lt_of_expR_lt hb hb' hlt)

end More

/-- If `x` is eventually at least `1/2ʲ`, it is at least `1/2ʲ⁺¹`. -/
theorem dyadic_succ_le_of_bound {x : Real} {j N : Nat}
    (h : ∀ m, N ≤ m → le (dyadic j) (x.seq m)) : Le (ofRat (dyadic (j + 1))) x :=
  let m := N + j + 1
  -- x ≥ x_m − d_m ≥ d_j − d_{j+1} = d_{j+1}
  le_trans' ((le_ofRat_iff _ _).2 (le_congr (SFrac.eqv_refl _) (SFrac.eqv_refl _)
    (le_trans (le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dyadic (j + 1)])
        ((Ring.v 0 + Ring.v 0) - Ring.v 0) (Ring.v 0) rfl) (SFrac.eqv_refl _)
        (add_le_add (le_congr (SFrac.eqv_symm (dyadic_add_dyadic j)) (SFrac.eqv_refl _)
          (h m (Nat.le_trans (Nat.le_add_right N j) (Nat.le_succ _))))
          (neg_le_neg (dyadic_anti (Nat.succ_le_succ (Nat.le_add_left j N))))))
      (le_refl _))))
    (seq_sub_le x m)

/-! ## The logarithm -/

/-- `u − a ≤ c` gives `u ≤ a + c`. -/
theorem le_add_of_sub_le' {u a c : Real} (h : Le (add u (neg a)) c) : Le u (add a c) :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [u, a, c]) (Ring.v 2 - (Ring.v 0 - Ring.v 1))
    ((Ring.v 1 + Ring.v 2) - Ring.v 0) rfl) h

/-- `c < y − a` gives `a + c < y`. -/
theorem add_lt_of_lt_sub' {y a c : Real} (h : Lt c (add y (neg a))) : Lt (add a c) y :=
  pos_congr (Ring.eqv_of_check cring (Ring.env cring [y, a, c]) ((Ring.v 0 - Ring.v 1) - Ring.v 2)
    (Ring.v 0 - (Ring.v 1 + Ring.v 2)) rfl) h

/-- `c < a − y` gives `y < a − c`. -/
theorem lt_sub_of_lt_sub' {y a c : Real} (h : Lt c (add a (neg y))) : Lt y (add a (neg c)) :=
  pos_congr (Ring.eqv_of_check cring (Ring.env cring [y, a, c]) ((Ring.v 1 - Ring.v 0) - Ring.v 2)
    ((Ring.v 1 - Ring.v 2) - Ring.v 0) rfl) h

/-- Bernoulli's growth: for `b ≥ 1 + δ` with `δ ≥ 0`, `bᴴ ≥ 1 + H δ`. -/
theorem one_add_le_pow {b δ : Real} (hδ : NonNeg δ) (hb : Le (add one δ) b) :
    ∀ H, Le (add one (mul (natR H) δ)) (pow b H)
  | 0 => le_of_eqv (eqv_trans (add_congr (eqv_refl _) (eqv_trans (mul_congr natR_zero (eqv_refl _))
      (Ring.CRing.zero_mul cring δ))) (add_zero one))
  | H + 1 =>
    let A := add one (mul (natR H) δ)
    have hA : NonNeg A := nonNeg_add nonNeg_one (nonNeg_mul (natR_nonneg H) hδ)
    have hb0 : NonNeg b := nonNeg_of_le (nonNeg_add nonNeg_one hδ) hb
    -- bᴴ⁺¹ = bᴴ b ≥ A b ≥ A (1 + δ) = 1 + (H + 1) δ + H δ²
    have h1 : Le (mul A b) (mul (pow b H) b) :=
      le_congr' (Ring.CRing.mul_comm cring b A) (Ring.CRing.mul_comm cring b _)
        (mul_le_mul_of_nonNeg_left (one_add_le_pow hδ hb H) hb0)
    have h2 : Le (mul A (add one δ)) (mul A b) := mul_le_mul_of_nonNeg_left hb hA
    let X := add one (mul (add (natR H) one) δ)
    let Y := mul (natR H) (mul δ δ)
    have hXY : Le X (add X Y) :=
      le_congr' (add_zero X) (eqv_refl _)
        (add_le_add' (le_refl' X) ((le_zero_iff_nonNeg Y).2
          (nonNeg_mul (natR_nonneg H) (nonNeg_mul_self δ))))
    have h3 : Le (add one (mul (natR (H + 1)) δ)) (mul A (add one δ)) :=
      le_congr' (add_congr (eqv_refl one) (mul_congr (eqv_symm (natR_succ H)) (eqv_refl δ)))
        (Ring.eqv_of_check cring (Ring.env cring [natR H, δ])
          ((1 + (Ring.v 0 + 1) * Ring.v 1) + Ring.v 0 * (Ring.v 1 * Ring.v 1))
          ((1 + Ring.v 0 * Ring.v 1) * (1 + Ring.v 1)) rfl)
        hXY
    le_trans' h3 (le_trans' h2 h1)

/-- If `e X = 1` and `d T = 1`, then `(e d)(X − T) = d − e`. -/
theorem mul_sub_eqv_of_inv {e d X T : Real} (he : Eqv (mul e X) one) (hdT : Eqv (mul d T) one) :
    Eqv (mul (mul e d) (add X (neg T))) (add d (neg e)) :=
  eqv_trans (Ring.eqv_of_check cring (Ring.env cring [e, d, X, T])
      ((Ring.v 0 * Ring.v 1) * (Ring.v 2 - Ring.v 3))
      (Ring.v 1 * (Ring.v 0 * Ring.v 2) - Ring.v 0 * (Ring.v 1 * Ring.v 3)) rfl)
    (eqv_trans (add_congr (mul_congr (eqv_refl d) he) (neg_congr (mul_congr (eqv_refl e) hdT)))
      (Ring.eqv_of_check cring (Ring.env cring [e, d]) (Ring.v 1 * 1 - Ring.v 0 * 1)
        (Ring.v 1 - Ring.v 0) rfl))

/-- If `Ex = Er t`, then `Ex − Er = Er (t − 1)`. -/
theorem sub_eqv_mul_sub_one {Ex Er t : Real} (h : Eqv Ex (mul Er t)) :
    Eqv (add Ex (neg Er)) (mul Er (add t (neg one))) :=
  eqv_trans (add_congr h (eqv_refl _))
    (Ring.eqv_of_check cring (Ring.env cring [Er, t]) (Ring.v 0 * Ring.v 1 - Ring.v 0)
      (Ring.v 0 * (Ring.v 1 - 1)) rfl)

/-- `u − a ≤ c` gives `u − c ≤ a`. -/
theorem sub_le_of_sub_le' {u a c : Real} (h : Le (add u (neg a)) c) : Le (add u (neg c)) a :=
  nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [u, a, c]) (Ring.v 2 - (Ring.v 0 - Ring.v 1))
    (Ring.v 1 - (Ring.v 0 - Ring.v 2)) rfl) h

section Log

variable {b : Real} (hb : Le one b) (hb' : Lt one b)

/-- `E(H) = bᴴ` for a natural `H`. -/
theorem expR_ofNat (H : Nat) : Eqv (expR hb (ofRat (ofNat H))) (pow b H) :=
  have e : SFrac.Eqv (ofNat H) (dyad (zofNat H) 0) :=
    SFrac.eqv_symm (SFrac.eqv_trans (dyad_eqv_mul (zofNat H) 0)
      (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _)
        (show SFrac.Eqv (dyadic 0) SFrac.one from rfl)) (SFrac.mul_one _)))
  eqv_trans (expR_congr hb ((ofRat_eqv_iff _ _).2 e))
    (eqv_trans (expR_dyad hb (zofNat H) 0) (dexp_ofNat hb H 0))

/-- `E(−x) E(x) = 1`. -/
theorem expR_neg_mul (x : Real) : Eqv (mul (expR hb (neg x)) (expR hb x)) one :=
  eqv_trans (eqv_symm (expR_add hb (neg x) x))
    (eqv_trans (expR_congr hb (Ring.eqv_of_check cring (Ring.env cring [x]) (-Ring.v 0 + Ring.v 0)
      0 rfl)) (expR_zero hb))

/-- The index of a dyadic below `b − 1`, found by search. -/
def baseIdx : Nat := (posBound hb').1.1 + 1

include hb' in
/-- `b ≥ 1 + 1/2ᴶ` for `J = baseIdx`. -/
theorem one_add_le_base : Le (add one (ofRat (dyadic (baseIdx hb')))) b :=
  le_congr' (Ring.CRing.add_comm cring _ _)
    (Ring.eqv_of_check cring (Ring.env cring [b]) ((Ring.v 0 - 1) + 1) (Ring.v 0) rfl)
    (add_le_add_right' one (dyadic_succ_le_of_bound (posBound hb').2))

/-- `(A 2ʲ) / 2ʲ = A`. -/
theorem natR_mul_two_pow_dyadic (A j : Nat) :
    Eqv (mul (natR (A * 2 ^ j)) (ofRat (dyadic j))) (natR A) :=
  eqv_trans (eqv_symm (ofRat_mul _ _)) ((ofRat_eqv_iff _ _).2
    (SFrac.eqv_trans (SFrac.mul_congr (SFrac.ofNat_mul A (2 ^ j)) (SFrac.eqv_refl _))
      (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [ofNat A, ofNat (2 ^ j), dyadic j])
          ((Ring.v 0 * Ring.v 1) * Ring.v 2) (Ring.v 0 * (Ring.v 2 * Ring.v 1)) rfl)
        (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _) (dyadic_mul_two_pow j))
          (SFrac.mul_one _)))))

/-- A rational upper point for the logarithm of `y`. -/
def logHi (y : Real) : SFrac := ofNat ((bound y + 1) * 2 ^ baseIdx hb')

/-- `y < E(logHi y)`. -/
theorem lt_expR_logHi (y : Real) : Lt y (expR hb (ofRat (logHi hb' y))) :=
  let J := baseIdx hb'
  let H := (bound y + 1) * 2 ^ J
  let N1 := natR (bound y + 1)
  have bern := one_add_le_pow (nonNeg_ofRat (dyadic_nonneg J)) (one_add_le_base hb') H
  have hN : Le y N1 :=
    le_trans' (le_natR_bound y) ((le_ofRat_iff _ _).2 (DecidedCut.ofNat_le (Nat.le_succ _)))
  have h1 : Lt y (add one N1) :=
    pos_congr (Ring.eqv_of_check cring (Ring.env cring [y, N1]) (1 + (Ring.v 1 - Ring.v 0))
      ((1 + Ring.v 1) - Ring.v 0) rfl) (pos_add_nonneg pos_one hN)
  lt_of_lt_of_le' h1 (le_congr' (add_congr (eqv_refl one) (natR_mul_two_pow_dyadic _ J))
    (eqv_symm (expR_ofNat hb H)) bern)

/-- The index of a dyadic below `y`, found by search. -/
def posIdxOf {y : Real} (hy : Pos y) : Nat := (posBound hy).1.1 + 1

/-- A rational lower point for the logarithm of a positive `y`. -/
def logLo {y : Real} (hy : Pos y) : SFrac := SFrac.neg (ofNat (2 ^ posIdxOf hy * 2 ^ baseIdx hb'))

/-- `E(logLo y) < y`. -/
theorem expR_logLo_lt {y : Real} (hy : Pos y) : Lt (expR hb (ofRat (logLo hb' hy))) y :=
  let J := baseIdx hb'
  let jy := posIdxOf hy
  let L := 2 ^ jy * 2 ^ J
  let X := expR hb (ofRat (ofNat L))
  let e := expR hb (ofRat (logLo hb' hy))
  let T := natR (2 ^ jy)
  let d := ofRat (dyadic jy)
  have hyd : Le d y := dyadic_succ_le_of_bound (posBound hy).2
  have hX : Le (add one T) X :=
    le_congr' (add_congr (eqv_refl one) (natR_mul_two_pow_dyadic _ J))
      (eqv_symm (expR_ofNat hb L))
      (one_add_le_pow (nonNeg_ofRat (dyadic_nonneg J)) (one_add_le_base hb') L)
  have hTX : Pos (add X (neg T)) :=
    pos_of_pos_of_le pos_one (le_congr' (Ring.eqv_of_check cring (Ring.env cring [T])
      ((1 + Ring.v 0) - Ring.v 0) 1 rfl) (eqv_refl _) (add_le_add_right' (neg T) hX))
  have he : Eqv (mul e X) one :=
    eqv_trans (mul_congr (expR_congr hb (eqv_of_pointwise fun _ => SFrac.eqv_refl _))
      (eqv_refl _)) (expR_neg_mul hb (ofRat (ofNat L)))
  have hdT : Eqv (mul d T) one :=
    eqv_trans (eqv_symm (ofRat_mul _ _)) ((ofRat_eqv_iff _ _).2 (dyadic_mul_two_pow jy))
  have hd : Pos d := (pos_iff_lt d).2 ((lt_ofRat_iff _ _).2 (dyadic_pos jy))
  -- d − e = (e d)(X − T), since e X = 1 and d T = 1
  have p : Pos (mul (mul e d) (add X (neg T))) := pos_mul (pos_mul (expR_pos hb _) hd) hTX
  have hlt : Lt e d := pos_congr (mul_sub_eqv_of_inv he hdT) p
  lt_of_lt_of_le' hlt hyd

include hb' in
/-- **The Lipschitz step down:** `E(x) − E(x − 1/2ᵐ) ≤ C/2ᵐ` with `C = lipX x`. -/
theorem expR_sub_sub_dyadic_le (x : Real) (m : Nat) :
    Le (add (expR hb x) (neg (expR hb (add x (neg (ofRat (dyadic m)))))))
      (ofRat (SFrac.mul (ofNat (lipX (b := b) x)) (dyadic m))) :=
  let r := add x (neg (ofRat (dyadic m)))
  let t := tower b m
  let Ex := expR hb x
  let Er := expR hb r
  have hEx : Eqv Ex (mul Er t) :=
    eqv_trans (expR_congr hb (Ring.eqv_of_check cring (Ring.env cring [x, ofRat (dyadic m)])
      (Ring.v 0) ((Ring.v 0 - Ring.v 1) + Ring.v 1) rfl)) (expR_add_dyadic hb r m)
  have ht1 : NonNeg (add t (neg one)) := one_le_tower hb m
  have hrx : Le Er Ex :=
    expR_le hb hb' (nonNeg_congr (Ring.eqv_of_check cring (Ring.env cring [x, ofRat (dyadic m)])
      (Ring.v 1) (Ring.v 0 - (Ring.v 0 - Ring.v 1)) rfl) (nonNeg_ofRat (dyadic_nonneg m)))
  have h1 : Le (mul Er (add t (neg one))) (mul Ex (add t (neg one))) :=
    le_congr' (Ring.CRing.mul_comm cring _ _) (Ring.CRing.mul_comm cring _ _)
      (mul_le_mul_of_nonNeg_left hrx ht1)
  have h2 : Le (mul Ex (add t (neg one))) (mul Ex (mul (add b (neg one)) (ofRat (dyadic m)))) :=
    mul_le_mul_of_nonNeg_left (tower_sub_one_le hb m) (nonNeg_of_pos (expR_pos hb x))
  have h3 : Le (mul (mul Ex (add b (neg one))) (ofRat (dyadic m)))
      (mul (ofRat (ofNat (lipX (b := b) x))) (ofRat (dyadic m))) :=
    le_congr' (Ring.CRing.mul_comm cring _ _) (Ring.CRing.mul_comm cring _ _)
      (mul_le_mul_of_nonNeg_left (expR_mul_le_lipX hb x) (nonNeg_ofRat (dyadic_nonneg m)))
  le_congr' (eqv_symm (sub_eqv_mul_sub_one hEx)) (eqv_symm (ofRat_mul _ _))
    (le_trans' h1 (le_trans' h2 (le_congr' (Ring.eqv_of_check cring
        (Ring.env cring [Ex, add b (neg one), ofRat (dyadic m)])
        ((Ring.v 0 * Ring.v 1) * Ring.v 2) (Ring.v 0 * (Ring.v 1 * Ring.v 2)) rfl)
      (eqv_refl _) h3)))

/-- A lower point can be raised: `E(q) < y` gives `r > q` with `E(r) < y`. -/
theorem lower_up {y : Real} (q : SFrac) (h : Lt (expR hb (ofRat q)) y) :
    ∃ r, lt q r ∧ Lt (expR hb (ofRat r)) y :=
  let ⟨k, hk⟩ := exists_dyadic_lt_of_pos h
  let C := lipX (b := b) (ofRat q)
  let m := k + C
  have hC : le (SFrac.mul (ofNat C) (dyadic m)) (dyadic k) := mul_dyadic_le (le_two_pow C) k
  have hstep : Le (expR hb (add (ofRat q) (ofRat (dyadic m))))
      (add (expR hb (ofRat q)) (ofRat (dyadic k))) :=
    le_add_of_sub_le' (le_trans' (expR_add_dyadic_sub_le hb (ofRat q) m) ((le_ofRat_iff _ _).2 hC))
  ⟨SFrac.add q (dyadic m), lt_add_of_pos q (dyadic_pos m),
   lt_congr' (expR_congr hb (eqv_symm (ofRat_add _ _))) (eqv_refl _)
     (lt_of_le_of_lt' hstep (add_lt_of_lt_sub' hk))⟩

include hb' in
/-- An upper point can be lowered: `y < E(q)` gives `r < q` with `y < E(r)`. -/
theorem upper_down {y : Real} (q : SFrac) (h : Lt y (expR hb (ofRat q))) :
    ∃ r, lt r q ∧ Lt y (expR hb (ofRat r)) :=
  let ⟨k, hk⟩ := exists_dyadic_lt_of_pos h
  let C := lipX (b := b) (ofRat q)
  let m := k + C
  have hC : le (SFrac.mul (ofNat C) (dyadic m)) (dyadic k) := mul_dyadic_le (le_two_pow C) k
  have hstep : Le (add (expR hb (ofRat q)) (neg (ofRat (dyadic k))))
      (expR hb (add (ofRat q) (neg (ofRat (dyadic m))))) :=
    sub_le_of_sub_le' (le_trans' (expR_sub_sub_dyadic_le hb hb' (ofRat q) m)
      ((le_ofRat_iff _ _).2 hC))
  ⟨SFrac.add q (SFrac.neg (dyadic m)),
   lt_congr (SFrac.eqv_refl _) (SFrac.sub_add_cancel q (dyadic m))
     (lt_add_of_pos (SFrac.add q (SFrac.neg (dyadic m))) (dyadic_pos m)),
   lt_congr' (eqv_refl _) (expR_congr hb (eqv_trans (add_congr (eqv_refl _)
       (eqv_of_pointwise fun _ => SFrac.eqv_refl _)) (eqv_symm (ofRat_add _ _))))
     (lt_of_lt_of_le' (lt_sub_of_lt_sub' hk) hstep)⟩

/-- The cut of the logarithm of `y`: `q` is lower when `E(q) < y`, upper when `y < E(q)`. -/
def logCut (y : Real) (hy : Pos y) : Cut where
  lower q := Lt (expR hb (ofRat q)) y
  upper q := Lt y (expR hb (ofRat q))
  lower_congr h hl := lt_congr' (expR_congr hb ((ofRat_eqv_iff _ _).2 h)) (eqv_refl _) hl
  upper_congr h hu := lt_congr' (eqv_refl _) (expR_congr hb ((ofRat_eqv_iff _ _).2 h)) hu
  lower_inhabited := ⟨logLo hb' hy, expR_logLo_lt hb hb' hy⟩
  upper_inhabited := ⟨logHi hb' y, lt_expR_logHi hb hb' y⟩
  lower_rounded q := ⟨lower_up hb q, fun ⟨_, hqr, hr⟩ =>
    lt_trans' (expR_lt hb hb' ((lt_ofRat_iff _ _).2 hqr)) hr⟩
  upper_rounded q := ⟨upper_down hb hb' q, fun ⟨_, hrq, hr⟩ =>
    lt_trans' hr (expR_lt hb hb' ((lt_ofRat_iff _ _).2 hrq))⟩
  disjoint _ h₁ h₂ := lt_irrefl' _ (lt_trans' h₁ h₂)
  located q r h :=
    match split (expR_lt hb hb' ((lt_ofRat_iff q r).2 h)) y with
    | PSum.inl a => Or.inl a
    | PSum.inr c => Or.inr c

/-- The cut of the logarithm, with its locatedness decided by approximate splitting as data. -/
def logDCut (y : Real) (hy : Pos y) : DecidedCut :=
  { logCut hb hb' y hy with
    lo := logLo hb' hy
    hi := logHi hb' y
    lo_lower := expR_logLo_lt hb hb' hy
    hi_upper := lt_expR_logHi hb hb' y
    locate := fun q r h => split (expR_lt hb hb' ((lt_ofRat_iff q r).2 h)) y }

/-- **The logarithm** of a positive real, for the base `b > 1`: the real of a decided cut. -/
def logR (y : Real) (hy : Pos y) : Real := DecidedCut.toReal (logDCut hb hb' y hy)

theorem logR_def (y : Real) (hy : Pos y) :
    logR hb hb' y hy = DecidedCut.toReal (logDCut hb hb' y hy) := rfl

/-- `q < log y` exactly when `E(q) < y`. -/
theorem lt_logR_iff (y : Real) (hy : Pos y) (q : SFrac) :
    Lt (ofRat q) (logR hb hb' y hy) ↔ Lt (expR hb (ofRat q)) y :=
  (below_iff_lt _ q).symm.trans (DecidedCut.below_toReal_iff (c := logDCut hb hb' y hy) q)

/-- `log y < q` exactly when `y < E(q)`. -/
theorem logR_lt_iff (y : Real) (hy : Pos y) (q : SFrac) :
    Lt (logR hb hb' y hy) (ofRat q) ↔ Lt y (expR hb (ofRat q)) :=
  (above_iff_lt _ q).symm.trans (DecidedCut.above_toReal_iff (c := logDCut hb hb' y hy) q)

/-! ## Rationals next to a real -/

/-- `1/2ᵏ⁺¹ + 1/2ᵏ⁺² ≤ 1/2ᵏ`. -/
theorem dyadic_succ_add_le (k : Nat) :
    le (SFrac.add (dyadic (k + 1)) (dyadic (k + 2))) (dyadic k) :=
  le_congr (SFrac.eqv_refl _) (dyadic_add_dyadic k)
    (add_le_add_left _ (dyadic_anti (Nat.le_succ (k + 1))))

/-- The rational `x_{k+2} + 1/2ᵏ⁺¹` lies above `x` and within `1/2ᵏ` of it. -/
theorem lt_ofRat_up (x : Real) (k : Nat) :
    Lt x (ofRat (SFrac.add (x.seq (k + 2)) (dyadic (k + 1)))) ∧
      Le (ofRat (SFrac.add (x.seq (k + 2)) (dyadic (k + 1)))) (add x (ofRat (dyadic k))) :=
  let x' := x.seq (k + 2)
  ⟨(above_iff_lt x _).1 ⟨k + 2, add_lt_add_left x' (dyadic_succ_lt (k + 1))⟩,
   le_congr' (eqv_trans (eqv_symm (ofRat_add _ _)) ((ofRat_eqv_iff _ _).2
       (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x', dyadic (k + 1), dyadic (k + 2)])
         ((Ring.v 0 - Ring.v 2) + (Ring.v 1 + Ring.v 2)) (Ring.v 0 + Ring.v 1) rfl)))
     (eqv_refl _)
     (add_le_add' (seq_sub_le x (k + 2)) ((le_ofRat_iff _ _).2 (dyadic_succ_add_le k)))⟩

/-- The rational `x_{k+2} − 1/2ᵏ⁺¹` lies below `x` and within `1/2ᵏ` of it. -/
theorem ofRat_down_lt (x : Real) (k : Nat) :
    Lt (ofRat (SFrac.add (x.seq (k + 2)) (SFrac.neg (dyadic (k + 1))))) x ∧
      Le (add x (neg (ofRat (dyadic k))))
        (ofRat (SFrac.add (x.seq (k + 2)) (SFrac.neg (dyadic (k + 1))))) :=
  let x' := x.seq (k + 2)
  let d₁ := dyadic (k + 1)
  let d₂ := dyadic (k + 2)
  let q := SFrac.add x' (SFrac.neg d₁)
  have hbelow : lt (SFrac.add q d₂) x' :=
    lt_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x', d₁])
        ((Ring.v 0 - Ring.v 1) + Ring.v 1) (Ring.v 0) rfl)
      (add_lt_add_left q (dyadic_succ_lt (k + 1)))
  have h0 : le (SFrac.add (SFrac.add d₁ d₂) (SFrac.neg (dyadic k))) SFrac.zero :=
    le_congr (SFrac.eqv_refl _) (SFrac.add_neg _)
      (add_le_add_right (SFrac.neg (dyadic k)) (dyadic_succ_add_le k))
  have hq : le (SFrac.add (SFrac.add x' d₂) (SFrac.neg (dyadic k))) q :=
    le_congr (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [x', d₁, d₂, dyadic k])
        ((Ring.v 0 - Ring.v 1) + ((Ring.v 1 + Ring.v 2) - Ring.v 3))
        ((Ring.v 0 + Ring.v 2) - Ring.v 3) rfl)
      (SFrac.add_zero q) (add_le_add_left q h0)
  have s1 : Le (add x (neg (ofRat (dyadic k))))
      (add (ofRat (SFrac.add x' d₂)) (neg (ofRat (dyadic k)))) :=
    add_le_add_right' _ (le_seq_add x (k + 2))
  have e1 : Eqv (ofRat (SFrac.add (SFrac.add x' d₂) (SFrac.neg (dyadic k))))
      (add (ofRat (SFrac.add x' d₂)) (neg (ofRat (dyadic k)))) :=
    eqv_trans (ofRat_add (SFrac.add x' d₂) (SFrac.neg (dyadic k)))
      (add_congr (eqv_refl _)
        (eqv_of_pointwise (x := ofRat (SFrac.neg (dyadic k))) (y := neg (ofRat (dyadic k)))
          fun _ => SFrac.eqv_refl _))
  have s2 : Le (ofRat (SFrac.add (SFrac.add x' d₂) (SFrac.neg (dyadic k)))) (ofRat q) :=
    (le_ofRat_iff _ _).2 hq
  ⟨(below_iff_lt x q).1 ⟨k + 2, hbelow⟩, le_trans' s1 (le_congr' e1 (eqv_refl _) s2)⟩

/-- Between two reals lies a rational. -/
theorem exists_ofRat_between {u v : Real} (h : Lt u v) : ∃ q, Lt u (ofRat q) ∧ Lt (ofRat q) v :=
  let ⟨k, hk⟩ := exists_dyadic_lt_of_pos h
  ⟨_, (lt_ofRat_up u k).1, lt_of_le_of_lt' (lt_ofRat_up u k).2 (add_lt_of_lt_sub' hk)⟩

/-- **Equal cuts give equal reals**: reals with the same rationals below them are equal. -/
theorem eqv_of_lt_iff {u v : Real} (h : ∀ q, Lt (ofRat q) u ↔ Lt (ofRat q) v) : Eqv u v :=
  eqv_of_not_apart fun ha => ha.elim
    (fun huv => let ⟨q, h₁, h₂⟩ := exists_ofRat_between huv
      lt_irrefl' u (lt_trans' h₁ ((h q).2 h₂)))
    (fun hvu => let ⟨q, h₁, h₂⟩ := exists_ofRat_between hvu
      lt_irrefl' v (lt_trans' h₁ ((h q).1 h₂)))

/-! ## The round trips -/

include hb' in
/-- A real with the cut characterization of the logarithm of `y` has `E(x) = y`. -/
theorem eqv_expR_of_cut {x y : Real}
    (hlow : ∀ q, Lt (ofRat q) x → Lt (expR hb (ofRat q)) y)
    (hup : ∀ q, Lt x (ofRat q) → Lt y (expR hb (ofRat q))) : Eqv (expR hb x) y :=
  let C := lipX (b := b) x
  eqv_of_not_apart fun ha => ha.elim
    (fun h =>
      let ⟨k, hk⟩ := exists_dyadic_lt_of_pos h
      let m := k + C
      have hC : le (SFrac.mul (ofNat C) (dyadic m)) (dyadic k) := mul_dyadic_le (le_two_pow C) k
      have hq := lt_ofRat_up x m
      have hstep : Le (expR hb (add x (ofRat (dyadic m)))) (add (expR hb x) (ofRat (dyadic k))) :=
        le_add_of_sub_le' (le_trans' (expR_add_dyadic_sub_le hb x m) ((le_ofRat_iff _ _).2 hC))
      have hlt : Lt (expR hb (ofRat _)) y :=
        lt_of_le_of_lt' (le_trans' (expR_le hb hb' hq.2) hstep) (add_lt_of_lt_sub' hk)
      lt_irrefl' y (lt_trans' (hup _ hq.1) hlt))
    (fun h =>
      let ⟨k, hk⟩ := exists_dyadic_lt_of_pos h
      let m := k + C
      have hC : le (SFrac.mul (ofNat C) (dyadic m)) (dyadic k) := mul_dyadic_le (le_two_pow C) k
      have hq := ofRat_down_lt x m
      have hstep : Le (add (expR hb x) (neg (ofRat (dyadic k))))
          (expR hb (add x (neg (ofRat (dyadic m))))) :=
        sub_le_of_sub_le' (le_trans' (expR_sub_sub_dyadic_le hb hb' x m) ((le_ofRat_iff _ _).2 hC))
      have hgt : Lt y (expR hb (ofRat _)) :=
        lt_of_lt_of_le' (lt_sub_of_lt_sub' hk) (le_trans' hstep (expR_le hb hb' hq.2))
      lt_irrefl' y (lt_trans' hgt (hlow _ hq.1)))

/-- **`E(log y) = y`.** -/
theorem expR_logR (y : Real) (hy : Pos y) : Eqv (expR hb (logR hb hb' y hy)) y :=
  eqv_expR_of_cut hb hb' (fun q h => (lt_logR_iff hb hb' y hy q).1 h)
    (fun q h => (logR_lt_iff hb hb' y hy q).1 h)

/-- **`log(E x) = x`.** -/
theorem logR_expR (x : Real) : Eqv (logR hb hb' (expR hb x) (expR_pos hb x)) x :=
  eqv_of_lt_iff fun q => (lt_logR_iff hb hb' _ _ q).trans
    ⟨lt_of_expR_lt hb hb', expR_lt hb hb'⟩

/-- The logarithm respects equality. -/
theorem logR_congr {y y' : Real} (hy : Pos y) (hy' : Pos y') (h : Eqv y y') :
    Eqv (logR hb hb' y hy) (logR hb hb' y' hy') :=
  eqv_of_lt_iff fun q => (lt_logR_iff hb hb' y hy q).trans
    (Iff.trans ⟨fun h' => lt_congr' (eqv_refl _) h h', fun h' => lt_congr' (eqv_refl _) (eqv_symm h) h'⟩
      (lt_logR_iff hb hb' y' hy' q).symm)

/-- **The logarithm turns products into sums.** -/
theorem logR_mul {y y' : Real} (hy : Pos y) (hy' : Pos y') :
    Eqv (logR hb hb' (mul y y') (pos_mul hy hy')) (add (logR hb hb' y hy) (logR hb hb' y' hy')) :=
  eqv_of_expR_eqv hb hb' (eqv_trans (expR_logR hb hb' _ _)
    (eqv_trans (mul_congr (eqv_symm (expR_logR hb hb' y hy)) (eqv_symm (expR_logR hb hb' y' hy')))
      (eqv_symm (expR_add hb _ _))))

/-- **Means back:** the logarithm carries a geometric mean of positive reals to an arithmetic
mean. -/
theorem mid_logR {a c m : Real} (ha : Pos a) (hc : Pos c) (hm : Pos m) (h : Mid Eqv mul a c m) :
    Mid Eqv add (logR hb hb' a ha) (logR hb hb' c hc) (logR hb hb' m hm) :=
  eqv_trans (eqv_symm (logR_mul hb hb' hm hm))
    (eqv_trans (logR_congr hb hb' _ _ h) (logR_mul hb hb' ha hc))

end Log

end Real

/-! ## The isomorphism -/

/-- The positive reals. -/
abbrev PosReal : Type := {y : Real // Real.Pos y}

namespace PosReal

/-- Equality of positive reals: equality of reals. -/
def Eqv (y y' : PosReal) : Prop := Real.Eqv y.1 y'.1

theorem eqv_def (y y' : PosReal) : Eqv y y' = Real.Eqv y.1 y'.1 := rfl

/-- The product of positive reals. -/
def mul (y y' : PosReal) : PosReal := ⟨Real.mul y.1 y'.1, Real.pos_mul y.2 y'.2⟩

end PosReal

namespace Real

open SFrac

section Iso

variable {b : Real} (hb : Le one b) (hb' : Lt one b)

/-- Scale addressing into the positive reals. -/
def expPos (x : Real) : PosReal := ⟨expR hb x, expR_pos hb x⟩

/-- The logarithm on the positive reals. -/
def logPos (y : PosReal) : Real := logR hb hb' y.1 y.2

theorem expPos_congr {x x' : Real} (h : Eqv x x') : PosReal.Eqv (expPos hb x) (expPos hb x') :=
  expR_congr hb h

theorem logPos_congr {y y' : PosReal} (h : PosReal.Eqv y y') :
    Eqv (logPos hb hb' y) (logPos hb hb' y') :=
  logR_congr hb hb' y.2 y'.2 h

theorem logPos_expPos (x : Real) : Eqv (logPos hb hb' (expPos hb x)) x := logR_expR hb hb' x

/-- `expPos x` is `E(x)`. -/
theorem expPos_val (x : Real) : Eqv (expPos hb x).1 (expR hb x) := eqv_refl _

theorem expPos_logPos (y : PosReal) : PosReal.Eqv (expPos hb (logPos hb hb' y)) y :=
  have h₁ : Eqv (expPos hb (logPos hb hb' y)).1 (expR hb (logPos hb hb' y)) :=
    expPos_val hb (logPos hb hb' y)
  have h₂ : Eqv (expR hb (logPos hb hb' y)) y.1 := expR_logR hb hb' y.1 y.2
  eqv_trans h₁ h₂

theorem expPos_add (x x' : Real) :
    PosReal.Eqv (expPos hb (add x x')) (PosReal.mul (expPos hb x) (expPos hb x')) :=
  expR_add hb x x'

theorem logPos_mul (y y' : PosReal) :
    Eqv (logPos hb hb' (PosReal.mul y y')) (add (logPos hb hb' y) (logPos hb hb' y')) :=
  logR_mul hb hb' y.2 y'.2

/-- **The isomorphism `(ℝ, +) ≅ (ℝ>0, ×)`** for every base `b > 1`: scale addressing and the
logarithm respect equality, are inverse to each other up to equality, and turn sums into
products and products into sums. -/
theorem scale_iso :
    (∀ x x', Eqv x x' → PosReal.Eqv (expPos hb x) (expPos hb x')) ∧
    (∀ y y', PosReal.Eqv y y' → Eqv (logPos hb hb' y) (logPos hb hb' y')) ∧
    (∀ x, Eqv (logPos hb hb' (expPos hb x)) x) ∧
    (∀ y, PosReal.Eqv (expPos hb (logPos hb hb' y)) y) ∧
    (∀ x x', PosReal.Eqv (expPos hb (add x x')) (PosReal.mul (expPos hb x) (expPos hb x'))) ∧
    (∀ y y', Eqv (logPos hb hb' (PosReal.mul y y')) (add (logPos hb hb' y) (logPos hb hb' y'))) :=
  ⟨fun _ _ h => expPos_congr hb h, fun _ _ h => logPos_congr hb hb' h, logPos_expPos hb hb',
   expPos_logPos hb hb', expPos_add hb, logPos_mul hb hb'⟩

end Iso

/-- `φ > 0`. -/
theorem pos_phi : Pos phi :=
  have hphi : Eqv (add phi (neg (ofRat SFrac.half))) (mul sqrt5 (ofRat SFrac.half)) :=
    Ring.eqv_of_check cring (Ring.env cring [sqrt5, ofRat SFrac.half])
      ((1 + Ring.v 0) * Ring.v 1 - Ring.v 1) (Ring.v 0 * Ring.v 1) rfl
  have hpos : SFrac.lt SFrac.zero SFrac.half := dyadic_pos 1
  have hnn : SFrac.le SFrac.zero SFrac.half := dyadic_nonneg 1
  pos_of_pos_of_le ((pos_iff_lt _).2 ((lt_ofRat_iff _ _).2 hpos))
    (nonNeg_congr (eqv_symm hphi) (nonNeg_mul (sqrt_nonneg _) (nonNeg_ofRat hnn)))

/-- `φ² > 1`, so `φ²` is a base. -/
theorem one_lt_phi_sq : Lt one (mul phi phi) :=
  pos_congr (eqv_trans (Ring.eqv_of_check cring (Ring.env cring [phi]) (Ring.v 0)
      ((Ring.v 0 + 1) - 1) rfl) (add_congr (eqv_symm phi_mul_self) (eqv_refl _))) pos_phi

/-- **The normalization `φ²`:** scale addressing `s ↦ φ^{2s}` is an isomorphism
`(ℝ, +) ≅ (ℝ>0, ×)` that agrees with module 37 at the tower's points. -/
theorem scale_iso_phi_sq :
    ((∀ x x', Eqv x x' → PosReal.Eqv (expPos one_le_phi_sq x) (expPos one_le_phi_sq x')) ∧
    (∀ y y', PosReal.Eqv y y' →
      Eqv (logPos one_le_phi_sq one_lt_phi_sq y) (logPos one_le_phi_sq one_lt_phi_sq y')) ∧
    (∀ x, Eqv (logPos one_le_phi_sq one_lt_phi_sq (expPos one_le_phi_sq x)) x) ∧
    (∀ y, PosReal.Eqv (expPos one_le_phi_sq (logPos one_le_phi_sq one_lt_phi_sq y)) y) ∧
    (∀ x x', PosReal.Eqv (expPos one_le_phi_sq (add x x'))
      (PosReal.mul (expPos one_le_phi_sq x) (expPos one_le_phi_sq x'))) ∧
    (∀ y y', Eqv (logPos one_le_phi_sq one_lt_phi_sq (PosReal.mul y y'))
      (add (logPos one_le_phi_sq one_lt_phi_sq y) (logPos one_le_phi_sq one_lt_phi_sq y')))) ∧
    ∀ k n, Eqv (expPos one_le_phi_sq (ofRat (dyad (zofNat k) n))).1 (scaleDyad k n) :=
  ⟨scale_iso one_le_phi_sq one_lt_phi_sq, expR_phi_sq_dyad⟩

end Real

end NumberTheory
