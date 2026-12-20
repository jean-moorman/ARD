import NumberTheory.«19_PotentialityIsInTensionAtTheOneHalfCommaZeroWeld»

/-!
# 20 — The degree spectrum of self-relation are the integers

A weight `w` (19) carries a natural on each end of the fixed arrow; read it as the difference
`w false − w true`. `Isometric` (same difference) is then equality of integers.

* `Isometric` is an equivalence on all weights (`isometric_refl`, `isometric_symm`,
  `isometric_trans`); its transitivity is cancellation of addition.
* Integers are differences of covers: `Isometric w v` iff `Seg (w false) ⊕ Seg (v true) ≅
  Seg (w true) ⊕ Seg (v false)` (`isometric_iff_iso_cross_sum`), the composition counterpart of
  the radial pairing.
* Addition, negation and multiplication (`zadd`, `zneg`, `zmul`) respect `Isometric`
  (`zadd_congr`, `zneg_congr`, `zmul_congr`). Every integer has an additive inverse
  (`zadd_zneg`), and multiplication is commutative and absorbs negation (`zmul_comm`,
  `zmul_zneg_left`).
* **The exchange is negation**: `zneg := xch`. Its only fixed integer is zero
  (`zneg_fixed_iff_zero`): the isometric collapse of 19.
* The naturals embed faithfully, additively and multiplicatively (`zofNat_iso_iff`,
  `zofNat_add`, `zofNat_mul`), and every integer is a natural or the exchange of one
  (`exists_zofNat_or_zneg`).
* Addition is commutative and associative, multiplication is associative and distributes over
  addition, and `0` and `1` are identities, all pointwise (`zadd_comm_pt`, `zadd_assoc_pt`,
  `zmul_assoc_pt`, `zmul_zadd_pt`, `zadd_zero_pt`, `zmul_one_pt`).
* `zle` is a total preorder whose symmetric part is `Isometric` (`zle_refl`, `zle_trans`,
  `zle_total`, `zle_antisymm`), respecting equality (`zle_congr`), compatible with addition
  (`zle_zadd_right`), with products of nonnegatives nonnegative (`zle_zero_zmul`); negation, the
  exchange, reverses it (`zle_zneg`).

The integers are kept as a setoid: equality in a quotient type would need `Quot.sound`. Core's
`omega`, `ac_rfl`, `Nat.add_mul`, `Nat.mul_assoc` and `Nat.mul_right_comm` carry axioms, so the
rearrangements are done by hand. No axioms.
-/

namespace NumberTheory

open Potentiality Distinction

/-! ## Arithmetic, proved without axioms -/

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm (a + b) c).trans
    ((Nat.mul_add c a b).trans
      ((congrArg (· + c * b) (Nat.mul_comm c a)).trans (congrArg (a * c + ·) (Nat.mul_comm c b))))

theorem mul_mul_mul_comm' (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) :=
  (mul_assoc' a b (c * d)).trans
    ((congrArg (a * ·) (mul_left_comm' b c d)).trans (mul_assoc' a c (b * d)).symm)

theorem mul_right_comm' (a b c : Nat) : a * b * c = a * c * b :=
  (mul_assoc' a b c).trans ((congrArg (a * ·) (Nat.mul_comm b c)).trans (mul_assoc' a c b).symm)

theorem eq_zero_of_mul_eq_zero_right {a c : Nat} (hc : 0 < c) (h : a * c = 0) : a = 0 :=
  match a, h with
  | 0, _ => rfl
  | a + 1, h => absurd (Eq.subst (motive := fun n => 0 < n) h (Nat.mul_pos (Nat.zero_lt_succ a) hc))
      (Nat.lt_irrefl 0)

theorem eq_zero_of_mul_eq_zero_left {a c : Nat} (hc : 0 < c) (h : c * a = 0) : a = 0 :=
  eq_zero_of_mul_eq_zero_right hc ((Nat.mul_comm a c).trans h)

/-! ## `Isometric` is an equivalence -/

/-- The weight with `a` on the prior end and `b` on the posterior end. -/
def mkW (a b : Nat) : Weight
  | false => a
  | true => b

theorem isometric_refl (w : Weight) : Isometric w w := Nat.add_comm _ _

theorem isometric_symm {w v : Weight} (h : Isometric w v) : Isometric v w :=
  (Nat.add_comm (v false) (w true)).trans (h.symm.trans (Nat.add_comm (w false) (v true)))

/-- Transitivity: cancellation of addition. -/
theorem isometric_trans {w v u : Weight} (h₁ : Isometric w v) (h₂ : Isometric v u) :
    Isometric w u := by
  have e₁ : w false + v true = w true + v false := h₁
  have e₂ : v false + u true = v true + u false := h₂
  show w false + u true = w true + u false
  apply add_left_cancel' (v false + v true)
  calc v false + v true + (w false + u true)
      = w false + u true + (v true + v false) := by
        rw [Nat.add_comm (v false) (v true), Nat.add_comm (v true + v false)]
    _ = w false + v true + (u true + v false) := Nat.add_add_add_comm _ _ _ _
    _ = w false + v true + (v false + u true) := congrArg (_ + ·) (Nat.add_comm _ _)
    _ = w true + v false + (v true + u false) := by rw [e₁, e₂]
    _ = w true + v false + (u false + v true) := congrArg (_ + ·) (Nat.add_comm _ _)
    _ = w true + u false + (v false + v true) := Nat.add_add_add_comm _ _ _ _
    _ = v false + v true + (w true + u false) := Nat.add_comm _ _

/-- The isometric view is invariant under translation. -/
theorem isometric_translate_iff (w v : Weight) (k : Nat) :
    Isometric (fun b => w b + k) (fun b => v b + k) ↔ Isometric w v :=
  ⟨fun h => isometric_trans (isometric_translate w k)
      (isometric_trans h (isometric_symm (isometric_translate v k))),
   fun h => isometric_trans (isometric_symm (isometric_translate w k))
      (isometric_trans h (isometric_translate v k))⟩

/-- Pointwise-equal weights are isometric. -/
theorem isometric_of_eq {w v : Weight} (h₀ : w false = v false) (h₁ : w true = v true) :
    Isometric w v :=
  (congrArg (· + v true) h₀).trans ((congrArg (v false + ·) h₁.symm).trans (Nat.add_comm _ _))

/-- `Isometric` respects pointwise equality. -/
theorem isometric_congr {w w' v v' : Weight} (hw : ∀ b, w b = w' b) (hv : ∀ b, v b = v' b)
    (h : Isometric w v) : Isometric w' v' :=
  isometric_trans (isometric_of_eq (hw false).symm (hw true).symm)
    (isometric_trans h (isometric_of_eq (hv false) (hv true)))

/-- Integers are differences of covers. -/
theorem isometric_iff_iso_cross_sum (w v : Weight) :
    Isometric w v ↔
      Nonempty (Iso (Seg (w false) ⊕ Seg (v true)) (Seg (w true) ⊕ Seg (v false))) :=
  ⟨fun h => ((nonempty_iso_seg_iff _ _).2 h).elim fun j =>
      ⟨((segAddIso _ _).symm.trans j).trans (segAddIso _ _)⟩,
   fun ⟨i⟩ => (nonempty_iso_seg_iff _ _).1 ⟨((segAddIso _ _).trans i).trans (segAddIso _ _).symm⟩⟩

/-! ## Integer arithmetic -/

/-- Sum of integers. -/
def zadd (w v : Weight) : Weight := mkW (w false + v false) (w true + v true)

/-- Negation of integers: the exchange. -/
abbrev zneg (w : Weight) : Weight := xch w

/-- Product of integers. -/
def zmul (w v : Weight) : Weight :=
  mkW (w false * v false + w true * v true) (w false * v true + w true * v false)

/-- The natural `n` as an integer. -/
def zofNat (n : Nat) : Weight := mkW n 0

theorem zadd_congr {w w' v v' : Weight} (hw : Isometric w w') (hv : Isometric v v') :
    Isometric (zadd w v) (zadd w' v') := by
  have e₁ : w false + w' true = w true + w' false := hw
  have e₂ : v false + v' true = v true + v' false := hv
  show w false + v false + (w' true + v' true) = w true + v true + (w' false + v' false)
  rw [Nat.add_add_add_comm, e₁, e₂, Nat.add_add_add_comm]

theorem zneg_congr {w v : Weight} (h : Isometric w v) : Isometric (zneg w) (zneg v) :=
  isometric_xch h

/-- Every integer has an additive inverse. -/
theorem zadd_zneg (w : Weight) : Isometric (zadd w (zneg w)) zeroW :=
  congrArg (· + 0) (Nat.add_comm (w false) (w true))

/-- The only integer fixed by negation (the exchange) is zero. -/
theorem zneg_fixed_iff_zero (w : Weight) : Isometric w (zneg w) ↔ Isometric w zeroW :=
  isometric_fixed_iff_zero w

/-- The key rearrangement for multiplication. -/
theorem zmul_key (a b a' b' c d : Nat) (h : a + b' = b + a') :
    a * c + b * d + (a' * d + b' * c) = a * d + b * c + (a' * c + b' * d) :=
  calc a * c + b * d + (a' * d + b' * c)
      = a * c + b * d + (b' * c + a' * d) := congrArg (_ + ·) (Nat.add_comm _ _)
    _ = a * c + b' * c + (b * d + a' * d) := Nat.add_add_add_comm _ _ _ _
    _ = (a + b') * c + (b + a') * d := by rw [add_mul', add_mul']
    _ = (b + a') * c + (a + b') * d := by rw [h]
    _ = b * c + a' * c + (a * d + b' * d) := by rw [add_mul', add_mul']
    _ = b * c + a * d + (a' * c + b' * d) := Nat.add_add_add_comm _ _ _ _
    _ = a * d + b * c + (a' * c + b' * d) := congrArg (· + _) (Nat.add_comm _ _)

theorem zmul_congr_left {w w' : Weight} (v : Weight) (h : Isometric w w') :
    Isometric (zmul w v) (zmul w' v) :=
  zmul_key (w false) (w true) (w' false) (w' true) (v false) (v true) h

theorem zmul_comm (w v : Weight) : Isometric (zmul w v) (zmul v w) :=
  isometric_of_eq
    ((congrArg (· + _) (Nat.mul_comm _ _)).trans (congrArg (_ + ·) (Nat.mul_comm _ _)))
    ((Nat.add_comm _ _).trans
      ((congrArg (· + _) (Nat.mul_comm _ _)).trans (congrArg (_ + ·) (Nat.mul_comm _ _))))

theorem zmul_congr {w w' v v' : Weight} (hw : Isometric w w') (hv : Isometric v v') :
    Isometric (zmul w v) (zmul w' v') :=
  isometric_trans (zmul_congr_left v hw)
    (isometric_trans (zmul_comm w' v)
      (isometric_trans (zmul_congr_left w' hv) (zmul_comm v' w')))

/-- Multiplication absorbs negation. -/
theorem zmul_zneg_left (w v : Weight) : Isometric (zmul (zneg w) v) (zneg (zmul w v)) :=
  isometric_of_eq (Nat.add_comm _ _) (Nat.add_comm _ _)

/-! ## The naturals inside the integers -/

theorem zofNat_iso_iff (m n : Nat) : Isometric (zofNat m) (zofNat n) ↔ m = n :=
  ⟨fun h => h.trans (Nat.zero_add n), fun e => e.trans (Nat.zero_add n).symm⟩

theorem zofNat_add (m n : Nat) : Isometric (zadd (zofNat m) (zofNat n)) (zofNat (m + n)) :=
  (Nat.zero_add (m + n)).symm

theorem zofNat_mul (m n : Nat) : Isometric (zmul (zofNat m) (zofNat n)) (zofNat (m * n)) :=
  show m * n + 0 * 0 + 0 = m * 0 + 0 * n + m * n from
    ((congrArg (· + m * n) ((Nat.zero_add (0 * n)).trans (Nat.zero_mul n))).trans
      (Nat.zero_add (m * n))).symm

/-- Every integer is a natural or the exchange of one. -/
theorem exists_zofNat_or_zneg : ∀ a b : Nat,
    ∃ n, Isometric (mkW a b) (zofNat n) ∨ Isometric (mkW a b) (zneg (zofNat n))
  | 0, b => ⟨b, Or.inr (show 0 + b = b + 0 from Nat.zero_add b)⟩
  | a + 1, 0 => ⟨a + 1, Or.inl (show a + 1 + 0 = 0 + (a + 1) from (Nat.zero_add _).symm)⟩
  | a + 1, b + 1 =>
    let ⟨n, h⟩ := exists_zofNat_or_zneg a b
    ⟨n, h.elim
      (fun h => Or.inl (show a + 1 + 0 = b + 1 + n from
        (congrArg Nat.succ (h : a + 0 = b + n)).trans (Nat.succ_add b n).symm))
      (fun h => Or.inr (show a + 1 + n = b + 1 + 0 from
        (Nat.succ_add a n).trans (congrArg Nat.succ (h : a + n = b + 0))))⟩

/-! ## Laws of integer arithmetic, pointwise -/

theorem zadd_comm_pt (w v : Weight) : ∀ b, zadd w v b = zadd v w b
  | false => Nat.add_comm _ _
  | true => Nat.add_comm _ _

theorem zadd_assoc_pt (w v u : Weight) : ∀ b, zadd (zadd w v) u b = zadd w (zadd v u) b
  | false => Nat.add_assoc _ _ _
  | true => Nat.add_assoc _ _ _

theorem zmul_assoc_key (a b c d e f : Nat) :
    (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) := by
  rw [add_mul' (a * c), add_mul' (a * d), Nat.mul_add a, Nat.mul_add b,
    mul_assoc' a c e, mul_assoc' b d e, mul_assoc' a d f, mul_assoc' b c f,
    Nat.add_add_add_comm (a * (c * e)), Nat.add_comm (b * (d * e)) (b * (c * f))]

theorem zmul_assoc_pt (w v u : Weight) : ∀ b, zmul (zmul w v) u b = zmul w (zmul v u) b
  | false => zmul_assoc_key _ _ _ _ _ _
  | true => zmul_assoc_key _ _ _ _ _ _

theorem zmul_zadd_pt (w v u : Weight) :
    ∀ b, zmul w (zadd v u) b = zadd (zmul w v) (zmul w u) b
  | false => by
    show w false * (v false + u false) + w true * (v true + u true) =
      w false * v false + w true * v true + (w false * u false + w true * u true)
    rw [Nat.mul_add (w false), Nat.mul_add (w true), Nat.add_add_add_comm]
  | true => by
    show w false * (v true + u true) + w true * (v false + u false) =
      w false * v true + w true * v false + (w false * u true + w true * u false)
    rw [Nat.mul_add (w false), Nat.mul_add (w true), Nat.add_add_add_comm]

theorem zadd_zero_pt (w : Weight) : ∀ b, zadd w (zofNat 0) b = w b
  | false => rfl
  | true => rfl

theorem zmul_one_pt (w : Weight) : ∀ b, zmul w (zofNat 1) b = w b
  | false => Nat.mul_one _
  | true => (Nat.zero_add _).trans (Nat.mul_one _)

/-! ## The order on integers -/

/-- `w ≤ v` as integers: `w false − w true ≤ v false − v true`. -/
def zle (w v : Weight) : Prop := w false + v true ≤ v false + w true

/-- `zle w v` unfolds to its defining inequality. -/
theorem zle_def (w v : Weight) : zle w v = (w false + v true ≤ v false + w true) := rfl

theorem le_of_add_le_add_left' : ∀ (a : Nat) {b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => Nat.le_trans (Nat.le_of_eq (Nat.zero_add b).symm)
      (Nat.le_trans h (Nat.le_of_eq (Nat.zero_add c)))
  | a + 1, b, c, h => le_of_add_le_add_left' a (Nat.le_of_succ_le_succ
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_add a b).symm)
        (Nat.le_trans h (Nat.le_of_eq (Nat.succ_add a c)))))

theorem zle_refl (w : Weight) : zle w w := Nat.le_refl _

theorem zle_trans {w v u : Weight} (h₁ : zle w v) (h₂ : zle v u) : zle w u := by
  have h := Nat.add_le_add h₁ h₂
  have eL : w false + v true + (v false + u true) = v false + v true + (w false + u true) := by
    rw [Nat.add_add_add_comm, Nat.add_comm (w false) (v false), Nat.add_add_add_comm]
  have eR : v false + w true + (u false + v true) = v false + v true + (u false + w true) := by
    rw [Nat.add_add_add_comm, Nat.add_comm (w true) (v true), Nat.add_add_add_comm]
  rw [eL, eR] at h
  exact le_of_add_le_add_left' _ h

theorem zle_antisymm {w v : Weight} (h₁ : zle w v) (h₂ : zle v w) : Isometric w v :=
  (Nat.le_antisymm h₁ h₂).trans (Nat.add_comm _ _)

theorem zle_total (w v : Weight) : zle w v ∨ zle v w := Nat.le_total _ _

theorem zle_of_isometric {w v : Weight} (h : Isometric w v) : zle w v :=
  Nat.le_of_eq (h.trans (Nat.add_comm _ _))

/-- The order respects equality of integers. -/
theorem zle_congr {w w' v v' : Weight} (hw : Isometric w w') (hv : Isometric v v')
    (h : zle w v) : zle w' v' :=
  zle_trans (zle_of_isometric (isometric_symm hw)) (zle_trans h (zle_of_isometric hv))

/-- The order respects pointwise equality. -/
theorem zle_congr_pt {w w' v v' : Weight} (hw : ∀ b, w b = w' b) (hv : ∀ b, v b = v' b)
    (h : zle w v) : zle w' v' := by
  unfold zle at h ⊢
  rw [← hw false, ← hw true, ← hv false, ← hv true]
  exact h

/-- Addition is compatible with the order. -/
theorem zle_zadd_right {w v : Weight} (u : Weight) (h : zle w v) : zle (zadd w u) (zadd v u) := by
  show w false + u false + (v true + u true) ≤ v false + u false + (w true + u true)
  rw [Nat.add_add_add_comm (w false), Nat.add_add_add_comm (v false)]
  exact Nat.add_le_add_right h _

theorem nonneg_mul_key (a b c d : Nat) (h₁ : b ≤ a) (h₂ : d ≤ c) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨k, hk⟩ := Nat.le.dest h₁
  obtain ⟨m, hm⟩ := Nat.le.dest h₂
  subst hk hm
  refine Nat.le.intro (k := k * m) ?_
  have eL : (b + k) * d + b * (d + m) + k * m = b * d + k * d + (b * d + b * m) + k * m := by
    rw [add_mul' b k d, Nat.mul_add b d m]
  have eR : (b + k) * (d + m) + b * d = b * d + k * d + (b * m + k * m) + b * d := by
    rw [Nat.mul_add (b + k) d m, add_mul' b k d, add_mul' b k m]
  rw [eL, eR, Nat.add_assoc (b * d + k * d), Nat.add_assoc (b * d) (b * m),
    Nat.add_comm (b * d) (b * m + k * m), ← Nat.add_assoc (b * d + k * d)]

/-- The product of two nonnegative integers is nonnegative. -/
theorem zle_zero_zmul {w v : Weight} (hw : zle zeroW w) (hv : zle zeroW v) :
    zle zeroW (zmul w v) := by
  have hw' : w true ≤ w false := Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) hw
  have hv' : v true ≤ v false := Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) hv
  show 0 + (w false * v true + w true * v false) ≤ w false * v false + w true * v true + 0
  exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _))
    (nonneg_mul_key (w false) (w true) (v false) (v true) hw' hv')

/-- Negation (the exchange) reverses the order. -/
theorem zle_zneg {w v : Weight} (h : zle w v) : zle (zneg v) (zneg w) :=
  show v true + w false ≤ w true + v false from
    Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_trans h (Nat.le_of_eq (Nat.add_comm _ _)))

end NumberTheory
