import Geometry.«56_TheAmbientIsInEquilibriumBetweenItsDuals»

/-!
# 57 — The integral mediators are the vertices of the octahedron

(Title approved by the author 2026-12-22.) Over the integers of module 20 (weights up to
`Isometric`), with no bound on the components. No axioms.

* **The integers as a commutative ring** (`zcring`), so that the normalizer proves their
  identities. Every integer is `n` or `−n` for a natural `n` (`IsPM`, `exists_isPM`); squares,
  products and doubles have the corresponding magnitudes (`zmul_self_of_isPM`, `isPM_zmul`,
  `isPM_double`).
* **In the naturals:** three squares summing to `1` are `1, 0, 0` in some order
  (`three_sq_eq_one`); `a² + 1 = b² + c² + d²` with `ab = ac = ad = 0` forces `a = 0`
  (`mediator_nat`).
* **Integer vectors of length `1`** (`sq_sum_eqv_one_iff`): `b² + c² + d² = 1` iff exactly one of
  `b, c, d` is `±1` and the others `0`: the six points `±e₁, ±e₂, ±e₃`, which module 56 lists
  inside the box `{−1, 0, 1}³` (`Poly.oct_eq`), and there are no others.
* **Integral quaternions** (`ZQuat`: the quaternions of module 39 with integer components,
  Hamilton's product). **`q² = −1` iff `q` is one of `±i, ±j, ±k`**
  (`ZQuat.mul_self_eqv_neg_one_iff`). From `q² = (a² − b² − c² − d²) + 2a(b i + c j + d k)`
  (`ZQuat.mul_self_components`): `a = 0`, and then `b² + c² + d² = 1`.
* **In the real quaternions** (`ZQuat.toQuat`, through `Circle.intR` of module 50, which
  respects and reflects equality, sums, products and negation): a quaternion with integer
  components squares to `−1` iff it is one of the six (`ZQuat.toQuat_mul_self_eqv_neg_one_iff`);
  so the integer points of the unit imaginary sphere of module 45 are exactly `±i, ±j, ±k`
  (`ZQuat.unitImag_toQuat_iff`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

/-! ## The integers as a commutative ring, for the normalizer -/

/-- The integers of module 20 (weights up to `Isometric`), as a commutative ring up to a relation. -/
def zcring : Ring.CRing Weight where
  eqv := Isometric
  zero := zofNat 0
  one := zofNat 1
  add := zadd
  mul := zmul
  neg := zneg
  refl := isometric_refl
  symm := isometric_symm
  trans := isometric_trans
  add_congr := zadd_congr
  mul_congr := zmul_congr
  neg_congr := zneg_congr
  add_assoc := fun a b c => isometric_congr (fun _ => rfl) (zadd_assoc_pt a b c) (isometric_refl _)
  add_comm := fun a b => isometric_congr (fun _ => rfl) (zadd_comm_pt a b) (isometric_refl _)
  add_zero := fun a => isometric_congr (fun _ => rfl) (zadd_zero_pt a) (isometric_refl _)
  add_neg := fun a => isometric_trans (zadd_zneg a) (isometric_of_eq rfl rfl)
  mul_assoc := fun a b c => isometric_congr (fun _ => rfl) (zmul_assoc_pt a b c) (isometric_refl _)
  mul_comm := zmul_comm
  mul_one := fun a => isometric_congr (fun _ => rfl) (zmul_one_pt a) (isometric_refl _)
  mul_add := fun a b c => isometric_congr (fun _ => rfl) (zmul_zadd_pt a b c) (isometric_refl _)

/-! ## Signs and magnitudes -/

/-- `x` is `n` or `−n`. -/
def IsPM (x : Weight) (n : Nat) : Prop := Isometric x (zofNat n) ∨ Isometric x (zneg (zofNat n))

theorem isPM_def (x : Weight) (n : Nat) :
    IsPM x n = (Isometric x (zofNat n) ∨ Isometric x (zneg (zofNat n))) := rfl

/-- Every integer has a magnitude. -/
theorem exists_isPM (x : Weight) : ∃ n, IsPM x n :=
  let ⟨n, h⟩ := exists_zofNat_or_zneg (x false) (x true)
  have e : Isometric x (mkW (x false) (x true)) := isometric_of_eq rfl rfl
  ⟨n, h.elim (fun h => Or.inl (isometric_trans e h)) (fun h => Or.inr (isometric_trans e h))⟩

/-- A square is the square of the magnitude. -/
theorem zmul_self_of_isPM {x : Weight} {n : Nat} (h : IsPM x n) :
    Isometric (zmul x x) (zofNat (n * n)) :=
  h.elim
    (fun h => isometric_trans (zmul_congr h h) (zofNat_mul n n))
    (fun h => isometric_trans (zmul_congr h h) (isometric_trans
      (Ring.eqv_of_check zcring (Ring.env zcring [zofNat n]) (-Ring.v 0 * -Ring.v 0) (Ring.v 0 * Ring.v 0) rfl)
      (zofNat_mul n n)))

/-- A product has the product of the magnitudes. -/
theorem isPM_zmul {x y : Weight} {m n : Nat} (hx : IsPM x m) (hy : IsPM y n) :
    IsPM (zmul x y) (m * n) :=
  have pp : Isometric (zmul (zofNat m) (zofNat n)) (zofNat (m * n)) := zofNat_mul m n
  have np : Isometric (zmul (zneg (zofNat m)) (zofNat n)) (zneg (zofNat (m * n))) :=
    isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat m, zofNat n])
      (-Ring.v 0 * Ring.v 1) (-(Ring.v 0 * Ring.v 1)) rfl) (zneg_congr pp)
  have pn : Isometric (zmul (zofNat m) (zneg (zofNat n))) (zneg (zofNat (m * n))) :=
    isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat m, zofNat n])
      (Ring.v 0 * -Ring.v 1) (-(Ring.v 0 * Ring.v 1)) rfl) (zneg_congr pp)
  have nn : Isometric (zmul (zneg (zofNat m)) (zneg (zofNat n))) (zofNat (m * n)) :=
    isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat m, zofNat n])
      (-Ring.v 0 * -Ring.v 1) (Ring.v 0 * Ring.v 1) rfl) pp
  hx.elim
    (fun hx => hy.elim (fun hy => Or.inl (isometric_trans (zmul_congr hx hy) pp))
      (fun hy => Or.inr (isometric_trans (zmul_congr hx hy) pn)))
    (fun hx => hy.elim (fun hy => Or.inr (isometric_trans (zmul_congr hx hy) np))
      (fun hy => Or.inl (isometric_trans (zmul_congr hx hy) nn)))

/-- A doubled integer has the doubled magnitude. -/
theorem isPM_double {x : Weight} {n : Nat} (h : IsPM x n) : IsPM (zadd x x) (n + n) :=
  h.elim
    (fun h => Or.inl (isometric_trans (zadd_congr h h) (zofNat_add n n)))
    (fun h => Or.inr (isometric_trans (zadd_congr h h) (isometric_trans
      (Ring.eqv_of_check zcring (Ring.env zcring [zofNat n]) (-Ring.v 0 + -Ring.v 0) (-(Ring.v 0 + Ring.v 0)) rfl)
      (zneg_congr (zofNat_add n n)))))

/-- An integer of magnitude `0` is `0`. -/
theorem eqv_zero_of_isPM_zero {x : Weight} (h : IsPM x 0) : Isometric x (zofNat 0) :=
  h.elim id fun h => isometric_trans h (isometric_of_eq rfl rfl)

/-- An integer equal to `0` has magnitude `0`. -/
theorem isPM_zero_of_eqv_zero {x : Weight} {n : Nat} (h : IsPM x n) (h0 : Isometric x (zofNat 0)) :
    n = 0 :=
  h.elim
    (fun h => (zofNat_iso_iff n 0).1 (isometric_trans (isometric_symm h) h0))
    (fun h =>
      have e : Isometric (zneg (zofNat n)) (zofNat 0) := isometric_trans (isometric_symm h) h0
      ((e : 0 + 0 = n + 0).trans (Nat.add_zero n)).symm)

/-! ## The arithmetic in the naturals -/

theorem eq_zero_of_add_self {n : Nat} (h : n + n = 0) : n = 0 :=
  match n, h with
  | 0, _ => rfl
  | _ + 1, h => Nat.noConfusion ((Nat.succ_add _ _).symm.trans h)

/-- A natural whose square is at most `1` is `0` or `1`. -/
theorem eq_zero_or_one_of_sq_le_one : (n : Nat) → n * n ≤ 1 → n = 0 ∨ n = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | n + 2, h =>
    have h2 : 2 ≤ (n + 2) * (n + 2) :=
      Nat.le_trans (Nat.le_add_left 2 n) (Nat.le_add_left (n + 2) ((n + 2) * (n + 1)))
    absurd (Nat.le_trans h2 h) (Nat.not_succ_le_self 1)

/-- **Three squares summing to `1`**: exactly one of them is `1`, the others `0`. -/
theorem three_sq_eq_one {b c d : Nat} (h : b * b + c * c + d * d = 1) :
    (b = 1 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 1) :=
  have hb : b * b ≤ 1 := h ▸ Nat.le_trans (Nat.le_add_right _ (c * c)) (Nat.le_add_right _ (d * d))
  have hc : c * c ≤ 1 := h ▸ Nat.le_trans (Nat.le_add_left _ (b * b)) (Nat.le_add_right _ (d * d))
  have hd : d * d ≤ 1 := h ▸ Nat.le_add_left _ _
  match eq_zero_or_one_of_sq_le_one b hb, eq_zero_or_one_of_sq_le_one c hc,
    eq_zero_or_one_of_sq_le_one d hd with
  | Or.inl eb, Or.inl ec, Or.inl ed => by subst eb ec ed; exact Nat.noConfusion h
  | Or.inl eb, Or.inl ec, Or.inr ed => Or.inr (Or.inr ⟨eb, ec, ed⟩)
  | Or.inl eb, Or.inr ec, Or.inl ed => Or.inr (Or.inl ⟨eb, ec, ed⟩)
  | Or.inl eb, Or.inr ec, Or.inr ed => by subst eb ec ed; exact Nat.noConfusion (Nat.succ.inj h)
  | Or.inr eb, Or.inl ec, Or.inl ed => Or.inl ⟨eb, ec, ed⟩
  | Or.inr eb, Or.inl ec, Or.inr ed => by subst eb ec ed; exact Nat.noConfusion (Nat.succ.inj h)
  | Or.inr eb, Or.inr ec, Or.inl ed => by subst eb ec ed; exact Nat.noConfusion (Nat.succ.inj h)
  | Or.inr eb, Or.inr ec, Or.inr ed => by subst eb ec ed; exact Nat.noConfusion (Nat.succ.inj h)

/-- **The arithmetic of an integral mediator**: `a² + 1 = b² + c² + d²` with `ab = ac = ad = 0`
forces `a = 0` and exactly one of `b, c, d` to be `1`. -/
theorem mediator_nat {a b c d : Nat} (h : a * a + 1 = b * b + c * c + d * d)
    (hb : a * b = 0) (hc : a * c = 0) (hd : a * d = 0) :
    a = 0 ∧ ((b = 1 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 1 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 1)) :=
  match a, h, hb, hc, hd with
  | 0, h, _, _, _ => ⟨rfl, three_sq_eq_one ((Nat.zero_add 1).symm.trans h).symm⟩
  | a + 1, h, hb, hc, hd =>
    have eb : b = 0 := eq_zero_of_mul_eq_zero_left (Nat.zero_lt_succ a) hb
    have ec : c = 0 := eq_zero_of_mul_eq_zero_left (Nat.zero_lt_succ a) hc
    have ed : d = 0 := eq_zero_of_mul_eq_zero_left (Nat.zero_lt_succ a) hd
    by subst eb ec ed; exact Nat.noConfusion h

/-- **Integer vectors of length `1`**: `b² + c² + d² = 1` iff one component is `±1` and the
other two are `0`. -/
theorem sq_sum_eqv_one_iff (b c d : Weight) :
    Isometric (zadd (zadd (zmul b b) (zmul c c)) (zmul d d)) (zofNat 1) ↔
      (IsPM b 1 ∧ IsPM c 0 ∧ IsPM d 0) ∨ (IsPM b 0 ∧ IsPM c 1 ∧ IsPM d 0) ∨
        (IsPM b 0 ∧ IsPM c 0 ∧ IsPM d 1) := by
  have ⟨B, pb⟩ := exists_isPM b
  have ⟨C, pc⟩ := exists_isPM c
  have ⟨D, pd⟩ := exists_isPM d
  have hs : Isometric (zadd (zadd (zmul b b) (zmul c c)) (zmul d d)) (zofNat (B * B + C * C + D * D)) :=
    isometric_trans (zadd_congr (zadd_congr (zmul_self_of_isPM pb) (zmul_self_of_isPM pc))
      (zmul_self_of_isPM pd))
      (isometric_trans (zadd_congr (zofNat_add _ _) (isometric_refl _)) (zofNat_add _ _))
  constructor
  · intro h
    rcases three_sq_eq_one ((zofNat_iso_iff _ _).1 (isometric_trans (isometric_symm hs) h)) with
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · subst e1 e2 e3; exact Or.inl ⟨pb, pc, pd⟩
    · subst e1 e2 e3; exact Or.inr (Or.inl ⟨pb, pc, pd⟩)
    · subst e1 e2 e3; exact Or.inr (Or.inr ⟨pb, pc, pd⟩)
  · intro h
    have sq : ∀ {x : Weight} {n : Nat}, IsPM x n →
        Isometric (zmul x x) (zofNat (n * n)) := fun h => zmul_self_of_isPM h
    have sum : ∀ {x y z : Weight} {l m n : Nat}, IsPM x l → IsPM y m → IsPM z n →
        Isometric (zadd (zadd (zmul x x) (zmul y y)) (zmul z z)) (zofNat (l * l + m * m + n * n)) :=
      fun hx hy hz => isometric_trans (zadd_congr (zadd_congr (sq hx) (sq hy)) (sq hz))
        (isometric_trans (zadd_congr (zofNat_add _ _) (isometric_refl _)) (zofNat_add _ _))
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact sum h1 h2 h3
    · exact sum h1 h2 h3
    · exact sum h1 h2 h3

/-! ## Integral quaternions -/

/-- Quaternions `a + b i + c j + d k` with integer components. -/
abbrev ZQuat : Type := NumberTheory.Quad Weight

namespace ZQuat

/-- Componentwise equality. -/
def Eqv (x y : ZQuat) : Prop :=
  Isometric x.a y.a ∧ Isometric x.b y.b ∧ Isometric x.c y.c ∧ Isometric x.d y.d

theorem eqv_def (x y : ZQuat) :
    Eqv x y = (Isometric x.a y.a ∧ Isometric x.b y.b ∧ Isometric x.c y.c ∧ Isometric x.d y.d) := rfl

def one : ZQuat := ⟨zofNat 1, zofNat 0, zofNat 0, zofNat 0⟩
def i : ZQuat := ⟨zofNat 0, zofNat 1, zofNat 0, zofNat 0⟩
def j : ZQuat := ⟨zofNat 0, zofNat 0, zofNat 1, zofNat 0⟩
def k : ZQuat := ⟨zofNat 0, zofNat 0, zofNat 0, zofNat 1⟩
def neg (x : ZQuat) : ZQuat := NumberTheory.Quad.hneg zneg x
/-- Hamilton's product. -/
def mul (x y : ZQuat) : ZQuat := NumberTheory.Quad.hmul zadd zmul zneg x y

theorem eqv_refl (x : ZQuat) : Eqv x x :=
  ⟨isometric_refl _, isometric_refl _, isometric_refl _, isometric_refl _⟩
theorem eqv_symm {x y : ZQuat} (h : Eqv x y) : Eqv y x :=
  ⟨isometric_symm h.1, isometric_symm h.2.1, isometric_symm h.2.2.1, isometric_symm h.2.2.2⟩
theorem eqv_trans {x y z : ZQuat} (h₁ : Eqv x y) (h₂ : Eqv y z) : Eqv x z :=
  ⟨isometric_trans h₁.1 h₂.1, isometric_trans h₁.2.1 h₂.2.1, isometric_trans h₁.2.2.1 h₂.2.2.1,
   isometric_trans h₁.2.2.2 h₂.2.2.2⟩

theorem mul_congr {x x' y y' : ZQuat} (hx : Eqv x x') (hy : Eqv y y') :
    Eqv (mul x y) (mul x' y') :=
  have ⟨ha, hb, hc, hd⟩ := hx
  have ⟨ka, kb, kc, kd⟩ := hy
  ⟨zadd_congr (zadd_congr (zadd_congr (zmul_congr ha ka)
      (zneg_congr (zmul_congr hb kb))) (zneg_congr (zmul_congr hc kc)))
      (zneg_congr (zmul_congr hd kd)),
   zadd_congr (zadd_congr (zadd_congr (zmul_congr ha kb) (zmul_congr hb ka))
      (zmul_congr hc kd)) (zneg_congr (zmul_congr hd kc)),
   zadd_congr (zadd_congr (zadd_congr (zmul_congr ha kc)
      (zneg_congr (zmul_congr hb kd))) (zmul_congr hc ka)) (zmul_congr hd kb),
   zadd_congr (zadd_congr (zadd_congr (zmul_congr ha kd) (zmul_congr hb kc))
      (zneg_congr (zmul_congr hc kb))) (zmul_congr hd ka)⟩

/-- The six units `±i, ±j, ±k`. -/
def IsAxisUnit (q : ZQuat) : Prop :=
  Eqv q i ∨ Eqv q (neg i) ∨ Eqv q j ∨ Eqv q (neg j) ∨ Eqv q k ∨ Eqv q (neg k)

theorem isAxisUnit_def (q : ZQuat) : IsAxisUnit q =
    (Eqv q i ∨ Eqv q (neg i) ∨ Eqv q j ∨ Eqv q (neg j) ∨ Eqv q k ∨ Eqv q (neg k)) := rfl

/-- Each of the six squares to `−1`. -/
theorem i_mul_i : Eqv (mul i i) (neg one) := ⟨rfl, rfl, rfl, rfl⟩
theorem neg_i_mul_neg_i : Eqv (mul (neg i) (neg i)) (neg one) := ⟨rfl, rfl, rfl, rfl⟩
theorem j_mul_j : Eqv (mul j j) (neg one) := ⟨rfl, rfl, rfl, rfl⟩
theorem neg_j_mul_neg_j : Eqv (mul (neg j) (neg j)) (neg one) := ⟨rfl, rfl, rfl, rfl⟩
theorem k_mul_k : Eqv (mul k k) (neg one) := ⟨rfl, rfl, rfl, rfl⟩
theorem neg_k_mul_neg_k : Eqv (mul (neg k) (neg k)) (neg one) := ⟨rfl, rfl, rfl, rfl⟩

/-- The components of a square: `q² = (a² − b² − c² − d²) + 2a(b i + c j + d k)`. -/
theorem mul_self_components (q : ZQuat) :
    Isometric (mul q q).b (zadd (zmul q.a q.b) (zmul q.a q.b)) ∧
    Isometric (mul q q).c (zadd (zmul q.a q.c) (zmul q.a q.c)) ∧
    Isometric (mul q q).d (zadd (zmul q.a q.d) (zmul q.a q.d)) :=
  ⟨Ring.eqv_of_check zcring (Ring.env zcring [q.a, q.b, q.c, q.d])
     (Ring.v 0 * Ring.v 1 + Ring.v 1 * Ring.v 0 + Ring.v 2 * Ring.v 3 + -(Ring.v 3 * Ring.v 2))
     (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) rfl,
   Ring.eqv_of_check zcring (Ring.env zcring [q.a, q.b, q.c, q.d])
     (Ring.v 0 * Ring.v 2 + -(Ring.v 1 * Ring.v 3) + Ring.v 2 * Ring.v 0 + Ring.v 3 * Ring.v 1)
     (Ring.v 0 * Ring.v 2 + Ring.v 0 * Ring.v 2) rfl,
   Ring.eqv_of_check zcring (Ring.env zcring [q.a, q.b, q.c, q.d])
     (Ring.v 0 * Ring.v 3 + Ring.v 1 * Ring.v 2 + -(Ring.v 2 * Ring.v 1) + Ring.v 3 * Ring.v 0)
     (Ring.v 0 * Ring.v 3 + Ring.v 0 * Ring.v 3) rfl⟩

/-- `x − y − z − w = −1` gives `x + 1 = y + z + w`. -/
theorem real_part_move (x y z w : Weight)
    (h : Isometric (zadd (zadd (zadd x (zneg y)) (zneg z)) (zneg w)) (zneg (zofNat 1))) :
    Isometric (zadd x (zofNat 1)) (zadd (zadd y z) w) :=
  isometric_trans
    (Ring.eqv_of_check zcring (Ring.env zcring [x, y, z, w, zofNat 1])
      (Ring.v 0 + Ring.v 4) (Ring.v 0 + -Ring.v 1 + -Ring.v 2 + -Ring.v 3 + Ring.v 4 + (Ring.v 1 + Ring.v 2 + Ring.v 3)) rfl)
    (isometric_trans (zadd_congr (zadd_congr h (isometric_refl (zofNat 1))) (isometric_refl _))
      (Ring.eqv_of_check zcring (Ring.env zcring [y, z, w, zofNat 1])
        (-Ring.v 3 + Ring.v 3 + (Ring.v 0 + Ring.v 1 + Ring.v 2)) (Ring.v 0 + Ring.v 1 + Ring.v 2) rfl))

/-- An integer of magnitude `1` gives `±` the unit. -/
theorem axis_of_isPM {x y z w : Weight} (ha : IsPM x 0) (hb : IsPM y 1) (hc : IsPM z 0) (hd : IsPM w 0) :
    Eqv ⟨x, y, z, w⟩ i ∨ Eqv ⟨x, y, z, w⟩ (neg i) :=
  have a0 := eqv_zero_of_isPM_zero ha
  have c0 := eqv_zero_of_isPM_zero hc
  have d0 := eqv_zero_of_isPM_zero hd
  have z' : ∀ {u : Weight}, Isometric u (zofNat 0) → Isometric u (zneg (zofNat 0)) :=
    fun h => isometric_trans h (isometric_of_eq rfl rfl)
  hb.elim (fun h => Or.inl ⟨a0, h, c0, d0⟩) (fun h => Or.inr ⟨z' a0, h, z' c0, z' d0⟩)

/-- **The integral mediators are `±i, ±j, ±k`**: an integral quaternion squares to `−1` exactly
when it is one of the six units on the axes. -/
theorem mul_self_eqv_neg_one_iff (q : ZQuat) : Eqv (mul q q) (neg one) ↔ IsAxisUnit q := by
  constructor
  · intro h
    have ⟨hb, hc, hd⟩ := mul_self_components q
    have ⟨A, pa⟩ := exists_isPM q.a
    have ⟨B, pb⟩ := exists_isPM q.b
    have ⟨C, pc⟩ := exists_isPM q.c
    have ⟨D, pd⟩ := exists_isPM q.d
    have h0 : ∀ {u : Weight}, Isometric u (zneg (zofNat 0)) → Isometric u (zofNat 0) :=
      fun h => isometric_trans h (isometric_of_eq rfl rfl)
    have eB : A * B = 0 := eq_zero_of_add_self
      (isPM_zero_of_eqv_zero (isPM_double (isPM_zmul pa pb)) (h0 (isometric_trans (isometric_symm hb) h.2.1)))
    have eC : A * C = 0 := eq_zero_of_add_self
      (isPM_zero_of_eqv_zero (isPM_double (isPM_zmul pa pc)) (h0 (isometric_trans (isometric_symm hc) h.2.2.1)))
    have eD : A * D = 0 := eq_zero_of_add_self
      (isPM_zero_of_eqv_zero (isPM_double (isPM_zmul pa pd)) (h0 (isometric_trans (isometric_symm hd) h.2.2.2)))
    have hr := real_part_move _ _ _ _ h.1
    have hn : Isometric (zofNat (A * A + 1)) (zofNat (B * B + C * C + D * D)) :=
      isometric_trans (isometric_symm (zofNat_add _ _))
        (isometric_trans (zadd_congr (isometric_symm (zmul_self_of_isPM pa)) (isometric_refl _))
          (isometric_trans hr
            (isometric_trans (zadd_congr (zadd_congr (zmul_self_of_isPM pb) (zmul_self_of_isPM pc))
              (zmul_self_of_isPM pd))
              (isometric_trans (zadd_congr (zofNat_add _ _) (isometric_refl _)) (zofNat_add _ _)))))
    have ⟨eA, cases⟩ := mediator_nat ((zofNat_iso_iff _ _).1 hn) eB eC eD
    subst eA
    cases q with
    | mk a b c d =>
      rcases cases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · subst e1 e2 e3
        exact (axis_of_isPM pa pb pc pd).elim Or.inl (fun h => Or.inr (Or.inl h))
      · subst e1 e2 e3
        have hb0 := eqv_zero_of_isPM_zero pb
        have hd0 := eqv_zero_of_isPM_zero pd
        have z' : ∀ {u : Weight}, Isometric u (zofNat 0) → Isometric u (zneg (zofNat 0)) :=
          fun h => isometric_trans h (isometric_of_eq rfl rfl)
        exact pc.elim (fun h => Or.inr (Or.inr (Or.inl ⟨eqv_zero_of_isPM_zero pa, hb0, h, hd0⟩)))
          (fun h => Or.inr (Or.inr (Or.inr (Or.inl
            ⟨z' (eqv_zero_of_isPM_zero pa), z' hb0, h, z' hd0⟩))))
      · subst e1 e2 e3
        have hb0 := eqv_zero_of_isPM_zero pb
        have hc0 := eqv_zero_of_isPM_zero pc
        have z' : ∀ {u : Weight}, Isometric u (zofNat 0) → Isometric u (zneg (zofNat 0)) :=
          fun h => isometric_trans h (isometric_of_eq rfl rfl)
        exact pd.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eqv_zero_of_isPM_zero pa, hb0, hc0, h⟩)))))
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨z' (eqv_zero_of_isPM_zero pa), z' hb0, z' hc0, h⟩)))))
  · intro h
    rcases h with h | h | h | h | h | h
    · exact eqv_trans (mul_congr h h) i_mul_i
    · exact eqv_trans (mul_congr h h) neg_i_mul_neg_i
    · exact eqv_trans (mul_congr h h) j_mul_j
    · exact eqv_trans (mul_congr h h) neg_j_mul_neg_j
    · exact eqv_trans (mul_congr h h) k_mul_k
    · exact eqv_trans (mul_congr h h) neg_k_mul_neg_k

end ZQuat

/-! ## In the real quaternions -/

/-- The integers in the reals (`Circle.intR`, module 50) respect and reflect equality. -/
theorem intR_eqv_iff (x y : Weight) : Real.Eqv (Circle.intR x) (Circle.intR y) ↔ Isometric x y :=
  (Real.ofRat_eqv_iff _ _).trans (SFrac.ofInt_eqv_iff x y)

theorem intR_zadd (x y : Weight) :
    Real.Eqv (Circle.intR (zadd x y)) (Real.add (Circle.intR x) (Circle.intR y)) :=
  Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 (SFrac.ofInt_zadd x y)) (Real.ofRat_add _ _)

theorem intR_zmul (x y : Weight) :
    Real.Eqv (Circle.intR (zmul x y)) (Real.mul (Circle.intR x) (Circle.intR y)) :=
  Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (SFrac.dyad_mul x y 0 0))) (Real.ofRat_mul _ _)

theorem intR_zneg (x : Weight) : Real.Eqv (Circle.intR (zneg x)) (Real.neg (Circle.intR x)) :=
  Real.eqv_symm (Circle.ofRat_neg _)

theorem intR_zero : Real.Eqv (Circle.intR (zofNat 0)) Real.zero :=
  (Real.ofRat_eqv_iff _ _).2 (Circle.dyad_zero 0)

theorem intR_one : Real.Eqv (Circle.intR (zofNat 1)) Real.one :=
  (Real.ofRat_eqv_iff _ _).2 (Circle.dyad_one 0)

namespace ZQuat

/-- An integral quaternion as a real quaternion. -/
def toQuat (q : ZQuat) : NumberTheory.Quat :=
  ⟨Circle.intR q.a, Circle.intR q.b, Circle.intR q.c, Circle.intR q.d⟩

theorem toQuat_def (q : ZQuat) :
    toQuat q = ⟨Circle.intR q.a, Circle.intR q.b, Circle.intR q.c, Circle.intR q.d⟩ := rfl

/-- `toQuat` respects and reflects equality. -/
theorem toQuat_eqv_iff (x y : ZQuat) : NumberTheory.Quat.Eqv (toQuat x) (toQuat y) ↔ Eqv x y :=
  ⟨fun ⟨ha, hb, hc, hd⟩ => ⟨(intR_eqv_iff _ _).1 ha, (intR_eqv_iff _ _).1 hb, (intR_eqv_iff _ _).1 hc,
      (intR_eqv_iff _ _).1 hd⟩,
   fun ⟨ha, hb, hc, hd⟩ => ⟨(intR_eqv_iff _ _).2 ha, (intR_eqv_iff _ _).2 hb, (intR_eqv_iff _ _).2 hc,
      (intR_eqv_iff _ _).2 hd⟩⟩

/-- `toQuat` turns Hamilton's product of integral quaternions into that of real quaternions. -/
theorem toQuat_mul (x y : ZQuat) :
    NumberTheory.Quat.Eqv (toQuat (mul x y)) (NumberTheory.Quat.mul (toQuat x) (toQuat y)) :=
  have A : ∀ u v : Weight, Real.Eqv (Circle.intR (zadd u v)) (Real.add (Circle.intR u) (Circle.intR v)) :=
    intR_zadd
  have M : ∀ u v : Weight, Real.Eqv (Circle.intR (zmul u v)) (Real.mul (Circle.intR u) (Circle.intR v)) :=
    intR_zmul
  have Nm : ∀ u v : Weight,
      Real.Eqv (Circle.intR (zneg (zmul u v))) (Real.neg (Real.mul (Circle.intR u) (Circle.intR v))) :=
    fun u v => Real.eqv_trans (intR_zneg _) (Real.neg_congr (M u v))
  ⟨Real.eqv_trans (A _ _) (Real.add_congr (Real.eqv_trans (A _ _) (Real.add_congr
      (Real.eqv_trans (A _ _) (Real.add_congr (M _ _) (Nm _ _))) (Nm _ _))) (Nm _ _)),
   Real.eqv_trans (A _ _) (Real.add_congr (Real.eqv_trans (A _ _) (Real.add_congr
      (Real.eqv_trans (A _ _) (Real.add_congr (M _ _) (M _ _))) (M _ _))) (Nm _ _)),
   Real.eqv_trans (A _ _) (Real.add_congr (Real.eqv_trans (A _ _) (Real.add_congr
      (Real.eqv_trans (A _ _) (Real.add_congr (M _ _) (Nm _ _))) (M _ _))) (M _ _)),
   Real.eqv_trans (A _ _) (Real.add_congr (Real.eqv_trans (A _ _) (Real.add_congr
      (Real.eqv_trans (A _ _) (Real.add_congr (M _ _) (M _ _))) (Nm _ _))) (M _ _))⟩

theorem toQuat_neg_one :
    NumberTheory.Quat.Eqv (toQuat (neg one)) (NumberTheory.Quat.neg NumberTheory.Quat.one) :=
  have h1 : Real.Eqv (Circle.intR (zneg (zofNat 1))) (Real.neg Real.one) :=
    Real.eqv_trans (intR_zneg (zofNat 1)) (Real.neg_congr intR_one)
  have h0 : Real.Eqv (Circle.intR (zneg (zofNat 0))) (Real.neg Real.zero) :=
    Real.eqv_trans (intR_zneg (zofNat 0)) (Real.neg_congr intR_zero)
  ⟨h1, h0, h0, h0⟩

/-- **The integral mediators of the real quaternions are `±i, ±j, ±k`**: a quaternion with integer
components squares to `−1` exactly when it is one of the six units on the axes. -/
theorem toQuat_mul_self_eqv_neg_one_iff (q : ZQuat) :
    NumberTheory.Quat.Eqv (NumberTheory.Quat.mul (toQuat q) (toQuat q))
        (NumberTheory.Quat.neg NumberTheory.Quat.one) ↔ IsAxisUnit q :=
  Iff.trans
    ⟨fun h => (toQuat_eqv_iff _ _).1 (NumberTheory.Quat.eqv_trans (toQuat_mul q q)
        (NumberTheory.Quat.eqv_trans h (NumberTheory.Quat.eqv_symm toQuat_neg_one))),
     fun h => NumberTheory.Quat.eqv_trans (NumberTheory.Quat.eqv_symm (toQuat_mul q q))
        (NumberTheory.Quat.eqv_trans ((toQuat_eqv_iff _ _).2 h) toQuat_neg_one)⟩
    (mul_self_eqv_neg_one_iff q)

/-- **The integer points of the mediator sphere** (module 45: the mediators of `ℍ` are the unit
imaginary quaternions) are the six units `±i, ±j, ±k`. -/
theorem unitImag_toQuat_iff (q : ZQuat) : Quat.UnitImag (toQuat q) ↔ IsAxisUnit q :=
  (Quat.mul_self_eqv_neg_one_iff (toQuat q)).symm.trans (toQuat_mul_self_eqv_neg_one_iff q)

end ZQuat

end Geometry



