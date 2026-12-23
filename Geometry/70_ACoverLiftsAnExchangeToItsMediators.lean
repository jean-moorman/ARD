import Geometry.«69_TheJitterbugsMomentsAreReal»

/-!
# 70 — A cover lifts an exchange to its mediators

(Title and reading approved by the author 2026-12-23: the points over a turn are its mediators, and a cover lifts
an exchange to them. First module of "covers as mediators".) No axioms.

The map `z ↦ zⁿ` wraps the phase circle `n` times around itself.

* **Each fibre is a cover with `n` points** (`Cover.fibre`): for every `b` on the circle and `n > 0` there is a `w` with
  `wⁿ = b`, and the points with `n`-th power `b` are exactly `w e(k/n)` for `k < n`, all different: the
  naturals below `n` of module 18. The case `b = 1` is `Cover.root_iff`, `Cover.root_unique`.
* **The fibres of the doubling are the mediators** (`Cover.mediators_are_fibre`): turning by `m` is an act mediator
  of turning by `b` (module 30) iff `m` lies over `b` under `z ↦ z²`. So each turn is mediated by exactly two turns of the
  circle (other maps, such as conjugation for the turn by `1`, can mediate too: `Cover.conj_mediates_one`), and the half turn exchanges them (`Cover.two_mediators`).
* **The cover lifts the turn to its mediator** (`Cover.lift_iff`): turning by `m` upstairs covers turning by `b`
  downstairs iff `m` mediates `b`. For the half turn: the quarter turn upstairs covers the half turn downstairs, and
  the half turn upstairs covers the turn that does nothing (`Cover.halfTurn_lift`).
* **The same for space** (`Cover.rot_fibre`): the unit quaternions over the rotation by `q` are exactly `q` and `−q`
  (module 68), exchanged by `−1`; and the half turn of space about the axis `i` has the mediator `i` upstairs squaring to
  that exchange (`Cover.spin_half`).
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Circle

namespace Cover

/-! ## The `n`-th power on angles -/

/-- `k/n` as a real. -/
def frac (k n : Nat) (hn : 0 < n) : Real := Real.ofRat ⟨zofNat k, n, hn⟩

/-- `n · x`, by adding. -/
def mulN (x : Real) : Nat → Real
  | 0 => Real.zero
  | n + 1 => Real.add (mulN x n) x

theorem mulN_congr {x y : Real} (h : Real.Eqv x y) : ∀ n, Real.Eqv (mulN x n) (mulN y n)
  | 0 => Real.eqv_refl _
  | n + 1 => Real.add_congr (mulN_congr h n) h

/-- `e(θ)ⁿ = e(n θ)`. -/
theorem pow_cexpR (θ : Real) : ∀ n, Cpx.Eqv (pow (cexpR θ) n) (cexpR (mulN θ n))
  | 0 => Cpx.eqv_symm cexpR_zero
  | n + 1 => Cpx.eqv_trans (Cpx.mul_congr (pow_cexpR θ n) (Cpx.eqv_refl _)) (Cpx.eqv_symm (cexpR_add _ _))

theorem mulN_ofRat (p : SFrac) : ∀ n, Real.Eqv (mulN (Real.ofRat p) n) (Real.ofRat (SFrac.mul (SFrac.ofInt (zofNat n)) p))
  | 0 => (Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [p]) (0 * Ring.v 0) 0 rfl))
  | n + 1 => by
    refine Real.eqv_trans (Real.add_congr (mulN_ofRat p n) (Real.eqv_refl _)) (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _)) ?_)
    refine (Real.ofRat_eqv_iff _ _).2 ?_
    have e : SFrac.Eqv (SFrac.ofInt (zofNat (n + 1))) (SFrac.add (SFrac.ofInt (zofNat n)) SFrac.one) :=
      SFrac.eqv_trans ((SFrac.ofInt_eqv_iff _ _).2 (isometric_symm (zofNat_add n 1))) (SFrac.ofInt_zadd _ _)
    exact SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.ofInt (zofNat n), p])
      (Ring.v 0 * Ring.v 1 + Ring.v 1) ((Ring.v 0 + 1) * Ring.v 1) rfl) (SFrac.mul_congr (SFrac.eqv_symm e) (SFrac.eqv_refl _))

/-- `n · (k/n) = k`. -/
theorem mulN_frac (k n : Nat) (hn : 0 < n) : Real.Eqv (mulN (frac k n hn) n) (intR (zofNat k)) :=
  Real.eqv_trans (mulN_ofRat _ n) ((Real.ofRat_eqv_iff _ _).2 (by
    show (n * k + 0 * 0) * 1 + (0 * (1 * n)) = (n * 0 + 0 * k) * 1 + k * (1 * n)
    exact Squares.nat_eq_of_check (Squares.nenv [n, k]) ((Ring.v 0 * Ring.v 1 + 0 * 0) * 1 + (0 * (1 * Ring.v 0)))
      ((Ring.v 0 * 0 + 0 * Ring.v 1) * 1 + Ring.v 1 * (1 * Ring.v 0)) rfl rfl rfl))

/-- Multiplying by `n > 0` reflects equality. -/
theorem mulN_inj {x y : Real} {n : Nat} (hn : 0 < n) (h : Real.Eqv (mulN x n) (mulN y n)) : Real.Eqv x y := by
  have m : ∀ (z : Real) (k : Nat), Real.Eqv (mulN z k) (Real.mul (mulN Real.one k) z) := by
    intro z k
    induction k with
    | zero => exact Real.eqv_symm (Ring.CRing.zero_mul Real.cring z)
    | succ k ih =>
      exact Real.eqv_trans (Real.add_congr ih (Real.eqv_refl z))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [mulN Real.one k, z]) (Ring.v 0 * Ring.v 1 + Ring.v 1) ((Ring.v 0 + 1) * Ring.v 1) rfl)
  have u : Real.Eqv (Real.mul (mulN Real.one n) (frac 1 n hn)) Real.one :=
    Real.eqv_trans (Real.eqv_symm (m (frac 1 n hn) n)) (Real.eqv_trans (mulN_frac 1 n hn) intR_one)
  have t : ∀ z : Real, Real.Eqv z (Real.mul (frac 1 n hn) (mulN z n)) := fun z =>
    Real.eqv_symm (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (m z n))
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [frac 1 n hn, mulN Real.one n, z])
        (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * Ring.v 0 * Ring.v 2) rfl)
        (Real.eqv_trans (Real.mul_congr u (Real.eqv_refl z)) (Ring.CRing.one_mul Real.cring z))))
  exact Real.eqv_trans (t x) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) h) (Real.eqv_symm (t y)))

theorem mulN_add (x y : Real) : ∀ n, Real.Eqv (mulN (Real.add x y) n) (Real.add (mulN x n) (mulN y n))
  | 0 => Real.eqv_symm (Real.add_zero _)
  | n + 1 => Real.eqv_trans (Real.add_congr (mulN_add x y n) (Real.eqv_refl _))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [mulN x n, mulN y n, x, y])
        ((Ring.v 0 + Ring.v 1) + (Ring.v 2 + Ring.v 3)) ((Ring.v 0 + Ring.v 2) + (Ring.v 1 + Ring.v 3)) rfl)

theorem mulN_intR (K : Weight) : ∀ n, Real.Eqv (mulN (intR K) n) (intR (zmul (zofNat n) K))
  | 0 => Real.eqv_symm (Real.eqv_trans ((intR_eqv_iff _ _).2 (Ring.eqv_of_check zcring (Ring.env zcring [K]) (0 * Ring.v 0) 0 rfl)) intR_zero)
  | n + 1 => Real.eqv_trans (Real.add_congr (mulN_intR K n) (Real.eqv_refl _)) (Real.eqv_trans (Real.eqv_symm (intR_zadd _ _))
      ((intR_eqv_iff _ _).2 (isometric_trans (Ring.eqv_of_check zcring (Ring.env zcring [zofNat n, K])
        (Ring.v 0 * Ring.v 1 + Ring.v 1) ((Ring.v 0 + 1) * Ring.v 1) rfl) (zmul_congr (zofNat_add n 1) (isometric_refl _)))))

/-! ## Division with remainder, for the integers -/

/-- Every integer is `n q + r` with `r < n`. -/
theorem int_div (K : Weight) {n : Nat} (hn : 0 < n) :
    ∃ (q : Weight) (r : Nat), r < n ∧ Isometric K (zadd (zmul (zofNat n) q) (zofNat r)) := by
  -- `K = a − b`; add a multiple of `n` above `b`
  obtain ⟨m, hm⟩ : ∃ m, K false + n * K true = K true + m := by
    obtain ⟨c, hc⟩ := Nat.le.dest (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (K true)).symm)
      (Nat.mul_le_mul hn (Nat.le_refl (K true)))) (Nat.le_add_left (n * K true) (K false)))
    exact ⟨c, hc.symm⟩
  obtain ⟨q, r, e, hr⟩ := div_mod_exists m hn
  refine ⟨fun b => cond b (K true) q, r, hr, ?_⟩
  show K false + ((n * K true + 0 * q) + 0) = K true + ((n * q + 0 * K true) + r)
  rw [e] at hm
  have h1 : K false + ((n * K true + 0 * q) + 0) = K false + n * K true :=
    Squares.nat_eq_of_check (Squares.nenv [K false, n, K true, q]) (Ring.v 0 + ((Ring.v 1 * Ring.v 2 + 0 * Ring.v 3) + 0))
      (Ring.v 0 + Ring.v 1 * Ring.v 2) rfl rfl rfl
  have h2 : K true + ((n * q + 0 * K true) + r) = K true + (n * q + r) :=
    Squares.nat_eq_of_check (Squares.nenv [K true, n, q, r]) (Ring.v 0 + ((Ring.v 1 * Ring.v 2 + 0 * Ring.v 0) + Ring.v 3))
      (Ring.v 0 + (Ring.v 1 * Ring.v 2 + Ring.v 3)) rfl rfl rfl
  exact h1.trans (hm.trans h2.symm)

/-! ## The fibre over `1`: the `n`-th roots of unity -/

/-- `e(k/n)`. -/
def root (k n : Nat) (hn : 0 < n) : Cpx := cexpR (frac k n hn)

theorem root_onCircle (k n : Nat) (hn : 0 < n) : Quat.OnCircle (root k n hn) := cexpR_onCircle _

theorem root_pow (k n : Nat) (hn : 0 < n) : Cpx.Eqv (pow (root k n hn) n) Cpx.one :=
  Cpx.eqv_trans (pow_cexpR _ n) (Cpx.eqv_trans (cexpR_congr (mulN_frac k n hn)) (cexpR_intR _))

/-- **The points of the circle with `n`-th power `1` are the `e(k/n)`, `k < n`.** -/
theorem root_iff {z : Cpx} (hz : Quat.OnCircle z) {n : Nat} (hn : 0 < n) :
    Cpx.Eqv (pow z n) Cpx.one ↔ ∃ k, k < n ∧ Cpx.Eqv z (root k n hn) := by
  constructor
  · intro h
    obtain ⟨θ, hθ⟩ := cexpR_onto hz
    have h1 : Cpx.Eqv (cexpR (mulN θ n)) Cpx.one :=
      Cpx.eqv_trans (Cpx.eqv_symm (pow_cexpR θ n)) (Cpx.eqv_trans (pow_congr hθ n) h)
    obtain ⟨K, hK⟩ := (cexpR_eqv_one_iff _).1 h1
    obtain ⟨q, r, hr, e⟩ := int_div K hn
    refine ⟨r, hr, Cpx.eqv_trans (Cpx.eqv_symm hθ) ?_⟩
    have hs : Real.Eqv θ (Real.add (intR q) (frac r n hn)) := mulN_inj hn (Real.eqv_trans hK
      (Real.eqv_trans ((intR_eqv_iff _ _).2 e) (Real.eqv_trans (intR_zadd _ _) (Real.eqv_symm
        (Real.eqv_trans (mulN_add _ _ n) (Real.add_congr (mulN_intR q n) (mulN_frac r n hn)))))))
    exact Cpx.eqv_trans (cexpR_congr hs) (Cpx.eqv_trans (cexpR_add _ _)
      (Cpx.eqv_trans (Cpx.mul_congr (cexpR_intR q) (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _)))
  · intro ⟨k, _, h⟩
    exact Cpx.eqv_trans (pow_congr h n) (root_pow k n hn)

/-- **They are all different.** -/
theorem root_unique {j k n : Nat} (hn : 0 < n) (hj : j < n) (hk : k < n) (h : Cpx.Eqv (root j n hn) (root k n hn)) : j = k := by
  obtain ⟨M, hM⟩ := (cexpR_eqv_iff _ _).1 h
  have h1 : Real.Eqv (frac j n hn) (Real.add (intR M) (frac k n hn)) :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [frac j n hn, frac k n hn]) (Ring.v 0) ((Ring.v 0 + -Ring.v 1) + Ring.v 1) rfl)
      (Real.add_congr hM (Real.eqv_refl _))
  have h2 : Real.Eqv (intR (zofNat j)) (intR (zadd (zmul (zofNat n) M) (zofNat k))) :=
    Real.eqv_trans (Real.eqv_symm (mulN_frac j n hn)) (Real.eqv_trans (mulN_congr h1 n)
      (Real.eqv_trans (mulN_add _ _ n) (Real.eqv_trans (Real.add_congr (mulN_intR M n) (mulN_frac k n hn)) (Real.eqv_symm (intR_zadd _ _)))))
  have h3 : j + ((n * M true + 0 * M false) + 0) = 0 + ((n * M false + 0 * M true) + k) := (intR_eqv_iff _ _).1 h2
  have e1 : j + ((n * M true + 0 * M false) + 0) = n * M true + j :=
    Squares.nat_eq_of_check (Squares.nenv [j, n, M true, M false]) (Ring.v 0 + ((Ring.v 1 * Ring.v 2 + 0 * Ring.v 3) + 0))
      (Ring.v 1 * Ring.v 2 + Ring.v 0) rfl rfl rfl
  have e2 : 0 + ((n * M false + 0 * M true) + k) = n * M false + k :=
    Squares.nat_eq_of_check (Squares.nenv [k, n, M true, M false]) (0 + ((Ring.v 1 * Ring.v 3 + 0 * Ring.v 2) + Ring.v 0))
      (Ring.v 1 * Ring.v 3 + Ring.v 0) rfl rfl rfl
  exact (div_mod_unique (e1.symm.trans (h3.trans e2)) hj hk).2

/-! ## Every fibre -/

/-- Every point of the circle is an `n`-th power. -/
theorem exists_over {b : Cpx} (hb : Quat.OnCircle b) {n : Nat} (hn : 0 < n) :
    ∃ w, Quat.OnCircle w ∧ Cpx.Eqv (pow w n) b := by
  obtain ⟨β, hβ⟩ := cexpR_onto hb
  let x := Real.mul (frac 1 n hn) β
  refine ⟨cexpR x, cexpR_onCircle _, Cpx.eqv_trans (pow_cexpR _ n) (Cpx.eqv_trans (cexpR_congr ?_) hβ)⟩
  have m : ∀ k, Real.Eqv (mulN x k) (Real.mul (mulN (frac 1 n hn) k) β) := by
    intro k
    induction k with
    | zero => exact Real.eqv_symm (Ring.CRing.zero_mul Real.cring β)
    | succ k ih =>
      exact Real.eqv_trans (Real.add_congr ih (Real.eqv_refl _))
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [mulN (frac 1 n hn) k, frac 1 n hn, β])
          (Ring.v 0 * Ring.v 2 + Ring.v 1 * Ring.v 2) ((Ring.v 0 + Ring.v 1) * Ring.v 2) rfl)
  exact Real.eqv_trans (m n) (Real.eqv_trans (Real.mul_congr (Real.eqv_trans (mulN_frac 1 n hn) intR_one) (Real.eqv_refl β))
    (Ring.CRing.one_mul Real.cring β))

theorem mul_conj_one {w : Cpx} (hw : Quat.OnCircle w) : Cpx.Eqv (Cpx.mul w (conj w)) Cpx.one :=
  Cpx.eqv_trans (Cpx.mul_comm _ _) (conj_mul_self_eqv_one hw)

/-- `v = w (w̄ v)` for `w` on the circle. -/
theorem split_by {w : Cpx} (hw : Quat.OnCircle w) (v : Cpx) : Cpx.Eqv v (Cpx.mul w (Cpx.mul (conj w) v)) :=
  Cpx.eqv_symm (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc _ _ _))
    (Cpx.eqv_trans (Cpx.mul_congr (mul_conj_one hw) (Cpx.eqv_refl v)) (Ring.CRing.one_mul Cpx.cring v)))

theorem cancel_left {w u v : Cpx} (hw : Quat.OnCircle w) (h : Cpx.Eqv (Cpx.mul w u) (Cpx.mul w v)) : Cpx.Eqv u v :=
  have t : ∀ x, Cpx.Eqv (Cpx.mul (conj w) (Cpx.mul w x)) x := fun x =>
    Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc _ _ _))
      (Cpx.eqv_trans (Cpx.mul_congr (conj_mul_self_eqv_one hw) (Cpx.eqv_refl x)) (Ring.CRing.one_mul Cpx.cring x))
  Cpx.eqv_trans (Cpx.eqv_symm (t u)) (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) h) (t v))

/-- **Each fibre of `z ↦ zⁿ` has exactly `n` points**: over any `b` lies some `w`, and the points over `b` are the
`w e(k/n)`, each for exactly one `k < n`. -/
theorem fibre {b : Cpx} (hb : Quat.OnCircle b) {n : Nat} (hn : 0 < n) :
    ∃ w, Quat.OnCircle w ∧ Cpx.Eqv (pow w n) b ∧
      (∀ v, Quat.OnCircle v → (Cpx.Eqv (pow v n) b ↔ ∃ k, k < n ∧ Cpx.Eqv v (Cpx.mul w (root k n hn)))) ∧
      ∀ j k, j < n → k < n → Cpx.Eqv (Cpx.mul w (root j n hn)) (Cpx.mul w (root k n hn)) → j = k := by
  obtain ⟨w, hw, hwb⟩ := exists_over hb hn
  refine ⟨w, hw, hwb, fun v hv => ⟨fun h => ?_, fun ⟨k, _, hk⟩ => ?_⟩, fun j k hj hk h => root_unique hn hj hk (cancel_left hw h)⟩
  · have hu : Quat.OnCircle (Cpx.mul (conj w) v) := onCircle_mul (conj_onCircle hw) hv
    have h1 : Cpx.Eqv (Cpx.mul (pow w n) (pow (Cpx.mul (conj w) v) n)) (Cpx.mul (pow w n) Cpx.one) :=
      Cpx.eqv_trans (Cpx.eqv_symm (mul_pow _ _ n)) (Cpx.eqv_trans (pow_congr (Cpx.eqv_symm (split_by hw v)) n)
        (Cpx.eqv_trans h (Cpx.eqv_trans (Cpx.eqv_symm hwb) (Cpx.eqv_symm (Cpx.mul_one _)))))
    obtain ⟨k, hk, e⟩ := (root_iff hu hn).1 (cancel_left (onCircle_pow hw n) h1)
    exact ⟨k, hk, Cpx.eqv_trans (split_by hw v) (Cpx.mul_congr (Cpx.eqv_refl w) e)⟩
  · exact Cpx.eqv_trans (pow_congr hk n) (Cpx.eqv_trans (mul_pow _ _ n)
      (Cpx.eqv_trans (Cpx.mul_congr hwb (root_pow k n hn)) (Cpx.mul_one b)))

/-! ## The doubling: its fibres are the mediators -/

/-- The doubling `z ↦ z²`. -/
def sq (z : Cpx) : Cpx := Cpx.mul z z

theorem sq_def (z : Cpx) : sq z = Cpx.mul z z := rfl

theorem sq_eqv_pow (z : Cpx) : Cpx.Eqv (sq z) (pow z 2) :=
  Cpx.mul_congr (Cpx.eqv_symm (Ring.CRing.one_mul Cpx.cring z)) (Cpx.eqv_refl z)

/-- **The mediators of a turn are the fibre over it**: turning by `m` twice is turning by `b` iff `m² = b`. -/
theorem mediators_are_fibre (m b : Cpx) : OpMediator Cpx.Eqv (Cpx.mul b) (Cpx.mul m) ↔ Cpx.Eqv (sq m) b :=
  ⟨fun h => Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _)) (Cpx.eqv_trans (Cpx.mul_assoc _ _ _)
      (Cpx.eqv_trans (h.2 Cpx.one) (Cpx.mul_one b))),
   fun h => ⟨fun e => Cpx.mul_congr (Cpx.eqv_refl m) e, fun z =>
      Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_assoc m m z)) (Cpx.mul_congr h (Cpx.eqv_refl z))⟩⟩

/-- For `w` on the circle, `m² = w²` iff `m = w` or `m = −w`. -/
theorem sq_eqv_iff {m w : Cpx} (hw : Quat.OnCircle w) :
    Cpx.Eqv (sq m) (sq w) ↔ Cpx.Eqv m w ∨ Cpx.Eqv m (Cpx.neg w) := by
  constructor
  · intro h
    -- `u = i w̄ m` has `u² = −1`
    have hu : Cpx.Eqv (Cpx.mul (Cpx.mul Cpx.i (Cpx.mul (conj w) m)) (Cpx.mul Cpx.i (Cpx.mul (conj w) m)))
        (Cpx.ofReal (Real.neg Real.one)) := by
      refine Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [Cpx.i, conj w, m])
        (Ring.v 0 * (Ring.v 1 * Ring.v 2) * (Ring.v 0 * (Ring.v 1 * Ring.v 2)))
        ((Ring.v 0 * Ring.v 0) * ((Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2))) rfl) ?_
      refine Cpx.eqv_trans (Cpx.mul_congr ((Cpx.mul_self_eqv_neg_one_iff Cpx.i).2 (Or.inl (Cpx.eqv_refl _)))
        (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) h) (Cpx.eqv_trans
          (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [conj w, w]) ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1))
            ((Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1)) rfl)
          (Cpx.eqv_trans (Cpx.mul_congr (conj_mul_self_eqv_one hw) (conj_mul_self_eqv_one hw)) (Cpx.mul_one _))))) (Cpx.mul_one _)
    have hi : Quat.OnCircle Cpx.i := i_onCircle
    have back : ∀ c, Cpx.Eqv (Cpx.mul Cpx.i (Cpx.mul (conj w) m)) (Cpx.mul Cpx.i c) → Cpx.Eqv m (Cpx.mul w c) := fun c e =>
      Cpx.eqv_trans (split_by hw m) (Cpx.mul_congr (Cpx.eqv_refl w) (cancel_left hi e))
    refine ((Cpx.mul_self_eqv_neg_one_iff _).1 hu).elim (fun e => Or.inl ?_) (fun e => Or.inr ?_)
    · exact Cpx.eqv_trans (back Cpx.one (Cpx.eqv_trans e (Cpx.eqv_symm (Cpx.mul_one _)))) (Cpx.mul_one w)
    · exact Cpx.eqv_trans (back (Cpx.neg Cpx.one) (Cpx.eqv_trans e
          (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [Cpx.i]) (-Ring.v 0) (Ring.v 0 * -1) rfl)))
        (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [w]) (Ring.v 0 * -1) (-Ring.v 0) rfl)
  · intro h
    exact h.elim (fun e => Cpx.mul_congr e e) (fun e => Cpx.eqv_trans (Cpx.mul_congr e e)
      (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [w]) (-Ring.v 0 * -Ring.v 0) (Ring.v 0 * Ring.v 0) rfl))

/-- **Each turn is mediated by exactly two turns of the circle, exchanged by the half turn**: `w` and `−w = e(½) w`,
which differ. -/
theorem two_mediators {b : Cpx} (hb : Quat.OnCircle b) :
    ∃ w, Quat.OnCircle w ∧
      (∀ m, Quat.OnCircle m → (OpMediator Cpx.Eqv (Cpx.mul b) (Cpx.mul m) ↔ Cpx.Eqv m w ∨ Cpx.Eqv m (Cpx.mul (cexpR halfR) w))) ∧
      ¬ Cpx.Eqv (Cpx.mul (cexpR halfR) w) w := by
  obtain ⟨w, hw, h⟩ := exists_over hb (Nat.zero_lt_succ 1 : 0 < 2)
  have hwb : Cpx.Eqv (sq w) b := Cpx.eqv_trans (sq_eqv_pow w) h
  refine ⟨w, hw, fun m _ => (mediators_are_fibre m b).trans ?_, halfTurn_no_fixed hw⟩
  refine (⟨fun e => Cpx.eqv_trans e (Cpx.eqv_symm hwb), fun e => Cpx.eqv_trans e hwb⟩ :
    Cpx.Eqv (sq m) b ↔ Cpx.Eqv (sq m) (sq w)).trans ((sq_eqv_iff hw).trans ?_)
  exact ⟨fun e => e.imp id (fun e => Cpx.eqv_trans e (Cpx.eqv_symm (halfTurn_eqv_neg w))),
    fun e => e.imp id (fun e => Cpx.eqv_trans e (halfTurn_eqv_neg w))⟩

/-- Among all maps there are others: conjugation mediates the turn by `1` and is no turn. -/
theorem conj_mediates_one : OpMediator Cpx.Eqv (Cpx.mul Cpx.one) conj ∧
    (∀ z, Quat.OnCircle z → Quat.OnCircle (conj z)) ∧
    ¬ ∃ m, ∀ z, Quat.OnCircle z → Cpx.Eqv (conj z) (Cpx.mul m z) := by
  refine ⟨⟨fun h => conj_congr h, fun x => Cpx.eqv_trans ⟨Real.eqv_refl _, Ring.CRing.neg_neg Real.cring _⟩
    (Cpx.eqv_symm (Ring.CRing.one_mul Cpx.cring x))⟩, fun z h => conj_onCircle h, fun ⟨m, h⟩ => ?_⟩
  have h1 : Cpx.Eqv Cpx.one m := Cpx.eqv_trans
    (⟨Real.eqv_refl _, Real.eqv_symm (Ring.CRing.neg_zero Real.cring)⟩ : Cpx.Eqv Cpx.one (conj Cpx.one))
    (Cpx.eqv_trans (h _ onCircle_one) (Cpx.mul_one m))
  have h2 : Cpx.Eqv (conj Cpx.i) Cpx.i := Cpx.eqv_trans (h _ i_onCircle)
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_symm h1) (Cpx.eqv_refl _)) (Ring.CRing.one_mul Cpx.cring _))
  exact (fun h => Real.zero_ne_one (Real.eqv_symm (eqv_zero_of_neg_eqv h))) h2.2

/-! ## The cover lifts an exchange to its mediators -/

/-- The turn by `m` lies over the turn by `b`: doubling after turning by `m` is turning by `b` after doubling. -/
def LiesOver (m b : Cpx) : Prop := ∀ z, Quat.OnCircle z → Cpx.Eqv (sq (Cpx.mul m z)) (Cpx.mul b (sq z))

theorem liesOver_def (m b : Cpx) :
    LiesOver m b = ∀ z, Quat.OnCircle z → Cpx.Eqv (sq (Cpx.mul m z)) (Cpx.mul b (sq z)) := rfl

/-- **The turn by `m` upstairs covers the turn by `b` downstairs iff `m` mediates `b`.** -/
theorem lift_iff (m b : Cpx) : LiesOver m b ↔ OpMediator Cpx.Eqv (Cpx.mul b) (Cpx.mul m) := by
  refine Iff.trans ⟨fun h => ?_, fun h z _ => ?_⟩ (mediators_are_fibre m b).symm
  · have h1 := h Cpx.one onCircle_one
    exact Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [m]) (Ring.v 0 * Ring.v 0) (Ring.v 0 * 1 * (Ring.v 0 * 1)) rfl)
      (Cpx.eqv_trans h1 (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [b]) (Ring.v 0 * (1 * 1)) (Ring.v 0) rfl))
  · exact Cpx.eqv_trans (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [m, z]) (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 1))
      ((Ring.v 0 * Ring.v 0) * (Ring.v 1 * Ring.v 1)) rfl) (Cpx.mul_congr h (Cpx.eqv_refl _))

/-- **For the half turn**: the quarter turn upstairs covers it, and the half turn upstairs covers the turn that does
nothing: the exchange of the two points of each fibre. -/
theorem halfTurn_lift : LiesOver Cpx.i (cexpR halfR) ∧ LiesOver (cexpR halfR) Cpx.one :=
  ⟨(lift_iff _ _).2 ((mediators_are_fibre _ _).2 (Cpx.eqv_trans ((Cpx.mul_self_eqv_neg_one_iff Cpx.i).2 (Or.inl (Cpx.eqv_refl _)))
      (Cpx.eqv_symm cexpR_halfR))),
   (lift_iff _ _).2 ((mediators_are_fibre _ _).2 (Cpx.eqv_trans (Cpx.eqv_symm (Cpx.mul_one _))
      (Cpx.eqv_trans (Cpx.mul_assoc _ _ _) (halfTurn_halfTurn Cpx.one))))⟩

/-! ## The rotations of space -/

/-- **The unit quaternions over a rotation**: over the rotation by `q` lie exactly `q` and `−q`, which differ. -/
theorem rot_fibre {q : Quat} (hq : Quat.NormOne q) :
    (∀ p, Quat.NormOne p → ((∀ v, Vec3.Eqv (Vec3.rot p v) (Vec3.rot q v)) ↔
      NumberTheory.Quat.Eqv p q ∨ NumberTheory.Quat.Eqv p (NumberTheory.Quat.neg q))) ∧
    ¬ NumberTheory.Quat.Eqv (NumberTheory.Quat.neg q) q :=
  ⟨fun _ hp => Vec3.rot_eq_iff hp hq, fun h =>
    have z : ∀ {x : Real}, Real.Eqv (Real.neg x) x → Real.Eqv x Real.zero := fun h => eqv_zero_of_neg_eqv h
    Real.zero_ne_one (Real.eqv_trans (Real.eqv_symm (Real.eqv_trans
      (Real.add_congr (Real.add_congr (Real.add_congr (Real.mul_congr (z h.1) (z h.1)) (Real.mul_congr (z h.2.1) (z h.2.1)))
        (Real.mul_congr (z h.2.2.1) (z h.2.2.1))) (Real.mul_congr (z h.2.2.2) (z h.2.2.2)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) 0 rfl))) hq)⟩

/-- **The mediator of the exchange of the fibre**: `i` upstairs squares to `−1`, which turns nothing; so the rotation
by `i`, done twice, does nothing, although `i` twice is not `1`. -/
theorem spin_half : NumberTheory.Quat.Eqv (NumberTheory.Quat.mul NumberTheory.Quat.i NumberTheory.Quat.i)
      (NumberTheory.Quat.neg NumberTheory.Quat.one) ∧
    (∀ v, Vec3.Eqv (Vec3.rot NumberTheory.Quat.i (Vec3.rot NumberTheory.Quat.i v)) v) ∧
    ¬ ∀ v, Vec3.Eqv (Vec3.rot NumberTheory.Quat.i v) v := by
  have hi : Quat.NormOne NumberTheory.Quat.i :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (0 * 0 + 1 * 1 + 0 * 0 + 0 * 0) 1 rfl
  have hn : Quat.NormOne (NumberTheory.Quat.neg NumberTheory.Quat.one) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (-1 * -1 + -0 * -0 + -0 * -0 + -0 * -0) 1 rfl
  refine ⟨NumberTheory.Quat.i_mul_i, fun v => ?_, fun h => ?_⟩
  · exact Vec3.eqv_trans (Vec3.eqv_symm (Vec3.rot_mul _ _ v)) (Vec3.eqv_trans
      (Vec3.rot_congr NumberTheory.Quat.i_mul_i (Vec3.eqv_refl v)) ((Vec3.rot_trivial_iff hn).2 (Or.inr (NumberTheory.Quat.eqv_refl _)) v))
  · exact ((Vec3.rot_trivial_iff hi).1 h).elim (fun e => Real.zero_ne_one e.1)
      (fun e => Real.zero_ne_one (Real.eqv_symm (Real.eqv_trans e.2.1 (Ring.CRing.neg_zero Real.cring))))

end Cover

end Geometry
