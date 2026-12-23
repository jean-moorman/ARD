import Geometry.«48_TheIsometricPresentationOfTheTurnIsItsArcLength»

/-!
# 49 — The limits of the turn are the phase circle

(Title approved by the author 2026-12-22; that the limits are the whole circle is module 53. Stage 2 of "A self-relating line is the phase
circle", part 2: the extension to all reals.)

The dyadic angles of module 47 extend to every real `θ` (in turns): `e(θ)` is the limit of the
points at the dyadic approximants of `θ` (module 41's approximants, module 35's limits, taken in
each coordinate). No axioms.

* **Lipschitz at the tower** (`Circle.cclose_cexpW`, `Circle.cclose_cexpW_cexpW`):
  tower points within `e` have points within `8e` (from module 48's chord bound).
* **The extension** `Circle.cexpR θ`, and its key estimate (`Circle.cclose_cexpR_cexpW`): if the
  terms of `θ` stay within `e` of a tower point `p`, then `e(θ)` is within `8e` of `e(p)`.
* **Laws**: `e` agrees with the tower (`Circle.cexpR_dyad`), respects equality
  (`Circle.cexpR_congr`), lands on the unit circle (`Circle.cexpR_onCircle`), turns sums into
  products (`Circle.cexpR_add`), and has period one turn (`Circle.cexpR_add_one`), with
  `e(0) = 1` (`Circle.cexpR_zero`).
* **Its least Lipschitz constant is `2π`** (`Circle.absC_cexpR_sub_le`, `Circle.twoPi_least`): if `|θ − φ| ≤ e`
  then `|e(θ) − e(φ)| ≤ 2π e` (module 48's `2π`), and no smaller constant will do: the isometric presentation of the turn bounds
  how far the radial one moves.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)

namespace Circle

/-! ## Closeness of complex numbers -/

theorem cclose_symm {z w : Cpx} {e : SFrac} (h : CClose z w e) : CClose w z e :=
  ⟨Real.close_symm h.1, Real.close_symm h.2⟩

theorem cclose_trans {z w v : Cpx} {e e' : SFrac} (h₁ : CClose z w e) (h₂ : CClose w v e') :
    CClose z v (SFrac.add e e') :=
  ⟨Real.close_trans h₁.1 h₂.1, Real.close_trans h₁.2 h₂.2⟩

theorem cclose_mono {z w : Cpx} {e e' : SFrac} (h : CClose z w e) (he : SFrac.le e e') :
    CClose z w e' :=
  ⟨Real.close_mono h.1 he, Real.close_mono h.2 he⟩

theorem cclose_congr {z z' w w' : Cpx} {e : SFrac} (hz : Cpx.Eqv z z') (hw : Cpx.Eqv w w')
    (h : CClose z w e) : CClose z' w' e :=
  ⟨Real.close_congr hz.1 hw.1 h.1, Real.close_congr hz.2 hw.2 h.2⟩

theorem eqv_of_cclose_mul {z w : Cpx} (c : Nat)
    (h : ∀ m, CClose z w (SFrac.mul (SFrac.ofNat c) (SFrac.dyadic m))) : Cpx.Eqv z w :=
  ⟨Real.eqv_of_close_mul c fun m => (h m).1, Real.eqv_of_close_mul c fun m => (h m).2⟩

theorem cclose_of_cclose_slack {z w : Cpx} {e : SFrac} (c : Nat)
    (h : ∀ n, CClose z w (SFrac.add e (SFrac.mul (SFrac.ofNat c) (SFrac.dyadic n)))) :
    CClose z w e :=
  ⟨Real.close_of_close_slack c fun n => (h n).1, Real.close_of_close_slack c fun n => (h n).2⟩

/-- `−E ≤ d ≤ E` gives `d² ≤ E²` (over abstract reals). -/
theorem sq_le_of_close {u v E : Real} (h₁ : Real.Le (Real.add u (Real.neg v)) E)
    (h₂ : Real.Le (Real.add v (Real.neg u)) E) :
    Real.Le (Real.mul (Real.add u (Real.neg v)) (Real.add u (Real.neg v))) (Real.mul E E) :=
  Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [u, v, E])
      ((Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) * (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)))
      (Ring.v 2 * Ring.v 2 + -((Ring.v 0 + -Ring.v 1) * (Ring.v 0 + -Ring.v 1))) rfl)
    (Real.nonNeg_mul h₁ h₂)

/-- `a² ≤ E²`, `b² ≤ E²` give `a² + b² ≤ (2E)²` (over abstract reals). -/
theorem sum_sq_le {a b E : Real} (hE : Real.NonNeg E) (ha : Real.Le (Real.mul a a) (Real.mul E E))
    (hb : Real.Le (Real.mul b b) (Real.mul E E)) :
    Real.Le (Real.add (Real.mul a a) (Real.mul b b)) (Real.mul (Real.add E E) (Real.add E E)) :=
  Real.le_trans' (Real.add_le_add' ha hb)
    (Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [E])
        ((Ring.v 0 * Ring.v 0) + (Ring.v 0 * Ring.v 0))
        ((Ring.v 0 + Ring.v 0) * (Ring.v 0 + Ring.v 0) + -(Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0)) rfl)
      (Real.nonNeg_add (Real.nonNeg_mul hE hE) (Real.nonNeg_mul hE hE)))

/-- Within `e` in each coordinate gives `|z − w| ≤ 2e`. -/
theorem absC_le_of_cclose {z w : Cpx} {e : SFrac} (h : CClose z w e) (he : SFrac.le SFrac.zero e) :
    Real.Le (absC (Cpx.add z (Cpx.neg w))) (Real.ofRat (SFrac.add e e)) :=
  Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm (Real.ofRat_add e e))
    (sqrt_le_of_le_mul_self (nonNeg_nsqC _)
      (Real.nonNeg_add (Real.nonNeg_ofRat he) (Real.nonNeg_ofRat he))
      (sum_sq_le (Real.nonNeg_ofRat he) (sq_le_of_close h.1.1 h.1.2) (sq_le_of_close h.2.1 h.2.2)))

theorem absC_sub_comm (z w : Cpx) :
    Real.Eqv (absC (Cpx.add z (Cpx.neg w))) (absC (Cpx.add w (Cpx.neg z))) :=
  Real.sqrt_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [z.re, z.im, w.re, w.im])
    ((Ring.v 0 + -Ring.v 2) * (Ring.v 0 + -Ring.v 2) + (Ring.v 1 + -Ring.v 3) * (Ring.v 1 + -Ring.v 3))
    ((Ring.v 2 + -Ring.v 0) * (Ring.v 2 + -Ring.v 0) + (Ring.v 3 + -Ring.v 1) * (Ring.v 3 + -Ring.v 1)) rfl)

/-- `|u| ≤ |u − v| + |v|`. -/
theorem absC_le_sub_add (u v : Cpx) :
    Real.Le (absC u) (Real.add (absC (Cpx.add u (Cpx.neg v))) (absC v)) :=
  Real.le_congr' (absC_congr (Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [u, v])
      (Ring.v 0 + -Ring.v 1 + Ring.v 1) (Ring.v 0) rfl)) (Real.eqv_refl _) (absC_add_le _ _)

/-! ## Lipschitz at the tower -/

/-- `j · 2/2ᵐ ≤ 8e` when `j/2ᵐ⁺² ≤ e`. -/
theorem natR_mul_le {j m : Nat} {e : SFrac}
    (h : SFrac.le (SFrac.mul (SFrac.ofNat j) (SFrac.dyadic (m + 2))) e) :
    Real.Le (Real.mul (Real.natR j) (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic m))))
      (Real.ofRat (SFrac.mul (SFrac.ofNat 8) e)) :=
  let J := SFrac.ofNat j
  let D := SFrac.dyadic (m + 2)
  have hA : Real.Eqv (Real.ofRat (SFrac.mul (SFrac.ofNat 8) (SFrac.mul J D)))
      (Real.mul (Real.natR j) (Real.ofRat (SFrac.add (SFrac.dyadic m) (SFrac.dyadic m)))) :=
    Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_trans
        (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.ofNat 8, J, D])
          (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * (Ring.v 0 * Ring.v 2)) rfl)
        (SFrac.mul_congr (SFrac.eqv_refl J) (eight_dyadic m))))
      (Real.ofRat_mul _ _)
  have hB : SFrac.le (SFrac.mul (SFrac.ofNat 8) (SFrac.mul J D)) (SFrac.mul (SFrac.ofNat 8) e) :=
    SFrac.le_congr (SFrac.mul_comm _ _) (SFrac.mul_comm _ _)
      (SFrac.mul_le_mul_of_nonneg_right h (SFrac.ofNat_nonneg 8))
  Real.le_congr' hA (Real.eqv_refl _) ((Real.le_ofRat_iff _ _).2 hB)

/-- **Lipschitz at one level**: tower points of level `m + 2` within `e` have points within `8e`. -/
theorem cclose_cexpW {K k : Weight} {m : Nat} {e : SFrac}
    (he₁ : SFrac.le (SFrac.add (SFrac.dyad k (m + 2)) (SFrac.neg (SFrac.dyad K (m + 2)))) e)
    (he₂ : SFrac.le (SFrac.add (SFrac.dyad K (m + 2)) (SFrac.neg (SFrac.dyad k (m + 2)))) e) :
    CClose (cexpW K (m + 2)) (cexpW k (m + 2)) (SFrac.mul (SFrac.ofNat 8) e) :=
  (zle_total K k).elim
    (fun hz =>
      let ⟨j, hj⟩ := Real.exists_nat_of_zle hz
      cclose_symm (cclose_of_absC_le (Real.le_trans' (absC_cexpW_sub_le hj m)
        (natR_mul_le (SFrac.le_congr (Real.dyad_sub_eqv hj (m + 2)) (SFrac.eqv_refl _) he₁)))))
    (fun hz =>
      let ⟨j, hj⟩ := Real.exists_nat_of_zle hz
      cclose_of_absC_le (Real.le_trans' (absC_cexpW_sub_le hj m)
        (natR_mul_le (SFrac.le_congr (Real.dyad_sub_eqv hj (m + 2)) (SFrac.eqv_refl _) he₂))))

/-- **Lipschitz across levels**. -/
theorem cclose_cexpW_cexpW {K k : Weight} {m₁ N₂ : Nat} {e : SFrac}
    (he₁ : SFrac.le (SFrac.add (SFrac.dyad k N₂) (SFrac.neg (SFrac.dyad K (m₁ + 2)))) e)
    (he₂ : SFrac.le (SFrac.add (SFrac.dyad K (m₁ + 2)) (SFrac.neg (SFrac.dyad k N₂))) e) :
    CClose (cexpW K (m₁ + 2)) (cexpW k N₂) (SFrac.mul (SFrac.ofNat 8) e) :=
  let K' := Real.refineW K N₂
  let k' := Real.refineW k (m₁ + 2)
  have eN : m₁ + 2 + N₂ = m₁ + N₂ + 2 := Nat.add_right_comm m₁ 2 N₂
  have eN' : N₂ + (m₁ + 2) = m₁ + N₂ + 2 := (Nat.add_comm _ _).trans eN
  have hKv : Cpx.Eqv (cexpW K' (m₁ + N₂ + 2)) (cexpW K (m₁ + 2)) :=
    Eq.subst (motive := fun L => Cpx.Eqv (cexpW K' L) (cexpW K (m₁ + 2))) eN
      (cexpW_refineW K (m₁ + 2) N₂)
  have hkv : Cpx.Eqv (cexpW k' (m₁ + N₂ + 2)) (cexpW k N₂) :=
    Eq.subst (motive := fun L => Cpx.Eqv (cexpW k' L) (cexpW k N₂)) eN'
      (cexpW_refineW k N₂ (m₁ + 2))
  have hKd : SFrac.Eqv (SFrac.dyad K' (m₁ + N₂ + 2)) (SFrac.dyad K (m₁ + 2)) :=
    Eq.subst (motive := fun L => SFrac.Eqv (SFrac.dyad K' L) (SFrac.dyad K (m₁ + 2))) eN
      (Real.dyad_refineW K (m₁ + 2) N₂)
  have hkd : SFrac.Eqv (SFrac.dyad k' (m₁ + N₂ + 2)) (SFrac.dyad k N₂) :=
    Eq.subst (motive := fun L => SFrac.Eqv (SFrac.dyad k' L) (SFrac.dyad k N₂)) eN'
      (Real.dyad_refineW k N₂ (m₁ + 2))
  cclose_congr hKv hkv (cclose_cexpW
    (SFrac.le_congr (SFrac.add_congr (SFrac.eqv_symm hkd) (SFrac.neg_congr (SFrac.eqv_symm hKd)))
      (SFrac.eqv_refl _) he₁)
    (SFrac.le_congr (SFrac.add_congr (SFrac.eqv_symm hKd) (SFrac.neg_congr (SFrac.eqv_symm hkd)))
      (SFrac.eqv_refl _) he₂))

/-! ## The extension -/

/-- The point at the `(n + 2)`-th approximant of `θ` (level `n + 4`). -/
def eSeq (x : Real) (n : Nat) : Cpx := cexpW (Real.apxW x (n + 2)) (n + 2 + 2)

/-- `8/2ᵐ⁺³ = 1/2ᵐ`. -/
theorem eight_dyadic_three (m : Nat) :
    SFrac.Eqv (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic (m + 1 + 2))) (SFrac.dyadic m) :=
  SFrac.eqv_trans (eight_dyadic (m + 1)) (SFrac.dyadic_add_dyadic m)

theorem eSeq_cclose (x : Real) (m n : Nat) :
    CClose (eSeq x m) (eSeq x n) (SFrac.add (SFrac.dyadic m) (SFrac.dyadic n)) :=
  have hs := Real.sub_le_of_dist_le (Real.dist_apx_apx x (m + 2) (n + 2))
  cclose_mono (cclose_cexpW_cexpW (K := Real.apxW x (m + 2)) (k := Real.apxW x (n + 2))
      (m₁ := m + 2) (N₂ := n + 2 + 2) hs.2 hs.1)
    (SFrac.le_congr (SFrac.eqv_refl _)
      (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
          (Ring.env SFrac.cring [SFrac.ofNat 8, SFrac.dyadic (m + 2 + 1), SFrac.dyadic (n + 2 + 1)])
          (Ring.v 0 * (Ring.v 1 + Ring.v 2)) (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 2) rfl)
        (SFrac.add_congr (eight_dyadic_three m) (eight_dyadic_three n)))
      (SFrac.le_refl _))

theorem reSeq_reg (x : Real) : Real.IsRegSeq (fun n => (eSeq x n).re) := fun m n =>
  Real.distLe_of_close (eSeq_cclose x m n).1

theorem imSeq_reg (x : Real) : Real.IsRegSeq (fun n => (eSeq x n).im) := fun m n =>
  Real.distLe_of_close (eSeq_cclose x m n).2

/-- **The point at the angle `θ` (in turns)**: the limit of the points at its approximants. -/
def cexpR (x : Real) : Cpx :=
  ⟨Real.lim (fun n => (eSeq x n).re) (reSeq_reg x), Real.lim (fun n => (eSeq x n).im) (imSeq_reg x)⟩

theorem cexpR_def (x : Real) :
    cexpR x = ⟨Real.lim (fun n => (eSeq x n).re) (reSeq_reg x),
      Real.lim (fun n => (eSeq x n).im) (imSeq_reg x)⟩ := rfl

theorem cclose_eSeq_cexpR (x : Real) (n : Nat) : CClose (eSeq x n) (cexpR x) (SFrac.dyadic n) :=
  ⟨Real.close_of_distLe (Real.tendsto_lim (fun n => (eSeq x n).re) (reSeq_reg x) n),
   Real.close_of_distLe (Real.tendsto_lim (fun n => (eSeq x n).im) (imSeq_reg x) n)⟩

/-- `8/2ⁿ⁺⁴ + 8/2ⁿ⁺⁴ = 1/2ⁿ`. -/
theorem sixteen_dyadic (n : Nat) :
    SFrac.Eqv (SFrac.add (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic (n + 2 + 2)))
      (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic (n + 2 + 2)))) (SFrac.dyadic n) :=
  SFrac.eqv_trans (SFrac.add_congr (eight_dyadic_three (n + 1)) (eight_dyadic_three (n + 1)))
    (SFrac.dyadic_add_dyadic n)

/-- **The key estimate**: if the terms of `θ` stay within `e` of the tower point `K/2ᵐ⁺²`, then
`e(θ)` is within `8e` of the point there. -/
theorem cclose_cexpR_cexpW (x : Real) {K : Weight} {m : Nat} {e : SFrac}
    (hx : ∀ n, SFrac.le (SFrac.dist (x.seq n) (SFrac.dyad K (m + 2))) (SFrac.add e (SFrac.dyadic n))) :
    CClose (cexpR x) (cexpW K (m + 2)) (SFrac.mul (SFrac.ofNat 8) e) :=
  cclose_of_cclose_slack 2 fun n =>
    let q := SFrac.dyadic (n + 2 + 2)
    have h1 : CClose (cexpR x) (eSeq x n) (SFrac.dyadic n) := cclose_symm (cclose_eSeq_cexpR x n)
    have hd : SFrac.le (SFrac.dist (Real.apx x (n + 2)) (SFrac.dyad K (m + 2))) (SFrac.add q (SFrac.add e q)) :=
      SFrac.le_trans (SFrac.dist_triangle _ (x.seq (n + 2 + 2)) _)
        (SFrac.add_le_add (SFrac.le_congr (SFrac.dist_comm _ _) (SFrac.eqv_refl _) (Real.dist_seq_apx x (n + 2)))
          (hx (n + 2 + 2)))
    have hs := Real.sub_le_of_dist_le hd
    have h2 : CClose (eSeq x n) (cexpW K (m + 2)) (SFrac.mul (SFrac.ofNat 8) (SFrac.add q (SFrac.add e q))) :=
      cclose_cexpW_cexpW (K := Real.apxW x (n + 2)) (k := K) (m₁ := n + 2) (N₂ := m + 2) hs.2 hs.1
    let E := SFrac.ofNat 8
    let D := SFrac.dyadic n
    have h16 := sixteen_dyadic n
    have two : SFrac.Eqv (SFrac.ofNat 2) (SFrac.add SFrac.one SFrac.one) := rfl
    cclose_mono (cclose_trans h1 h2)
      (SFrac.le_congr (SFrac.eqv_refl _)
        (SFrac.eqv_trans
          (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [E, q, e, D])
            (Ring.v 3 + Ring.v 0 * (Ring.v 1 + (Ring.v 2 + Ring.v 1)))
            (Ring.v 0 * Ring.v 2 + (Ring.v 3 + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1))) rfl)
          (SFrac.eqv_trans (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.add_congr (SFrac.eqv_refl D) h16))
            (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.eqv_trans
              (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D]) (Ring.v 0 + Ring.v 0)
                ((1 + 1) * Ring.v 0) rfl)
              (SFrac.mul_congr (SFrac.eqv_symm two) (SFrac.eqv_refl D))))))
        (SFrac.le_refl _))

/-! ## Laws -/

/-- Within `0` at every precision gives equality. -/
theorem eqv_of_cclose_zero {z w : Cpx} (h : CClose z w (SFrac.mul (SFrac.ofNat 8) SFrac.zero)) :
    Cpx.Eqv z w :=
  eqv_of_cclose_mul 1 fun m => cclose_mono h
    (SFrac.le_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.ofNat 8])
        (Ring.v 0 * 0) 0 rfl))
      (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.dyadic m])
        (1 * Ring.v 0) (Ring.v 0) rfl |> fun h => SFrac.eqv_trans (SFrac.mul_congr (rfl : SFrac.Eqv
          (SFrac.ofNat 1) SFrac.one) (SFrac.eqv_refl _)) h))
      (SFrac.dyadic_nonneg m))

/-- **`e` agrees with the tower**: at `K/2ᵐ⁺²` it is the point there. -/
theorem cexpR_dyad (K : Weight) (m : Nat) :
    Cpx.Eqv (cexpR (Real.ofRat (SFrac.dyad K (m + 2)))) (cexpW K (m + 2)) :=
  eqv_of_cclose_zero (cclose_cexpR_cexpW _ fun n =>
    SFrac.le_congr (SFrac.eqv_symm (SFrac.dist_self _)) (SFrac.eqv_symm (SFrac.zero_add _))
      (SFrac.dyadic_nonneg n))

/-- The terms of `θ` stay within `1/2ᵐ` of its `m`-th approximant. -/
theorem dist_seq_apx_le (x : Real) (m n : Nat) :
    SFrac.le (SFrac.dist (x.seq n) (Real.apx x m)) (SFrac.add (SFrac.dyadic m) (SFrac.dyadic n)) :=
  let D := SFrac.dyadic (m + 2)
  let dn := SFrac.dyadic n
  let dm := SFrac.dyadic m
  have hDD : SFrac.le (SFrac.add D D) dm :=
    SFrac.le_congr (SFrac.eqv_symm (SFrac.dyadic_add_dyadic (m + 1))) (SFrac.eqv_refl _)
      (SFrac.dyadic_anti (Nat.le_succ m))
  have H : SFrac.le (SFrac.add (SFrac.add dn D) D) (SFrac.add dm dn) :=
    SFrac.le_congr
      (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dn, D])
        (Ring.v 0 + (Ring.v 1 + Ring.v 1)) (Ring.v 0 + Ring.v 1 + Ring.v 1) rfl)
      (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [dn, dm])
        (Ring.v 0 + Ring.v 1) (Ring.v 1 + Ring.v 0) rfl)
      (SFrac.add_le_add_left dn hDD)
  SFrac.le_trans (SFrac.dist_triangle _ (x.seq (m + 2)) _)
    (SFrac.le_trans (SFrac.add_le_add (x.reg n (m + 2)) (Real.dist_seq_apx x m)) H)

/-- `e(θ)` is within `8/2ᵐ` of the point at the `m`-th approximant. -/
theorem cclose_cexpR_apx (x : Real) (m : Nat) :
    CClose (cexpR x) (cexpW (Real.apxW x m) (m + 2)) (SFrac.mul (SFrac.ofNat 8) (SFrac.dyadic m)) :=
  cclose_cexpR_cexpW x (dist_seq_apx_le x m)

/-- `8a + 8b = 8(a + b)`, and `8(a + a) + 8 b` bounds. -/
theorem eight_add (a b : SFrac) :
    SFrac.Eqv (SFrac.add (SFrac.mul (SFrac.ofNat 8) a) (SFrac.mul (SFrac.ofNat 8) b))
      (SFrac.mul (SFrac.ofNat 8) (SFrac.add a b)) :=
  Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.ofNat 8, a, b])
    (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 2) (Ring.v 0 * (Ring.v 1 + Ring.v 2)) rfl

/-- **`e` respects equality.** -/
theorem cexpR_congr {x y : Real} (h : Real.Eqv x y) : Cpx.Eqv (cexpR x) (cexpR y) :=
  eqv_of_cclose_mul 24 fun m =>
    let D := SFrac.dyadic m
    -- the terms of `x` stay within `2/2ᵐ` of `y`'s approximant
    have hx : ∀ n, SFrac.le (SFrac.dist (x.seq n) (Real.apx y m))
        (SFrac.add (SFrac.add D D) (SFrac.dyadic n)) := fun n =>
      SFrac.le_trans (SFrac.dist_triangle _ (Real.apx x m) _)
        (SFrac.le_congr (SFrac.eqv_refl _)
          (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D, SFrac.dyadic n])
            (Ring.v 0 + Ring.v 1 + Ring.v 0) (Ring.v 0 + Ring.v 0 + Ring.v 1) rfl)
          (SFrac.add_le_add (dist_seq_apx_le x m n) (Real.dist_apx_of_eqv h m)))
    have h1 := cclose_cexpR_cexpW x hx
    have h2 := cclose_symm (cclose_cexpR_apx y m)
    cclose_mono (cclose_trans h1 h2)
      (SFrac.le_congr (SFrac.eqv_refl _)
        (SFrac.eqv_trans (SFrac.eqv_trans (eight_add _ _)
            (SFrac.mul_congr (SFrac.eqv_refl _) (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [D])
              (Ring.v 0 + Ring.v 0 + Ring.v 0) ((1 + 1 + 1) * Ring.v 0) rfl)))
          (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
              (Ring.env SFrac.cring [SFrac.ofNat 8, D])
              (Ring.v 0 * ((1 + 1 + 1) * Ring.v 1)) ((Ring.v 0 + Ring.v 0 + Ring.v 0) * Ring.v 1) rfl)
            (SFrac.mul_congr (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.ofNat_add (8 + 8) 8)
              (SFrac.add_congr (SFrac.ofNat_add 8 8) (SFrac.eqv_refl _)))) (SFrac.eqv_refl D))))
        (SFrac.le_refl _))

/-- **`e` lands on the unit circle.** -/
theorem cexpR_onCircle (x : Real) : Quat.OnCircle (cexpR x) := by
  -- `|e(θ)|` is within `2/2ⁿ` of `1` for every `n`
  have hc : ∀ n, Real.Close (absC (cexpR x)) Real.one (SFrac.mul (SFrac.ofNat 2) (SFrac.dyadic n)) :=
    fun n =>
      let u := cexpR x
      let v := eSeq x n
      have hv : Real.Eqv (absC v) Real.one := absC_of_onCircle (cexpW_onCircle _ _)
      have hd : Real.Le (absC (Cpx.add u (Cpx.neg v))) (Real.ofRat (SFrac.add (SFrac.dyadic n) (SFrac.dyadic n))) :=
        absC_le_of_cclose (cclose_symm (cclose_eSeq_cexpR x n)) (SFrac.dyadic_nonneg n)
      have hd' : Real.Le (absC (Cpx.add v (Cpx.neg u))) (Real.ofRat (SFrac.add (SFrac.dyadic n) (SFrac.dyadic n))) :=
        Real.le_congr' (absC_sub_comm u v) (Real.eqv_refl _) hd
      have e2 : SFrac.Eqv (SFrac.add (SFrac.dyadic n) (SFrac.dyadic n))
          (SFrac.mul (SFrac.ofNat 2) (SFrac.dyadic n)) :=
        SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.dyadic n])
          (Ring.v 0 + Ring.v 0) ((1 + 1) * Ring.v 0) rfl)
          (SFrac.mul_congr (rfl : SFrac.Eqv (SFrac.add SFrac.one SFrac.one) (SFrac.ofNat 2)) (SFrac.eqv_refl _))
      let R := Real.ofRat (SFrac.mul (SFrac.ofNat 2) (SFrac.dyadic n))
      have hR : Real.Eqv (Real.ofRat (SFrac.add (SFrac.dyadic n) (SFrac.dyadic n))) R :=
        (Real.ofRat_eqv_iff _ _).2 e2
      -- `|u| ≤ |u − v| + 1` and `1 ≤ |v − u| + |u|`
      have up : Real.Le (absC u) (Real.add R Real.one) :=
        Real.le_trans' (absC_le_sub_add u v) (Real.add_le_add' (Real.le_congr' (Real.eqv_refl _) hR hd)
          (Real.le_of_eqv hv))
      have down : Real.Le Real.one (Real.add R (absC u)) :=
        Real.le_trans' (Real.le_congr' hv (Real.eqv_refl _) (absC_le_sub_add v u))
          (Real.add_le_add' (Real.le_congr' (Real.eqv_refl _) hR hd') (Real.le_refl' _))
      ⟨Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [R, absC u])
          (Ring.v 0 + 1 + -Ring.v 1) (Ring.v 0 + -(Ring.v 1 + -1)) rfl) up,
       Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [R, absC u])
          (Ring.v 0 + Ring.v 1 + -1) (Ring.v 0 + -(1 + -Ring.v 1)) rfl) down⟩
  have ha : Real.Eqv (absC (cexpR x)) Real.one := Real.eqv_of_close_mul 2 hc
  exact Real.eqv_trans (Real.eqv_symm (absC_mul_self (cexpR x)))
    (Real.eqv_trans (Real.mul_congr ha ha) (Real.mul_one Real.one))

/-- On the circle, `|AB − XY| ≤ |A − X| + |B − Y|` when `|B| = |X| = 1`. -/
theorem absC_mul_sub_le {A B X Y : Cpx} (hB : Quat.OnCircle B) (hX : Quat.OnCircle X) :
    Real.Le (absC (Cpx.add (Cpx.mul A B) (Cpx.neg (Cpx.mul X Y))))
      (Real.add (absC (Cpx.add A (Cpx.neg X))) (absC (Cpx.add B (Cpx.neg Y)))) :=
  let P := Cpx.add A (Cpx.neg X)
  let Q := Cpx.add B (Cpx.neg Y)
  have e : Cpx.Eqv (Cpx.add (Cpx.mul A B) (Cpx.neg (Cpx.mul X Y))) (Cpx.add (Cpx.mul P B) (Cpx.mul X Q)) :=
    Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [A, B, X, Y])
      (Ring.v 0 * Ring.v 1 + -(Ring.v 2 * Ring.v 3))
      ((Ring.v 0 + -Ring.v 2) * Ring.v 1 + Ring.v 2 * (Ring.v 1 + -Ring.v 3)) rfl
  have h1 : Real.Eqv (absC (Cpx.mul P B)) (absC P) :=
    Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _)
      (absC_of_onCircle hB)) (Real.mul_one _))
  have h2 : Real.Eqv (absC (Cpx.mul X Q)) (absC Q) :=
    Real.eqv_trans (absC_mul _ _) (Real.eqv_trans (Real.mul_congr (absC_of_onCircle hX)
      (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _))
  Real.le_congr' (Real.eqv_symm (absC_congr e)) (Real.eqv_refl _)
    (Real.le_trans' (absC_add_le _ _) (Real.add_le_add' (Real.le_of_eqv h1) (Real.le_of_eqv h2)))

/-- **`e` turns sums into products.** -/
theorem cexpR_add (x y : Real) : Cpx.Eqv (cexpR (Real.add x y)) (Cpx.mul (cexpR x) (cexpR y)) :=
  eqv_of_cclose_mul 48 fun m =>
    let a := Real.apxW x m
    let b := Real.apxW y m
    let D := SFrac.dyadic m
    let A := cexpW a (m + 2)
    let B := cexpW b (m + 2)
    -- the terms of `x + y` stay within `2/2ᵐ` of `(a + b)/2ᵐ⁺²`
    have hxy : ∀ n, SFrac.le (SFrac.dist ((Real.add x y).seq n) (SFrac.dyad (zadd a b) (m + 2)))
        (SFrac.add (SFrac.add D D) (SFrac.dyadic n)) := fun n =>
      SFrac.le_congr (SFrac.dist_congr (SFrac.eqv_refl _) (SFrac.eqv_symm (Real.dyad_zadd a b (m + 2))))
        (SFrac.eqv_refl _)
        (SFrac.le_trans (SFrac.dist_add_add _ _ _ _)
          (SFrac.le_congr (SFrac.eqv_refl _)
            (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
                (Ring.env SFrac.cring [D, SFrac.dyadic (n + 1)])
                (Ring.v 0 + Ring.v 1 + (Ring.v 0 + Ring.v 1)) (Ring.v 0 + Ring.v 0 + (Ring.v 1 + Ring.v 1)) rfl)
              (SFrac.add_congr (SFrac.eqv_refl _) (SFrac.dyadic_add_dyadic n)))
            (SFrac.add_le_add (dist_seq_apx_le x m (n + 1)) (dist_seq_apx_le y m (n + 1)))))
    have h1 : CClose (cexpR (Real.add x y)) (Cpx.mul A B) (SFrac.mul (SFrac.ofNat 8) (SFrac.add D D)) :=
      cclose_congr (Cpx.eqv_refl _) (cexpW_add a b (m + 2)) (cclose_cexpR_cexpW _ hxy)
    -- `|AB − e(x)e(y)| ≤ |A − e(x)| + |B − e(y)| ≤ 2·8D + 2·8D`
    have hA := absC_le_of_cclose (cclose_symm (cclose_cexpR_apx x m))
      (SFrac.mul_nonneg (SFrac.ofNat_nonneg 8) (SFrac.dyadic_nonneg m))
    have hB := absC_le_of_cclose (cclose_symm (cclose_cexpR_apx y m))
      (SFrac.mul_nonneg (SFrac.ofNat_nonneg 8) (SFrac.dyadic_nonneg m))
    let E := SFrac.mul (SFrac.ofNat 8) D
    have h2 : CClose (Cpx.mul A B) (Cpx.mul (cexpR x) (cexpR y))
        (SFrac.add (SFrac.add E E) (SFrac.add E E)) :=
      cclose_of_absC_le (Real.le_trans' (absC_mul_sub_le (cexpW_onCircle _ _) (cexpR_onCircle x))
        (Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm (Real.ofRat_add _ _))
          (Real.add_le_add' hA hB)))
    let F := SFrac.ofNat 8
    cclose_mono (cclose_trans h1 h2)
      (SFrac.le_congr (SFrac.eqv_refl _)
        (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [F, D])
            (Ring.v 0 * (Ring.v 1 + Ring.v 1) +
              ((Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1) + (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1)))
            ((Ring.v 0 + Ring.v 0 + (Ring.v 0 + Ring.v 0) + (Ring.v 0 + Ring.v 0)) * Ring.v 1)
            rfl)
          (SFrac.mul_congr (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.ofNat_add 32 16)
            (SFrac.add_congr (SFrac.eqv_trans (SFrac.ofNat_add 16 16)
                (SFrac.add_congr (SFrac.ofNat_add 8 8) (SFrac.ofNat_add 8 8)))
              (SFrac.ofNat_add 8 8)))) (SFrac.eqv_refl D)))
        (SFrac.le_refl _))

/-- `e(1) = 1`: one full turn. -/
theorem cexpR_one : Cpx.Eqv (cexpR Real.one) Cpx.one :=
  -- `1 = 4/4`, and `t₂⁴ = i⁴ = 1`
  Cpx.eqv_trans (cexpR_congr ((Real.ofRat_eqv_iff _ _).2 (rfl : SFrac.Eqv SFrac.one
      (SFrac.dyad (zofNat 4) (0 + 2)))))
    (Cpx.eqv_trans (cexpR_dyad (zofNat 4) 0)
      (Cpx.eqv_trans (cexpW_ofNat 4 2) (rot_pow_two_pow 2)))

/-- `e(0) = 1`. -/
theorem cexpR_zero : Cpx.Eqv (cexpR Real.zero) Cpx.one :=
  Cpx.eqv_trans (cexpR_congr ((Real.ofRat_eqv_iff _ _).2 (rfl : SFrac.Eqv SFrac.zero
      (SFrac.dyad (zofNat 0) (0 + 2)))))
    (Cpx.eqv_trans (cexpR_dyad (zofNat 0) 0) (Cpx.eqv_trans (cexpW_ofNat 0 2) (Cpx.eqv_refl _)))

/-- **Period one turn**: `e(θ + 1) = e(θ)`. -/
theorem cexpR_add_one (x : Real) : Cpx.Eqv (cexpR (Real.add x Real.one)) (cexpR x) :=
  Cpx.eqv_trans (cexpR_add x Real.one)
    (Cpx.eqv_trans (Cpx.mul_congr (Cpx.eqv_refl _) cexpR_one) (Cpx.mul_one _))


/-! ## The least Lipschitz constant is `2π` -/

theorem natR_eight : Real.Eqv (Real.natR 8) eightR :=
  Real.eqv_trans (Real.natR_succ 7) (Real.eqv_trans (Real.add_congr (Real.eqv_trans (Real.natR_succ 6)
    (Real.add_congr (Real.eqv_trans (Real.natR_succ 5) (Real.add_congr (Real.eqv_trans (Real.natR_succ 4)
      (Real.add_congr (Real.eqv_trans (Real.natR_succ 3) (Real.add_congr (Real.eqv_trans (Real.natR_succ 2)
        (Real.add_congr (Real.eqv_trans (Real.natR_succ 1) (Real.add_congr (Real.eqv_trans (Real.natR_succ 0)
          (Real.add_congr Real.natR_zero (Real.eqv_refl _))) (Real.eqv_refl _))) (Real.eqv_refl _)))
        (Real.eqv_refl _))) (Real.eqv_refl _))) (Real.eqv_refl _))) (Real.eqv_refl _))) (Real.eqv_refl _))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [])
      (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (1 + 1 + (1 + 1) + (1 + 1 + (1 + 1))) rfl))

theorem twoPi_le_natR : Real.Le twoPi (Real.natR 8) :=
  Real.le_congr' (Real.eqv_refl _) (Real.eqv_symm natR_eight) twoPi_le_eight

/-- `X ≤ Y + C/2ⁿ` for every `n`, with `0 ≤ C ≤ c` natural, gives `X ≤ Y`. -/
theorem le_of_forall_le_add_mul {X Y C : Real} (c : Nat) (hC : Real.Le C (Real.natR c))
    (h : ∀ n, Real.Le X (Real.add Y (Real.mul C (Real.ofRat (SFrac.dyadic n))))) : Real.Le X Y :=
  Real.le_of_not_lt fun hlt =>
    let ⟨k, hk⟩ := Real.exists_dyadic_lt_of_pos hlt
    let D := Real.ofRat (SFrac.dyadic (k + c))
    have h1 : Real.Le (Real.mul C D) (Real.ofRat (SFrac.dyadic k)) :=
      Real.le_trans' (Real.le_congr' (Real.mul_comm _ _) (Real.eqv_trans (Real.mul_comm _ _)
          (Real.eqv_symm (Real.ofRat_mul _ _)))
        (Real.mul_le_mul_of_nonNeg_left hC (Real.nonNeg_ofRat (SFrac.dyadic_nonneg _))))
        ((Real.le_ofRat_iff _ _).2 (SFrac.mul_dyadic_le (Real.le_two_pow c) k))
    have h2 : Real.Le (Real.add X (Real.neg Y)) (Real.mul C D) :=
      Real.nonNeg_congr (Ring.eqv_of_check Real.cring (Ring.env Real.cring [X, Y, Real.mul C D])
        (Ring.v 1 + Ring.v 2 + -Ring.v 0) (Ring.v 2 + -(Ring.v 0 + -Ring.v 1)) rfl) (h (k + c))
    Real.not_lt_of_le (Real.le_trans' h2 h1) hk

/-- One level: if `k = K + j` and `(k − K)/2^{m+2} ≤ E`, then `|e(K) − e(k)| ≤ 2π E`. -/
theorem absC_cexpW_le_twoPi {K k : Weight} {j m : Nat} {E : SFrac}
    (hj : Isometric k (zadd K (zofNat j)))
    (hE : SFrac.le (SFrac.add (SFrac.dyad k (m + 2)) (SFrac.neg (SFrac.dyad K (m + 2)))) E) :
    Real.Le (absC (Cpx.add (cexpW K (m + 2)) (Cpx.neg (cexpW k (m + 2))))) (Real.mul twoPi (Real.ofRat E)) := by
  let J := Real.natR j
  let D := Real.ofRat (SFrac.dyadic (m + 2))
  let T := twoPowR (m + 2)
  let c := chord m
  have hJD : Real.Le (Real.mul J D) (Real.ofRat E) :=
    Real.le_congr' (Real.eqv_symm (Real.ofRat_mul (SFrac.ofNat j) (SFrac.dyadic (m + 2)))) (Real.eqv_refl _)
      ((Real.le_ofRat_iff (SFrac.mul (SFrac.ofNat j) (SFrac.dyadic (m + 2))) E).2
        (SFrac.le_congr (Real.dyad_sub_eqv hj (m + 2)) (SFrac.eqv_refl _) hE))
  have e1 : Real.Eqv (Real.mul (Real.mul J D) (Real.mul T c)) (Real.mul (Real.mul J c) (Real.mul T D)) :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [J, D, T, c])
      (Ring.v 0 * Ring.v 1 * (Ring.v 2 * Ring.v 3)) (Ring.v 0 * Ring.v 3 * (Ring.v 2 * Ring.v 1)) rfl
  have e2 : Real.Eqv (Real.mul J c) (Real.mul (Real.mul J D) (per m)) :=
    Real.eqv_symm (Real.eqv_trans e1 (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (twoPowR_mul_dyadic (m + 2)))
      (Real.mul_one _)))
  have h1 : Real.Le (Real.mul J c) (Real.mul (Real.ofRat E) twoPi) :=
    Real.le_congr' (Real.eqv_symm e2) (Real.eqv_refl _)
      (Real.mul_le_mul' hJD (per_le_twoPi m) (Real.nonNeg_mul (Real.natR_nonneg j)
        (Real.nonNeg_ofRat (SFrac.dyadic_nonneg _))) nonNeg_twoPi)
  exact Real.le_congr' (absC_sub_comm _ _) (Real.mul_comm _ _)
    (Real.le_trans' (absC_cexpW_sub_le_chord hj m) h1)

/-- The final bookkeeping, over abstract reals. -/
theorem final_bound_aux {N d P E F : Real} (hF : Real.Eqv F (Real.add E d)) :
    Real.Eqv (Real.add (Real.mul N d) (Real.add (Real.mul P F) (Real.mul N d)))
      (Real.add (Real.mul P E) (Real.mul (Real.add (Real.add N N) P) d)) :=
  Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.add_congr (Real.mul_congr (Real.eqv_refl _) hF)
      (Real.eqv_refl _)))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [N, d, P, E])
      (Ring.v 0 * Ring.v 1 + (Ring.v 2 * (Ring.v 3 + Ring.v 1) + Ring.v 0 * Ring.v 1))
      (Ring.v 2 * Ring.v 3 + (Ring.v 0 + Ring.v 0 + Ring.v 2) * Ring.v 1) rfl)

/-- **`2π` is a Lipschitz constant of `e`** (the least: `twoPi_least`): `|θ − φ| ≤ e` gives
`|e(θ) − e(φ)| ≤ 2π e`. -/
theorem absC_cexpR_sub_le {θ φ : Real} {e : SFrac} (h : Real.DistLe θ φ e) :
    Real.Le (absC (Cpx.add (cexpR θ) (Cpx.neg (cexpR φ)))) (Real.mul twoPi (Real.ofRat e)) := by
  let C := Real.add (Real.add (Real.natR 16) (Real.natR 16)) twoPi
  have hC : Real.Le C (Real.natR 40) :=
    Real.le_congr' (Real.eqv_refl _)
      (Real.eqv_trans (Real.add_congr (Real.eqv_symm (Real.ofRat_add _ _)) (Real.eqv_refl _))
        (Real.eqv_trans (Real.eqv_symm (Real.ofRat_add _ _))
          ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_symm (SFrac.eqv_trans (SFrac.ofNat_add 32 8)
            (SFrac.add_congr (SFrac.ofNat_add 16 16) (SFrac.eqv_refl _)))))))
      (Real.add_le_add' (Real.le_refl' _) twoPi_le_natR)
  refine le_of_forall_le_add_mul 40 hC fun n => ?_
  let K := Real.apxW θ n
  let k := Real.apxW φ n
  let dn := SFrac.dyadic n
  let d2 := SFrac.dyadic (n + 2)
  -- the approximants are within `e + 1/2ⁿ`
  have hd : SFrac.le (SFrac.dist (Real.apx θ n) (Real.apx φ n)) (SFrac.add e dn) :=
    SFrac.le_trans (SFrac.dist_triangle _ (θ.seq (n + 2)) _)
      (SFrac.le_trans (SFrac.add_le_add (SFrac.le_congr (SFrac.dist_comm _ _) (SFrac.eqv_refl _)
          (Real.dist_seq_apx θ n))
        (SFrac.le_trans (SFrac.dist_triangle _ (φ.seq (n + 2)) _)
          (SFrac.add_le_add (h (n + 2)) (Real.dist_seq_apx φ n))))
        (SFrac.le_congr (SFrac.eqv_symm (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [e, d2])
            (Ring.v 1 + (Ring.v 0 + (Ring.v 1 + Ring.v 1) + Ring.v 1))
            (Ring.v 0 + ((Ring.v 1 + Ring.v 1) + (Ring.v 1 + Ring.v 1))) rfl))
          (SFrac.add_congr (SFrac.eqv_refl e) (SFrac.eqv_trans
            (SFrac.add_congr (SFrac.dyadic_add_dyadic (n + 1)) (SFrac.dyadic_add_dyadic (n + 1)))
            (SFrac.dyadic_add_dyadic n)))
          (SFrac.le_refl _)))
  have hs := Real.sub_le_of_dist_le hd
  -- middle: `|e(K) − e(k)| ≤ 2π (e + 1/2ⁿ)`
  have hmid : Real.Le (absC (Cpx.add (cexpW K (n + 2)) (Cpx.neg (cexpW k (n + 2)))))
      (Real.mul twoPi (Real.ofRat (SFrac.add e dn))) :=
    (zle_total K k).elim
      (fun hz => let ⟨j, hj⟩ := Real.exists_nat_of_zle hz
        absC_cexpW_le_twoPi hj hs.2)
      (fun hz => let ⟨j, hj⟩ := Real.exists_nat_of_zle hz
        Real.le_congr' (absC_sub_comm _ _) (Real.eqv_refl _) (absC_cexpW_le_twoPi hj hs.1))
  -- ends: `|e(θ) − e(K)| ≤ 16/2ⁿ`, `|e(k) − e(φ)| ≤ 16/2ⁿ`
  have h16 : Real.Eqv (Real.ofRat (SFrac.add (SFrac.mul (SFrac.ofNat 8) dn) (SFrac.mul (SFrac.ofNat 8) dn)))
      (Real.mul (Real.natR 16) (Real.ofRat dn)) :=
    Real.eqv_trans ((Real.ofRat_eqv_iff _ _).2 (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring
        (Ring.env SFrac.cring [SFrac.ofNat 8, dn]) (Ring.v 0 * Ring.v 1 + Ring.v 0 * Ring.v 1)
        ((Ring.v 0 + Ring.v 0) * Ring.v 1) rfl)
      (SFrac.mul_congr (SFrac.eqv_symm (SFrac.ofNat_add 8 8)) (SFrac.eqv_refl _)))) (Real.ofRat_mul _ _)
  have hA : Real.Le (absC (Cpx.add (cexpR θ) (Cpx.neg (cexpW K (n + 2))))) (Real.mul (Real.natR 16) (Real.ofRat dn)) :=
    Real.le_congr' (Real.eqv_refl _) h16 (absC_le_of_cclose (cclose_cexpR_apx θ n)
      (SFrac.mul_nonneg (SFrac.ofNat_nonneg 8) (SFrac.dyadic_nonneg n)))
  have hB : Real.Le (absC (Cpx.add (cexpW k (n + 2)) (Cpx.neg (cexpR φ)))) (Real.mul (Real.natR 16) (Real.ofRat dn)) :=
    Real.le_congr' (absC_sub_comm _ _) h16 (absC_le_of_cclose (cclose_cexpR_apx φ n)
      (SFrac.mul_nonneg (SFrac.ofNat_nonneg 8) (SFrac.dyadic_nonneg n)))
  -- triangle
  let u := cexpR θ
  let v := cexpR φ
  let W := cexpW K (n + 2)
  let W' := cexpW k (n + 2)
  have esplit : Cpx.Eqv (Cpx.add u (Cpx.neg v))
      (Cpx.add (Cpx.add u (Cpx.neg W)) (Cpx.add (Cpx.add W (Cpx.neg W')) (Cpx.add W' (Cpx.neg v)))) :=
    Ring.eqv_of_check Cpx.cring (Ring.env Cpx.cring [u, v, W, W'])
      (Ring.v 0 + -Ring.v 1) (Ring.v 0 + -Ring.v 2 + (Ring.v 2 + -Ring.v 3 + (Ring.v 3 + -Ring.v 1))) rfl
  have htri : Real.Le (absC (Cpx.add u (Cpx.neg v)))
      (Real.add (absC (Cpx.add u (Cpx.neg W)))
        (Real.add (absC (Cpx.add W (Cpx.neg W'))) (absC (Cpx.add W' (Cpx.neg v))))) :=
    Real.le_congr' (Real.eqv_symm (absC_congr esplit)) (Real.eqv_refl _)
      (Real.le_trans' (absC_add_le _ _) (Real.add_le_add' (Real.le_refl' _) (absC_add_le _ _)))
  have efin := final_bound_aux (N := Real.natR 16) (d := Real.ofRat dn) (P := twoPi) (E := Real.ofRat e)
    (Real.ofRat_add e dn)
  exact Real.le_trans' htri (Real.le_congr' (Real.eqv_refl _) efin
    (Real.add_le_add' hA (Real.add_le_add' hmid hB)))

theorem chord_as_e (m : Nat) :
    Cpx.Eqv (cexpR (Real.ofRat (SFrac.dyad (zofNat 1) (m + 2)))) (rotUp m) :=
  Cpx.eqv_trans (cexpR_dyad (zofNat 1) m) (Cpx.eqv_trans (cexpW_ofNat 1 (m+2)) (Ring.CRing.one_mul Cpx.cring _))

theorem dy1 (n : Nat) : SFrac.Eqv (SFrac.dyad (zofNat 1) n) (SFrac.dyadic n) :=
  Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.dyadic n]) (Ring.v 0) (Ring.v 0) rfl

/-- **`2π` is the least**: any Lipschitz constant of `e` is at least `2π`. -/
theorem twoPi_least {L : Real}
    (h : ∀ θ φ e, Real.DistLe θ φ e →
      Real.Le (absC (Cpx.add (cexpR θ) (Cpx.neg (cexpR φ)))) (Real.mul L (Real.ofRat e))) :
    Real.Le twoPi L := by
  have hper : ∀ m, Real.Le (per m) L := fun m => by
    let D := SFrac.dyadic (m + 2)
    let θ := Real.ofRat (SFrac.dyad (zofNat 1) (m + 2))
    have hD : Real.NonNeg (Real.ofRat D) := Real.nonNeg_ofRat (SFrac.dyadic_nonneg _)
    have hθ : Real.Eqv θ (Real.ofRat D) := (Real.ofRat_eqv_iff _ _).2 (dy1 _)
    have hc : Real.Close θ Real.zero D :=
      ⟨Real.le_of_eqv (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ])
          (Ring.v 0 + -0) (Ring.v 0) rfl) hθ),
       Real.nonNeg_congr (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm hθ))
          (Ring.eqv_of_check Real.cring (Ring.env Real.cring [θ, Real.ofRat D])
          (Ring.v 1 + Ring.v 0) (Ring.v 1 + -(0 + -Ring.v 0)) rfl)) (Real.nonNeg_add hD hD)⟩
    have h1 := h θ Real.zero D (Real.distLe_of_close hc)
    have h2 : Real.Le (chord m) (Real.mul L (Real.ofRat D)) :=
      Real.le_congr' (absC_congr (Cpx.add_congr (chord_as_e m) (Cpx.neg_congr cexpR_zero)))
        (Real.eqv_refl _) h1
    exact Real.le_congr' (Real.eqv_refl _)
      (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [twoPowR (m+2), L, Real.ofRat D])
        (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * (Ring.v 0 * Ring.v 2)) rfl)
        (Real.eqv_trans (Real.mul_congr (Real.eqv_refl L) (twoPowR_mul_dyadic (m+2))) (Real.mul_one L)))
      (Real.mul_le_mul_of_nonNeg_left h2 (nonNeg_twoPowR (m + 2)))
  exact le_of_forall_le_add fun n =>
    Real.le_trans' (Real.nonNeg_congr (Ring.eqv_of_check Real.cring
        (Ring.env Real.cring [arcSeq n, twoPi, Real.ofRat (SFrac.dyadic n)])
        (Ring.v 2 + -(Ring.v 1 + -Ring.v 0)) (Ring.v 0 + Ring.v 2 + -Ring.v 1) rfl)
        (close_arcSeq_twoPi n).2)
      (Real.add_le_add' (hper (n + 3)) (Real.le_refl' _))

end Circle

end Geometry
