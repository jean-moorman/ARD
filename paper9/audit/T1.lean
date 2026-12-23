import Geometry
open Potentiality Distinction NumberTheory Geometry Geometry.Circle

-- (a) constant map reverses ≤ on ℝ, and is its own order-preserving act mediator
theorem const_rev : (∀ x y : Real, Real.Le x y → Real.Le ((fun _ => Real.zero) y) ((fun _ : Real => Real.zero) x)) ∧
    Middle.ActIn (Middle.OrderMap Real.Le) Real.Eqv (fun _ => Real.zero) (fun _ => Real.zero) :=
  ⟨fun _ _ _ => Real.le_refl' _, Or.inl fun _ _ _ => Real.le_refl' _, fun _ => Real.eqv_refl _, fun _ => Real.eqv_refl _⟩

-- (b) reflexivity needed in doubling, and in crossed iff
theorem dbl_needs_refl : ¬ OpMediator (Middle.Dbl (fun _ _ : Unit => False)) (Middle.both id) (Middle.quarter id) :=
  fun h => (h.2 ((), ())).1
theorem crossed_needs_refl : ∃ (r : Bool → Bool → Prop) (e : Bool → Bool) (x : Bool), r (e (e x)) x ∧
    ¬ Middle.PointMediator (Middle.Dbl r) (Middle.crossed e) (x, e x) :=
  ⟨fun a b => a = true ∧ b = true, not, true, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.2.1⟩

-- (c) n = 0 : fibre over 1 is the whole circle
theorem zero_fibre (z : Cpx) : Cpx.Eqv (pow z 0) Cpx.one := Cpx.eqv_refl _

-- (d) intro definition (no respect): a half of Boolean negation up to a relation
def r4 (a b : Bool × Bool) : Prop := a.1 = b.1
theorem intro_def_gap : (∀ x, r4 ((fun p : Bool × Bool => (p.2, !p.1)) ((fun p : Bool × Bool => (p.2, !p.1)) x)) (!x.1, x.2)) ∧
    ∀ m, ¬ OpMediator r4 (fun x => (!x.1, x.2)) m := by
  refine ⟨fun _ => rfl, fun m h => ?_⟩
  have c : ∀ x y, x.1 = y.1 → (m x).1 = (m y).1 := fun x y e => h.1 e
  have k : ∀ x, (m (m x)).1 = !x.1 := h.2
  have a := k (true,true); have b := k (false,true)
  cases hh : (m (true,true)).1 <;> cases hg : (m (false,true)).1
  · have := c (m (true,true)) (false,true) hh; rw [a, hg] at this
    have t := c (m (false,true)) (false,true) hg; rw [b, hg] at t; exact Bool.noConfusion t
  · have := c (m (true,true)) (false,true) hh; rw [a, hg] at this; exact Bool.noConfusion this
  · have := c (m (true,true)) (true,true) hh; rw [a, hh] at this; exact Bool.noConfusion this
  · have := c (m (true,true)) (true,true) hh; rw [a, hh] at this; exact Bool.noConfusion this

-- (e) bareRoot cycles
theorem cyc (n : Nat) : Isometric (Middle.bareRoot (zofNat n)) (Middle.up n) := by
  rw [Middle.bareRoot_pos (isometric_refl _)]; exact isometric_refl _
example : Middle.up 1 = zofNat 2 := rfl
example : Middle.up 2 = zneg (zofNat 1) := rfl
example : Middle.up 3 = zofNat 4 := rfl
example : Middle.up 4 = zneg (zofNat 3) := rfl
example : Middle.up 0 = zofNat 0 := rfl

