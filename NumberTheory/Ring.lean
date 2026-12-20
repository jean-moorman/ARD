/-!
# A normalizer for commutative rings up to a relation

`CRing R` is a commutative ring on `R` up to a relation `eqv`: the operations respect `eqv`, and
the ring laws hold up to `eqv`. Rationals, Gaussian rationals and `ℚ(√5)` are all of this kind
(setoids, not quotients).

**Proof by reflection.** A ring expression (`Expr`: variables, `0`, `1`, `+`, `·`, `−`) is
flattened into a list of signed monomials (`norm`); each monomial's variables are sorted
(`sortP`), and opposite terms cancel (`cancel`). If the difference of two expressions cancels to
nothing (`check e₁ e₂ = true`, computed by the kernel), the two expressions are related in every
`CRing` under every assignment of the variables (`eqv_of_check`). Only soundness is proved; the
check is also complete for identities of commutative rings, but that is not needed.

Usage: `Ring.eqv_of_check K (Ring.env K [a, b, c]) e₁ e₂ rfl`, where `e₁`, `e₂` are written with
`v 0, v 1, v 2`, numerals, and `+`, `*`, `-`, and their evaluations unfold to the goal's two
sides. A numeral `n` is `1 + ⋯ + 1` (`numeral`); `0` and `1` evaluate to the ring's `0` and `1`.

No axioms.
-/

namespace NumberTheory

namespace Ring

universe u

/-- A commutative ring up to a relation. -/
structure CRing (R : Type u) where
  eqv : R → R → Prop
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c
  add_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (add a b) (add a' b')
  mul_congr : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (mul a b) (mul a' b')
  neg_congr : ∀ {a a'}, eqv a a' → eqv (neg a) (neg a')
  add_assoc : ∀ a b c, eqv (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, eqv (add a b) (add b a)
  add_zero : ∀ a, eqv (add a zero) a
  add_neg : ∀ a, eqv (add a (neg a)) zero
  mul_assoc : ∀ a b c, eqv (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, eqv (mul a b) (mul b a)
  mul_one : ∀ a, eqv (mul a one) a
  mul_add : ∀ a b c, eqv (mul a (add b c)) (add (mul a b) (mul a c))

namespace CRing

variable {R : Type u} (K : CRing R)

theorem zero_add (a : R) : K.eqv (K.add K.zero a) a := K.trans (K.add_comm _ _) (K.add_zero a)

theorem one_mul (a : R) : K.eqv (K.mul K.one a) a := K.trans (K.mul_comm _ _) (K.mul_one a)

theorem add_left_comm (a b c : R) :
    K.eqv (K.add a (K.add b c)) (K.add b (K.add a c)) :=
  K.trans (K.symm (K.add_assoc a b c))
    (K.trans (K.add_congr (K.add_comm a b) (K.refl c)) (K.add_assoc b a c))

theorem mul_left_comm (a b c : R) :
    K.eqv (K.mul a (K.mul b c)) (K.mul b (K.mul a c)) :=
  K.trans (K.symm (K.mul_assoc a b c))
    (K.trans (K.mul_congr (K.mul_comm a b) (K.refl c)) (K.mul_assoc b a c))

theorem add_mul (a b c : R) : K.eqv (K.mul (K.add a b) c) (K.add (K.mul a c) (K.mul b c)) :=
  K.trans (K.mul_comm _ _)
    (K.trans (K.mul_add c a b) (K.add_congr (K.mul_comm c a) (K.mul_comm c b)))

/-- `x = x + x` only for `x = 0`. -/
theorem eqv_zero_of_eqv_add_self {x : R} (h : K.eqv x (K.add x x)) : K.eqv x K.zero :=
  K.symm (K.trans (K.symm (K.add_neg x))
    (K.trans (K.add_congr h (K.refl _))
      (K.trans (K.add_assoc x x (K.neg x))
        (K.trans (K.add_congr (K.refl x) (K.add_neg x)) (K.add_zero x)))))

theorem mul_zero (a : R) : K.eqv (K.mul a K.zero) K.zero :=
  K.eqv_zero_of_eqv_add_self
    (K.trans (K.mul_congr (K.refl a) (K.symm (K.add_zero K.zero))) (K.mul_add a _ _))

theorem zero_mul (a : R) : K.eqv (K.mul K.zero a) K.zero := K.trans (K.mul_comm _ _) (K.mul_zero a)

/-- If `a + b = 0` then `b = −a`. -/
theorem neg_unique {a b : R} (h : K.eqv (K.add a b) K.zero) : K.eqv b (K.neg a) :=
  K.trans (K.symm (K.add_zero b))
    (K.trans (K.add_congr (K.refl b) (K.symm (K.add_neg a)))
      (K.trans (K.symm (K.add_assoc b a (K.neg a)))
        (K.trans (K.add_congr (K.trans (K.add_comm b a) h) (K.refl _)) (K.zero_add _))))

theorem neg_neg (a : R) : K.eqv (K.neg (K.neg a)) a :=
  K.symm (K.neg_unique (K.trans (K.add_comm _ _) (K.add_neg a)))

theorem neg_zero : K.eqv (K.neg K.zero) K.zero :=
  K.symm (K.neg_unique (K.add_zero K.zero))

theorem add_add_add_comm (a b c d : R) :
    K.eqv (K.add (K.add a b) (K.add c d)) (K.add (K.add a c) (K.add b d)) :=
  K.trans (K.add_assoc a b _)
    (K.trans (K.add_congr (K.refl a) (K.add_left_comm b c d)) (K.symm (K.add_assoc a c _)))

theorem neg_add (a b : R) : K.eqv (K.neg (K.add a b)) (K.add (K.neg a) (K.neg b)) :=
  K.symm (K.neg_unique (K.trans (K.add_add_add_comm a b _ _)
    (K.trans (K.add_congr (K.add_neg a) (K.add_neg b)) (K.add_zero _))))

theorem neg_mul_left (a b : R) : K.eqv (K.mul (K.neg a) b) (K.neg (K.mul a b)) :=
  K.neg_unique (K.trans (K.symm (K.add_mul a (K.neg a) b))
    (K.trans (K.mul_congr (K.add_neg a) (K.refl b)) (K.zero_mul b)))

theorem neg_mul_right (a b : R) : K.eqv (K.mul a (K.neg b)) (K.neg (K.mul a b)) :=
  K.trans (K.mul_comm _ _) (K.trans (K.neg_mul_left b a) (K.neg_congr (K.mul_comm b a)))

theorem neg_mul_neg (a b : R) : K.eqv (K.mul (K.neg a) (K.neg b)) (K.mul a b) :=
  K.trans (K.neg_mul_left a _) (K.trans (K.neg_congr (K.neg_mul_right a b)) (K.neg_neg _))

/-- If `a − b = 0` then `a = b`. -/
theorem eqv_of_add_neg_eqv_zero {a b : R} (h : K.eqv (K.add a (K.neg b)) K.zero) : K.eqv a b :=
  K.trans (K.symm (K.neg_neg a))
    (K.trans (K.neg_congr (K.symm (K.neg_unique h))) (K.neg_neg b))

end CRing

/-! ## Expressions -/

/-- Ring expressions over numbered variables. -/
inductive Expr where
  | var : Nat → Expr
  | zero : Expr
  | one : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => Expr.add a (Expr.neg b)⟩
/-- The numeral `n` as an expression: `0`, `1`, and `n + 1 = n + 1` above. -/
def numeral : Nat → Expr
  | 0 => Expr.zero
  | 1 => Expr.one
  | n + 2 => Expr.add (numeral (n + 1)) Expr.one

instance (n : Nat) : OfNat Expr n := ⟨numeral n⟩

/-- The `n`-th variable. -/
def v (n : Nat) : Expr := Expr.var n

section Eval

variable {R : Type u} (K : CRing R)

/-- Evaluate an expression, given values for the variables. -/
def eval (ρ : Nat → R) : Expr → R
  | .var n => ρ n
  | .zero => K.zero
  | .one => K.one
  | .add a b => K.add (eval ρ a) (eval ρ b)
  | .mul a b => K.mul (eval ρ a) (eval ρ b)
  | .neg a => K.neg (eval ρ a)

/-- Values for the variables from a list (`0` past its end). -/
def env : List R → Nat → R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: l, n + 1 => env l n

end Eval

/-! ## Signed monomials -/

/-- A signed monomial: `true` for a negative sign, and the variables multiplied. -/
abbrev Term := Bool × List Nat

/-- A sum of signed monomials. -/
abbrev Poly := List Term

def xorB : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def negT : Term → Term
  | (s, m) => (!s, m)

def mulT : Term → Term → Term
  | (s, m), (s', m') => (xorB s s', m ++ m')

def negP : Poly → Poly
  | [] => []
  | t :: p => negT t :: negP p

def scaleP (t : Term) : Poly → Poly
  | [] => []
  | u :: q => mulT t u :: scaleP t q

def mulP : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => scaleP t q ++ mulP p q

/-- Flatten an expression into signed monomials. -/
def norm : Expr → Poly
  | .var n => [(false, [n])]
  | .zero => []
  | .one => [(false, [])]
  | .add a b => norm a ++ norm b
  | .mul a b => mulP (norm a) (norm b)
  | .neg a => negP (norm a)

def insertN (n : Nat) : List Nat → List Nat
  | [] => [n]
  | k :: m => bif Nat.ble n k then n :: k :: m else k :: insertN n m

def sortN : List Nat → List Nat
  | [] => []
  | n :: m => insertN n (sortN m)

def sortT : Term → Term
  | (s, m) => (s, sortN m)

def sortP : Poly → Poly
  | [] => []
  | t :: p => sortT t :: sortP p

def eqListB : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: l' => Nat.beq a b && eqListB l l'

/-- The two terms have opposite signs and the same variables. -/
def oppB : Term → Term → Bool
  | (s, m), (s', m') => xorB s s' && eqListB m m'

/-- Add a term to a sum, cancelling it against an opposite term if there is one. -/
def addT (t : Term) : Poly → Poly
  | [] => [t]
  | u :: p => bif oppB t u then p else u :: addT t p

def cancel : Poly → Poly
  | [] => []
  | t :: p => addT t (cancel p)

def isNilB : Poly → Bool
  | [] => true
  | _ :: _ => false

/-- The difference of `e₁` and `e₂` cancels to nothing. -/
def check (e₁ e₂ : Expr) : Bool := isNilB (cancel (sortP (norm e₁ ++ negP (norm e₂))))

/-! ## Soundness -/

theorem eqListB_sound : ∀ {l l' : List Nat}, eqListB l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: l', h => by
    change (Nat.beq a b && eqListB l l') = true at h
    cases hb : Nat.beq a b with
    | false => rw [hb] at h; exact Bool.noConfusion h
    | true =>
      rw [hb] at h
      rw [Nat.eq_of_beq_eq_true hb, eqListB_sound (h : eqListB l l' = true)]

section Sound

variable {R : Type u} (K : CRing R) (ρ : Nat → R)

def evalMono : List Nat → R
  | [] => K.one
  | n :: m => K.mul (ρ n) (evalMono m)

def evalTerm : Term → R
  | (false, m) => evalMono K ρ m
  | (true, m) => K.neg (evalMono K ρ m)

def evalPoly : Poly → R
  | [] => K.zero
  | t :: p => K.add (evalTerm K ρ t) (evalPoly p)

theorem evalPoly_append : ∀ p q : Poly,
    K.eqv (evalPoly K ρ (p ++ q)) (K.add (evalPoly K ρ p) (evalPoly K ρ q))
  | [], _ => K.symm (K.zero_add _)
  | _ :: p, q =>
    K.trans (K.add_congr (K.refl _) (evalPoly_append p q)) (K.symm (K.add_assoc _ _ _))

theorem evalTerm_neg : ∀ t : Term, K.eqv (evalTerm K ρ (negT t)) (K.neg (evalTerm K ρ t))
  | (false, _) => K.refl _
  | (true, _) => K.symm (K.neg_neg _)

theorem evalPoly_neg : ∀ p : Poly, K.eqv (evalPoly K ρ (negP p)) (K.neg (evalPoly K ρ p))
  | [] => K.symm K.neg_zero
  | t :: p =>
    K.trans (K.add_congr (evalTerm_neg K ρ t) (evalPoly_neg p)) (K.symm (K.neg_add _ _))

theorem evalMono_append : ∀ m m' : List Nat,
    K.eqv (evalMono K ρ (m ++ m')) (K.mul (evalMono K ρ m) (evalMono K ρ m'))
  | [], _ => K.symm (K.one_mul _)
  | _ :: m, m' =>
    K.trans (K.mul_congr (K.refl _) (evalMono_append m m')) (K.symm (K.mul_assoc _ _ _))

theorem evalTerm_mul : ∀ t u : Term,
    K.eqv (evalTerm K ρ (mulT t u)) (K.mul (evalTerm K ρ t) (evalTerm K ρ u))
  | (false, m), (false, m') => evalMono_append K ρ m m'
  | (false, m), (true, m') =>
    K.trans (K.neg_congr (evalMono_append K ρ m m')) (K.symm (K.neg_mul_right _ _))
  | (true, m), (false, m') =>
    K.trans (K.neg_congr (evalMono_append K ρ m m')) (K.symm (K.neg_mul_left _ _))
  | (true, m), (true, m') =>
    K.trans (evalMono_append K ρ m m') (K.symm (K.neg_mul_neg _ _))

theorem evalPoly_scale (t : Term) : ∀ q : Poly,
    K.eqv (evalPoly K ρ (scaleP t q)) (K.mul (evalTerm K ρ t) (evalPoly K ρ q))
  | [] => K.symm (K.mul_zero _)
  | u :: q =>
    K.trans (K.add_congr (evalTerm_mul K ρ t u) (evalPoly_scale t q)) (K.symm (K.mul_add _ _ _))

theorem evalPoly_mul : ∀ p q : Poly,
    K.eqv (evalPoly K ρ (mulP p q)) (K.mul (evalPoly K ρ p) (evalPoly K ρ q))
  | [], _ => K.symm (K.zero_mul _)
  | t :: p, q =>
    K.trans (evalPoly_append K ρ _ _)
      (K.trans (K.add_congr (evalPoly_scale K ρ t q) (evalPoly_mul p q))
        (K.symm (K.add_mul _ _ _)))

theorem evalPoly_norm : ∀ e : Expr, K.eqv (evalPoly K ρ (norm e)) (eval K ρ e)
  | .var _ => K.trans (K.add_zero _) (K.mul_one _)
  | .zero => K.refl _
  | .one => K.add_zero _
  | .add a b =>
    K.trans (evalPoly_append K ρ _ _) (K.add_congr (evalPoly_norm a) (evalPoly_norm b))
  | .mul a b =>
    K.trans (evalPoly_mul K ρ _ _) (K.mul_congr (evalPoly_norm a) (evalPoly_norm b))
  | .neg a => K.trans (evalPoly_neg K ρ _) (K.neg_congr (evalPoly_norm a))

theorem evalMono_insert (n : Nat) : ∀ m : List Nat,
    K.eqv (evalMono K ρ (insertN n m)) (K.mul (ρ n) (evalMono K ρ m))
  | [] => K.refl _
  | k :: m => by
    show K.eqv (evalMono K ρ (bif Nat.ble n k then n :: k :: m else k :: insertN n m)) _
    cases Nat.ble n k with
    | true => exact K.refl _
    | false =>
      exact K.trans (K.mul_congr (K.refl _) (evalMono_insert n m)) (K.mul_left_comm _ _ _)

theorem evalMono_sort : ∀ m : List Nat, K.eqv (evalMono K ρ (sortN m)) (evalMono K ρ m)
  | [] => K.refl _
  | n :: m =>
    K.trans (evalMono_insert K ρ n _) (K.mul_congr (K.refl _) (evalMono_sort m))

theorem evalTerm_sort : ∀ t : Term, K.eqv (evalTerm K ρ (sortT t)) (evalTerm K ρ t)
  | (false, m) => evalMono_sort K ρ m
  | (true, m) => K.neg_congr (evalMono_sort K ρ m)

theorem evalPoly_sort : ∀ p : Poly, K.eqv (evalPoly K ρ (sortP p)) (evalPoly K ρ p)
  | [] => K.refl _
  | t :: p => K.add_congr (evalTerm_sort K ρ t) (evalPoly_sort p)

theorem evalTerm_opp : ∀ t u : Term, oppB t u = true →
    K.eqv (evalTerm K ρ u) (K.neg (evalTerm K ρ t))
  | (false, _), (false, _), h => Bool.noConfusion h
  | (true, _), (true, _), h => Bool.noConfusion h
  | (false, m), (true, m'), h => by
    rw [eqListB_sound (h : eqListB m m' = true)]; exact K.refl _
  | (true, m), (false, m'), h => by
    rw [eqListB_sound (h : eqListB m m' = true)]; exact K.symm (K.neg_neg _)

theorem evalPoly_addT (t : Term) : ∀ p : Poly,
    K.eqv (evalPoly K ρ (addT t p)) (K.add (evalTerm K ρ t) (evalPoly K ρ p))
  | [] => K.refl _
  | u :: p => by
    show K.eqv (evalPoly K ρ (bif oppB t u then p else u :: addT t p)) _
    cases h : oppB t u with
    | true =>
      exact K.symm (K.trans (K.symm (K.add_assoc _ _ _))
        (K.trans (K.add_congr (K.trans (K.add_congr (K.refl _) (evalTerm_opp K ρ t u h))
          (K.add_neg _)) (K.refl _)) (K.zero_add _)))
    | false =>
      exact K.trans (K.add_congr (K.refl _) (evalPoly_addT t p)) (K.add_left_comm _ _ _)

theorem evalPoly_cancel : ∀ p : Poly, K.eqv (evalPoly K ρ (cancel p)) (evalPoly K ρ p)
  | [] => K.refl _
  | t :: p => K.trans (evalPoly_addT K ρ t _) (K.add_congr (K.refl _) (evalPoly_cancel p))

theorem eq_nil_of_isNilB : ∀ {p : Poly}, isNilB p = true → p = []
  | [], _ => rfl
  | _ :: _, h => Bool.noConfusion h

/-- If the difference of two expressions cancels to nothing, they are related in every
commutative ring up to a relation, under every assignment of the variables. -/
theorem eqv_of_check (e₁ e₂ : Expr) (h : check e₁ e₂ = true) :
    K.eqv (eval K ρ e₁) (eval K ρ e₂) := by
  have hnil := eq_nil_of_isNilB h
  have h0 : K.eqv (evalPoly K ρ (cancel (sortP (norm e₁ ++ negP (norm e₂))))) K.zero := by
    rw [hnil]; exact K.refl _
  exact K.eqv_of_add_neg_eqv_zero
    (K.trans (K.symm (K.trans (evalPoly_cancel K ρ _) (K.trans (evalPoly_sort K ρ _)
      (K.trans (evalPoly_append K ρ _ _) (K.add_congr (evalPoly_norm K ρ e₁)
        (K.trans (evalPoly_neg K ρ _) (K.neg_congr (evalPoly_norm K ρ e₂)))))))) h0)

end Sound

end Ring

end NumberTheory
