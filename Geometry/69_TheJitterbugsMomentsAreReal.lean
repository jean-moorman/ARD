import Geometry.«68_TheHurwitzUnitsAreTheRotationsOfTheTetrahedron»

/-!
# 69 — The jitterbug's moments are real

(Title approved by the author 2026-12-23.) No axioms.

Module 58 counts the points and neighbours of the jitterbug's three moments where equality is decided: over the
integers and over `ℚ(√5)`. Here the counts are carried to the real flex.

* **Transfer** (`Jitter.Emb`): a map of rings that respects and reflects equality carries the twelve points to
  the twelve points and squared distances to squared distances, and reflects both (`Jitter.Emb.pt_iff`,
  `Jitter.Emb.d2_iff`). Instances: the integers in the reals (`Jitter.intEmb`) and `ℚ(√5)` in the reals
  (`Jitter.goldEmb`, faithful because `5` is no rational square).
* **Counting** (`Jitter.Count`): exactly `n` labels have a property when a list of `n` distinct labels holds
  exactly those having it.
* **The weld `(1, 1)` is the cuboctahedron** (`Jitter.real_cubo`): the real points are module 56's
  (`Jitter.weld_points`); twelve distinct points at
  length² `2`, each with exactly four others at distance² `2`; 48 ordered pairs, 24 edges.
* **The end `(1, 0)` is the octahedron** (`Jitter.real_octa`): the real points are module 56's
  (`Jitter.end_points`); the labels merge in pairs, at length² `1`.
* **The golden moment is the icosahedron** (`Jitter.real_icosa`): at `(1, φ)/√2` of the real flex, the twelve points
  `(0, ±1, ±φ)/√2` and cyclic permutations are distinct, on one sphere, each with exactly five others at distance² `2`; 60 ordered pairs, 30 edges; 120 ordered
  triples of mutual neighbours, 20 triangles.
-/

namespace Geometry

open NumberTheory
open Distinction (Weight Isometric)
open Squares (filterL mem_filterL nodup_filterL Nodup)

namespace Jitter

/-! ## Transfer along a faithful map of rings -/

/-- A map of commutative rings up to a relation that respects and reflects equality. -/
structure Emb {R S : Type} (K : Ring.CRing R) (L : Ring.CRing S) where
  f : R → S
  iff : ∀ a b, L.eqv (f a) (f b) ↔ K.eqv a b
  zero : L.eqv (f K.zero) L.zero
  one : L.eqv (f K.one) L.one
  add : ∀ a b, L.eqv (f (K.add a b)) (L.add (f a) (f b))
  mul : ∀ a b, L.eqv (f (K.mul a b)) (L.mul (f a) (f b))
  neg : ∀ a, L.eqv (f (K.neg a)) (L.neg (f a))

section
variable {R S : Type} {K : Ring.CRing R} {L : Ring.CRing S} (E : Emb K L)

def Emb.p3 (p : R × R × R) : S × S × S := (E.f p.1, E.f p.2.1, E.f p.2.2)

theorem Emb.sg (u : R) : ∀ s, L.eqv (sg L s (E.f u)) (E.f (Jitter.sg K s u))
  | true => L.refl _
  | false => L.symm (E.neg u)

/-- The points go to the points. -/
theorem Emb.pt (a b : R) : ∀ l, PEqv L (pt L (E.f a) (E.f b) l) (E.p3 (Jitter.pt K a b l))
  | (.x, s, t) => ⟨L.symm E.zero, E.sg a s, E.sg b t⟩
  | (.y, s, t) => ⟨E.sg b t, L.symm E.zero, E.sg a s⟩
  | (.z, s, t) => ⟨E.sg a s, E.sg b t, L.symm E.zero⟩

theorem d2_congr {p p' q q' : S × S × S} (h : PEqv L p p') (h' : PEqv L q q') : L.eqv (d2 L p q) (d2 L p' q') :=
  have g : ∀ {a a' b b' : S}, L.eqv a a' → L.eqv b b' →
      L.eqv (L.mul (L.add a (L.neg b)) (L.add a (L.neg b))) (L.mul (L.add a' (L.neg b')) (L.add a' (L.neg b'))) :=
    fun ha hb => L.mul_congr (L.add_congr ha (L.neg_congr hb)) (L.add_congr ha (L.neg_congr hb))
  L.add_congr (L.add_congr (g h.1 h'.1) (g h.2.1 h'.2.1)) (g h.2.2 h'.2.2)

/-- Squared distances go to squared distances. -/
theorem Emb.d2 (p q : R × R × R) : L.eqv (d2 L (E.p3 p) (E.p3 q)) (E.f (Jitter.d2 K p q)) :=
  have g : ∀ a b : R, L.eqv (L.mul (L.add (E.f a) (L.neg (E.f b))) (L.add (E.f a) (L.neg (E.f b))))
      (E.f (K.mul (K.add a (K.neg b)) (K.add a (K.neg b)))) := fun a b =>
    have s : L.eqv (L.add (E.f a) (L.neg (E.f b))) (E.f (K.add a (K.neg b))) :=
      L.symm (L.trans (E.add _ _) (L.add_congr (L.refl _) (E.neg b)))
    L.trans (L.mul_congr s s) (L.symm (E.mul _ _))
  L.trans (L.add_congr (L.trans (L.add_congr (g _ _) (g _ _)) (L.symm (E.add _ _))) (g _ _)) (L.symm (E.add _ _))

theorem pEqv_symm {p q : S × S × S} (h : PEqv L p q) : PEqv L q p := ⟨L.symm h.1, L.symm h.2.1, L.symm h.2.2⟩
theorem pEqv_trans {p q r : S × S × S} (h : PEqv L p q) (h' : PEqv L q r) : PEqv L p r :=
  ⟨L.trans h.1 h'.1, L.trans h.2.1 h'.2.1, L.trans h.2.2 h'.2.2⟩

/-- **Two of the twelve points agree iff they did before.** -/
theorem Emb.pt_iff (a b : R) (l m : Lbl) :
    PEqv L (Jitter.pt L (E.f a) (E.f b) l) (Jitter.pt L (E.f a) (E.f b) m) ↔ PEqv K (Jitter.pt K a b l) (Jitter.pt K a b m) :=
  ⟨fun h =>
    have h' := pEqv_trans (pEqv_symm (E.pt a b l)) (pEqv_trans h (E.pt a b m))
    ⟨(E.iff _ _).1 h'.1, (E.iff _ _).1 h'.2.1, (E.iff _ _).1 h'.2.2⟩,
   fun h =>
    have h' : PEqv L (E.p3 (Jitter.pt K a b l)) (E.p3 (Jitter.pt K a b m)) :=
      ⟨(E.iff _ _).2 h.1, (E.iff _ _).2 h.2.1, (E.iff _ _).2 h.2.2⟩
    pEqv_trans (E.pt a b l) (pEqv_trans h' (pEqv_symm (E.pt a b m)))⟩

/-- **Two of the twelve points are at distance² `k` iff they were before.** -/
theorem Emb.d2_iff (a b k : R) (l m : Lbl) :
    L.eqv (Jitter.d2 L (Jitter.pt L (E.f a) (E.f b) l) (Jitter.pt L (E.f a) (E.f b) m)) (E.f k) ↔
      K.eqv (Jitter.d2 K (Jitter.pt K a b l) (Jitter.pt K a b m)) k :=
  have e := L.trans (d2_congr (E.pt a b l) (E.pt a b m)) (E.d2 _ _)
  ⟨fun h => (E.iff _ _).1 (L.trans (L.symm e) h), fun h => L.trans e ((E.iff _ _).2 h)⟩

end

/-! ## Counting -/

/-- Exactly `n` elements have the property `P`. -/
def Count {α : Type} (P : α → Prop) (n : Nat) : Prop := ∃ l : List α, Nodup l ∧ (∀ a, a ∈ l ↔ P a) ∧ l.length = n

theorem count_def {α : Type} (P : α → Prop) (n : Nat) :
    Count P n = ∃ l : List α, Nodup l ∧ (∀ a, a ∈ l ↔ P a) ∧ l.length = n := rfl

theorem count_congr {α : Type} {P Q : α → Prop} {n : Nat} (h : ∀ a, P a ↔ Q a) : Count P n → Count Q n :=
  fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, fun a => (h2 a).trans (h a), h3⟩

/-- Taking one entry out of a list. -/
theorem take_out {α : Type} {a : α} : ∀ {L : List α}, a ∈ L →
    ∃ L' : List α, L.length = L'.length + 1 ∧ ∀ c, c ∈ L → c = a ∨ c ∈ L'
  | b :: L, h => (Squares.mem_cons_iff.1 h).elim
      (fun e => ⟨L, rfl, fun _ hc => (Squares.mem_cons_iff.1 hc).imp (fun h => h.trans e.symm) id⟩)
      (fun h => let ⟨L', h1, h2⟩ := take_out h
        ⟨b :: L', congrArg (· + 1) h1, fun c hc => (Squares.mem_cons_iff.1 hc).elim
          (fun e => Or.inr (e ▸ List.Mem.head _)) (fun hc => (h2 c hc).imp id (List.Mem.tail _))⟩)

theorem length_le_of_mem {α : Type} : ∀ (M L : List α), Nodup M → (∀ a, a ∈ M → a ∈ L) → M.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | a :: M, L, hM, hs =>
    let ⟨L', h1, h2⟩ := take_out (hs a (List.Mem.head _))
    h1 ▸ Nat.succ_le_succ (length_le_of_mem M L' hM.2 fun c hc =>
      (h2 c (hs c (List.Mem.tail _ hc))).elim (fun e => absurd (e ▸ hc) hM.1) id)

/-- **A count is unique.** -/
theorem count_unique {α : Type} {P : α → Prop} {n m : Nat} : Count P n → Count P m → n = m :=
  fun ⟨l, h1, h2, h3⟩ ⟨l', h1', h2', h3'⟩ => h3 ▸ h3' ▸ Nat.le_antisymm
    (length_le_of_mem l l' h1 (fun a h => (h2' a).2 ((h2 a).1 h))) (length_le_of_mem l' l h1' (fun a h => (h2 a).2 ((h2' a).1 h)))

theorem axB_iff : ∀ a b, axB a b = true ↔ a = b
  | .x, .x => ⟨fun _ => rfl, fun _ => rfl⟩
  | .y, .y => ⟨fun _ => rfl, fun _ => rfl⟩
  | .z, .z => ⟨fun _ => rfl, fun _ => rfl⟩
  | .x, .y => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .x, .z => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .y, .x => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .y, .z => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .z, .x => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .z, .y => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

theorem boolB_iff : ∀ a b, boolB a b = true ↔ a = b
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem lblB_iff : ∀ a b : Lbl, lblB a b = true ↔ a = b
  | (a, b, c), (a', b', c') =>
    ⟨fun h => by
      have ⟨h1, h2⟩ := Squares.band_true h
      have ⟨h3, h4⟩ := Squares.band_true h1
      have e1 : a = a' := (axB_iff _ _).1 h3
      have e2 : b = b' := (boolB_iff _ _).1 h4
      have e3 : c = c' := (boolB_iff _ _).1 h2
      rw [e1, e2, e3],
     fun h => by cases h; show (axB a a && boolB b b && boolB c c) = true
                 rw [(axB_iff a a).2 rfl, (boolB_iff b b).2 rfl, (boolB_iff c c).2 rfl]; rfl⟩

theorem mem_of_any {l : Lbl} : ∀ {L : List Lbl}, L.any (lblB l) = true → l ∈ L := fun h =>
  let ⟨_, ha, e⟩ := Four.any_true _ h; (lblB_iff _ _).1 e ▸ ha

/-- Every label is in the list. -/
theorem mem_labels : ∀ l : Lbl, l ∈ labels
  | (.x, true, true) => mem_of_any rfl | (.x, true, false) => mem_of_any rfl
  | (.x, false, true) => mem_of_any rfl | (.x, false, false) => mem_of_any rfl
  | (.y, true, true) => mem_of_any rfl | (.y, true, false) => mem_of_any rfl
  | (.y, false, true) => mem_of_any rfl | (.y, false, false) => mem_of_any rfl
  | (.z, true, true) => mem_of_any rfl | (.z, true, false) => mem_of_any rfl
  | (.z, false, true) => mem_of_any rfl | (.z, false, false) => mem_of_any rfl

/-- No repetitions, computed. -/
def nodupB : List Lbl → Bool
  | [] => true
  | a :: l => !(l.any (lblB a)) && nodupB l

theorem nodup_of_B : ∀ {l : List Lbl}, nodupB l = true → Nodup l
  | [], _ => trivial
  | a :: l, h => by
    have ⟨h1, h2⟩ := Squares.band_true h
    refine ⟨fun ha => ?_, nodup_of_B h2⟩
    have := Four.any_of_mem (lblB a) ha ((lblB_iff a a).2 rfl)
    rw [this] at h1; exact Bool.noConfusion h1

theorem nodup_labels : Nodup labels := nodup_of_B rfl

/-- Counting a decided property of labels. -/
theorem count_labels {P : Lbl → Prop} (q : Lbl → Bool) (h : ∀ l, q l = true ↔ P l) :
    Count P (filterL q labels).length :=
  ⟨filterL q labels, nodup_filterL q nodup_labels,
   fun a => (mem_filterL q).trans ⟨fun h' => (h a).1 h'.2, fun h' => ⟨mem_labels a, (h a).2 h'⟩⟩, rfl⟩

/-- All ordered pairs. -/
def pairsL : List (Lbl × Lbl) := Squares.bindL (fun l => Squares.mapL (fun m => (l, m)) labels) labels

theorem mem_pairsL (p : Lbl × Lbl) : p ∈ pairsL :=
  (Squares.mem_bindL _).2 ⟨p.1, mem_labels _, Squares.mapL_mem _ (mem_labels p.2)⟩

theorem nodup_pairsL : Nodup pairsL :=
  Squares.nodup_bindL _ nodup_labels
    (fun _ => Squares.nodup_mapL _ nodup_labels (fun _ _ _ _ e => congrArg Prod.snd e))
    (fun a a' b hb hb' => by
      obtain ⟨_, _, e⟩ := Squares.mem_mapL _ hb
      obtain ⟨_, _, e'⟩ := Squares.mem_mapL _ hb'
      exact (congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)

theorem count_pairs {P : Lbl × Lbl → Prop} (q : Lbl × Lbl → Bool) (h : ∀ p, q p = true ↔ P p) :
    Count P (filterL q pairsL).length :=
  ⟨filterL q pairsL, nodup_filterL q nodup_pairsL,
   fun a => (mem_filterL q).trans ⟨fun h' => (h a).1 h'.2, fun h' => ⟨mem_pairsL a, (h a).2 h'⟩⟩, rfl⟩

/-- All ordered triples whose first two are related by `r`. -/
def triplesL (r : Lbl → Lbl → Bool) : List ((Lbl × Lbl) × Lbl) :=
  Squares.bindL (fun p => Squares.mapL (fun n => (p, n)) (filterL (fun n => r p.2 n && r p.1 n) labels))
    (filterL (fun p => r p.1 p.2) pairsL)

theorem count_triples {P : Lbl → Lbl → Prop} (r : Lbl → Lbl → Bool) (h : ∀ l m, r l m = true ↔ P l m) :
    Count (fun t : (Lbl × Lbl) × Lbl => P t.1.1 t.1.2 ∧ P t.1.2 t.2 ∧ P t.1.1 t.2) (triplesL r).length := by
  refine ⟨triplesL r, ?_, ?_, rfl⟩
  · exact Squares.nodup_bindL _ (nodup_filterL _ nodup_pairsL)
      (fun p => Squares.nodup_mapL _ (nodup_filterL _ nodup_labels) (fun _ _ _ _ e => congrArg Prod.snd e))
      (fun a a' b hb hb' => by
        obtain ⟨_, _, e⟩ := Squares.mem_mapL _ hb
        obtain ⟨_, _, e'⟩ := Squares.mem_mapL _ hb'
        exact (congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)
  · intro t
    constructor
    · intro ht
      obtain ⟨p, hp, hm⟩ := (Squares.mem_bindL _).1 ht
      obtain ⟨n, hn, e⟩ := Squares.mem_mapL _ hm
      subst e
      have ⟨h2, h3⟩ := Squares.band_true ((mem_filterL _).1 hn).2
      exact ⟨(h _ _).1 ((mem_filterL _).1 hp).2, (h _ _).1 h2, (h _ _).1 h3⟩
    · intro ⟨h1, h2, h3⟩
      refine (Squares.mem_bindL _).2 ⟨t.1, (mem_filterL _).2 ⟨mem_pairsL _, (h _ _).2 h1⟩,
        Squares.mapL_mem (fun n => (t.1, n)) ((mem_filterL _).2 ⟨mem_labels t.2, ?_⟩)⟩
      show (r t.1.2 t.2 && r t.1.1 t.2) = true
      rw [(h _ _).2 h2, (h _ _).2 h3]; rfl

/-! ## The integers in the reals: the weld and the ends -/

/-- The integers in the reals. -/
def intEmb : Emb zcring Real.cring where
  f := Circle.intR
  iff := intR_eqv_iff
  zero := intR_zero
  one := intR_one
  add := intR_zadd
  mul := intR_zmul
  neg := intR_zneg

theorem zB_iff (u v : Weight) : zB u v = true ↔ Isometric u v :=
  ⟨Nat.eq_of_beq_eq_true, fun h => (Squares.natbeq_iff _ _).2 h⟩

theorem and3_iff {a b c : Bool} {A B C : Prop} (ha : a = true ↔ A) (hb : b = true ↔ B) (hc : c = true ↔ C) :
    (a && b && c) = true ↔ A ∧ B ∧ C :=
  ⟨fun h => have ⟨h1, h2⟩ := Squares.band_true h; have ⟨h3, h4⟩ := Squares.band_true h1
      ⟨ha.1 h3, hb.1 h4, hc.1 h2⟩,
   fun ⟨h1, h2, h3⟩ => by rw [ha.2 h1, hb.2 h2, hc.2 h3]; rfl⟩

theorem pzB_iff (p q : Weight × Weight × Weight) : pzB p q = true ↔ PEqv zcring p q :=
  and3_iff (zB_iff _ _) (zB_iff _ _) (zB_iff _ _)

theorem intR_two : Real.Eqv (Circle.intR (zofNat 2)) (Real.add Real.one Real.one) :=
  Real.eqv_trans (Real.eqv_trans ((intR_eqv_iff _ _).2 (isometric_symm (zofNat_add 1 1))) (intR_zadd _ _))
    (Real.add_congr intR_one intR_one)

/-- The points at weights `a, b` depend only on the weights. -/
theorem pt_congr {a a' b b' : Real} (ha : Real.Eqv a a') (hb : Real.Eqv b b') :
    ∀ l, PEqv Real.cring (pt Real.cring a b l) (pt Real.cring a' b' l) := by
  have g : ∀ {u u' : Real}, Real.Eqv u u' → ∀ s, Real.Eqv (sg Real.cring s u) (sg Real.cring s u') := fun h s =>
    match s with | true => h | false => Real.neg_congr h
  exact fun | (.x, s, t) => ⟨Real.eqv_refl _, g ha s, g hb t⟩
            | (.y, s, t) => ⟨g hb t, Real.eqv_refl _, g ha s⟩
            | (.z, s, t) => ⟨g ha s, g hb t, Real.eqv_refl _⟩

/-- Same point, on the reals. -/
def Same (a b : Real) (l m : Lbl) : Prop := PEqv Real.cring (pt Real.cring a b l) (pt Real.cring a b m)

/-- At distance² `2` (the edge of the flex), on the reals. -/
def Near2 (a b : Real) (l m : Lbl) : Prop :=
  Real.Eqv (d2 Real.cring (pt Real.cring a b l) (pt Real.cring a b m)) (Real.add Real.one Real.one)

theorem same_def (a b : Real) (l m : Lbl) :
    Same a b l m = PEqv Real.cring (pt Real.cring a b l) (pt Real.cring a b m) := rfl
theorem near2_def (a b : Real) (l m : Lbl) : Near2 a b l m =
    Real.Eqv (d2 Real.cring (pt Real.cring a b l) (pt Real.cring a b m)) (Real.add Real.one Real.one) := rfl

theorem same_int {x y : Weight} {a b : Real} (ha : Real.Eqv (Circle.intR x) a) (hb : Real.Eqv (Circle.intR y) b) (l m : Lbl) :
    pzB (pt zcring x y l) (pt zcring x y m) = true ↔ Same a b l m :=
  (pzB_iff _ _).trans ((intEmb.pt_iff x y l m).symm.trans
    ⟨fun h => pEqv_trans (pEqv_symm (pt_congr ha hb l)) (pEqv_trans h (pt_congr ha hb m)),
     fun h => pEqv_trans (pt_congr ha hb l) (pEqv_trans h (pEqv_symm (pt_congr ha hb m)))⟩)

theorem near_int {x y : Weight} {a b : Real} (ha : Real.Eqv (Circle.intR x) a) (hb : Real.Eqv (Circle.intR y) b) (l m : Lbl) :
    zB (d2 zcring (pt zcring x y l) (pt zcring x y m)) (zofNat 2) = true ↔ Near2 a b l m :=
  have e := d2_congr (L := Real.cring) (pt_congr ha hb l) (pt_congr ha hb m)
  (zB_iff _ _).trans ((intEmb.d2_iff x y (zofNat 2) l m).symm.trans
    ⟨fun h => Real.eqv_trans (Real.eqv_symm e) (Real.eqv_trans h intR_two),
     fun h => Real.eqv_trans e (Real.eqv_trans h (Real.eqv_symm intR_two))⟩)

/-- Counts that are the same at every label. -/
theorem count_each {P : Lbl → Lbl → Prop} {n : Nat} (r : Lbl → Lbl → Bool) (h : ∀ l m, r l m = true ↔ P l m)
    (hn : labels.all (fun l => Nat.beq (filterL (r l) labels).length n) = true) (l : Lbl) : Count (P l) n :=
  Nat.eq_of_beq_eq_true (Hurwitz.all_of_mem hn (mem_labels l)) ▸ count_labels (r l) (h l)

/-- The weld and the end, as boolean relations. -/
def sameZ (x y : Weight) (l m : Lbl) : Bool := pzB (pt zcring x y l) (pt zcring x y m)
def nearZ (x y : Weight) (l m : Lbl) : Bool := zB (d2 zcring (pt zcring x y l) (pt zcring x y m)) (zofNat 2)

/-- The real points at the weld are the integer points there, which are module 56's cuboctahedron (`moments_poly`). -/
theorem weld_points (l : Lbl) : PEqv Real.cring (pt Real.cring Real.one Real.one l)
    (intEmb.p3 (pt zcring (zofNat 1) (zofNat 1) l)) :=
  pEqv_trans (pt_congr (Real.eqv_symm intR_one) (Real.eqv_symm intR_one) l) (intEmb.pt _ _ l)

/-- The real points at the end are the integer points there, module 56's octahedron (`moments_poly`). -/
theorem end_points (l : Lbl) : PEqv Real.cring (pt Real.cring Real.one Real.zero l)
    (intEmb.p3 (pt zcring (zofNat 1) (zofNat 0) l)) :=
  pEqv_trans (pt_congr (Real.eqv_symm intR_one) (Real.eqv_symm intR_zero) l) (intEmb.pt _ _ l)

/-- Squared distance is symmetric. -/
theorem d2_symm (p q : Real × Real × Real) : Real.Eqv (d2 Real.cring p q) (d2 Real.cring q p) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [p.1, p.2.1, p.2.2, q.1, q.2.1, q.2.2])
    ((Ring.v 0 + -Ring.v 3) * (Ring.v 0 + -Ring.v 3) + (Ring.v 1 + -Ring.v 4) * (Ring.v 1 + -Ring.v 4) + (Ring.v 2 + -Ring.v 5) * (Ring.v 2 + -Ring.v 5))
    ((Ring.v 3 + -Ring.v 0) * (Ring.v 3 + -Ring.v 0) + (Ring.v 4 + -Ring.v 1) * (Ring.v 4 + -Ring.v 1) + (Ring.v 5 + -Ring.v 2) * (Ring.v 5 + -Ring.v 2)) rfl

/-- Being neighbours is symmetric, and no point is its own neighbour: so ordered pairs count each edge twice, and ordered
triples each triangle six times. -/
theorem near_symm {a b : Real} {l m : Lbl} (h : Near2 a b l m) : Near2 a b m l := Real.eqv_trans (d2_symm _ _) h

theorem near_irrefl {a b : Real} {l : Lbl} (h : Near2 a b l l) : False := by
  have z : Real.Eqv (d2 Real.cring (pt Real.cring a b l) (pt Real.cring a b l)) Real.zero :=
    Ring.eqv_of_check Real.cring (Ring.env Real.cring [(pt Real.cring a b l).1, (pt Real.cring a b l).2.1, (pt Real.cring a b l).2.2])
      ((Ring.v 0 + -Ring.v 0) * (Ring.v 0 + -Ring.v 0) + (Ring.v 1 + -Ring.v 1) * (Ring.v 1 + -Ring.v 1) + (Ring.v 2 + -Ring.v 2) * (Ring.v 2 + -Ring.v 2)) 0 rfl
  have e : Real.Eqv (Real.add Real.one Real.one) Real.zero := Real.eqv_trans (Real.eqv_symm h) z
  exact Real.zero_ne_one (Real.eqv_symm (Quat.eqv_zero_of_add_self e))

/-- **The weld is the cuboctahedron, on the reals**: `(1, 1)` lies on the flex; its points are module 56's
(`weld_points`; the counts alone would not single the cuboctahedron out); the twelve points are distinct, at
length² `2`, each with exactly four others at distance² `2` (radius = edge); 48 ordered pairs, 24 edges. -/
theorem real_cubo : Flex Real.one Real.one ∧
    (∀ l, PEqv Real.cring (pt Real.cring Real.one Real.one l) (intEmb.p3 (pt zcring (zofNat 1) (zofNat 1) l))) ∧
    (∀ l, Count (Same Real.one Real.one l) 1) ∧
    (∀ l, Real.Eqv (d2 Real.cring (pt Real.cring Real.one Real.one l) (origin Real.cring)) (Real.add Real.one Real.one)) ∧
    (∀ l, Count (Near2 Real.one Real.one l) 4) ∧
    Count (fun p : Lbl × Lbl => Near2 Real.one Real.one p.1 p.2) 48 :=
  ⟨moments_flex.1, weld_points, count_each (sameZ (zofNat 1) (zofNat 1)) (same_int intR_one intR_one) rfl,
   fun l => Real.eqv_trans (radius Real.cring Real.one Real.one l)
     (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + 1 * 1) (1 + 1) rfl),
   count_each (nearZ (zofNat 1) (zofNat 1)) (near_int intR_one intR_one) rfl,
   count_pairs (fun p => nearZ (zofNat 1) (zofNat 1) p.1 p.2) (fun p => near_int intR_one intR_one p.1 p.2)⟩

/-- **The end is the octahedron, on the reals**: `(1, 0)` lies on the flex; its points are module 56's
(`end_points`); each point has exactly two labels, so
there are six points, at length² `1`; each label has exactly eight labels at distance² `2`, that is, each point
four neighbours. -/
theorem real_octa : Flex Real.one Real.zero ∧
    (∀ l, PEqv Real.cring (pt Real.cring Real.one Real.zero l) (intEmb.p3 (pt zcring (zofNat 1) (zofNat 0) l))) ∧
    (∀ l, Count (Same Real.one Real.zero l) 2) ∧
    (∀ l, Real.Eqv (d2 Real.cring (pt Real.cring Real.one Real.zero l) (origin Real.cring)) Real.one) ∧
    (∀ l, Count (Near2 Real.one Real.zero l) 8) :=
  ⟨moments_flex.2, end_points, count_each (sameZ (zofNat 1) (zofNat 0)) (same_int intR_one intR_zero) rfl,
   fun l => Real.eqv_trans (radius Real.cring Real.one Real.zero l)
     (Ring.eqv_of_check Real.cring (Ring.env Real.cring []) (1 * 1 + 0 * 0) 1 rfl),
   count_each (nearZ (zofNat 1) (zofNat 0)) (near_int intR_one intR_zero) rfl⟩

/-! ## `ℚ(√5)` in the reals: the golden moment -/

/-- `a + b√5` as a real. -/
def goldR (z : Q5) : Real := Real.add (Real.ofRat z.re) (Real.mul (Real.ofRat z.im) Real.sqrt5)

/-- `p + r√5 = 0` only for `p = r = 0`. -/
theorem gold_zero {p r : SFrac} (h : Real.Eqv (Real.add (Real.ofRat p) (Real.mul (Real.ofRat r) Real.sqrt5)) Real.zero) :
    SFrac.Eqv p SFrac.zero ∧ SFrac.Eqv r SFrac.zero := by
  have hsq : Real.Eqv (Real.mul (Real.ofRat p) (Real.ofRat p)) (Real.mul (Real.ofRat SFrac.five) (Real.mul (Real.ofRat r) (Real.ofRat r))) :=
    Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat p, Real.ofRat r, Real.sqrt5])
        (Ring.v 0 * Ring.v 0) ((Ring.v 0 + Ring.v 1 * Ring.v 2) * (Ring.v 0 + -(Ring.v 1 * Ring.v 2)) + (Ring.v 2 * Ring.v 2) * (Ring.v 1 * Ring.v 1)) rfl)
      (Real.eqv_trans (Real.add_congr (Real.eqv_trans (Real.mul_congr h (Real.eqv_refl _)) (Ring.CRing.zero_mul Real.cring _))
        (Real.mul_congr Real.sqrt5_mul_self (Real.eqv_refl _))) (Ring.CRing.zero_add Real.cring _))
  have hq : SFrac.Eqv (SFrac.mul p p) (SFrac.mul SFrac.five (SFrac.mul r r)) :=
    (Real.ofRat_eqv_iff _ _).1 (Real.eqv_trans (Real.ofRat_mul p p) (Real.eqv_trans hsq
      (Real.eqv_symm (Real.eqv_trans (Real.ofRat_mul _ _) (Real.mul_congr (Real.eqv_refl _) (Real.ofRat_mul r r))))))
  cases SFrac.decEqv r SFrac.zero with
  | isTrue hr =>
    have hr' : Real.Eqv (Real.ofRat r) Real.zero := (Real.ofRat_eqv_iff _ _).2 hr
    refine ⟨(Real.ofRat_eqv_iff _ _).1 (Real.eqv_trans ?_ h), hr⟩
    exact Real.eqv_symm (Real.eqv_trans (Real.add_congr (Real.eqv_refl _)
      (Real.eqv_trans (Real.mul_congr hr' (Real.eqv_refl _)) (Ring.CRing.zero_mul Real.cring _))) (Real.add_zero _))
  | isFalse hr =>
    obtain ⟨s, hs⟩ := SFrac.exists_mul_inv r hr
    refine absurd ?_ (SFrac.no_sq_eqv_five (SFrac.mul p s))
    exact SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [p, s]) (Ring.v 0 * Ring.v 1 * (Ring.v 0 * Ring.v 1))
        (Ring.v 0 * Ring.v 0 * (Ring.v 1 * Ring.v 1)) rfl)
      (SFrac.eqv_trans (SFrac.mul_congr hq (SFrac.eqv_refl _))
        (SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.five, r, s])
            (Ring.v 0 * (Ring.v 1 * Ring.v 1) * (Ring.v 2 * Ring.v 2)) (Ring.v 0 * (Ring.v 1 * Ring.v 2 * (Ring.v 1 * Ring.v 2))) rfl)
          (SFrac.eqv_trans (SFrac.mul_congr (SFrac.eqv_refl _) (SFrac.mul_congr hs hs))
            (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [SFrac.five]) (Ring.v 0 * (1 * 1)) (Ring.v 0) rfl))))

theorem goldR_iff (z w : Q5) : Real.Eqv (goldR z) (goldR w) ↔ Q5.Eqv z w := by
  constructor
  · intro h
    have back : ∀ {a b : SFrac}, SFrac.Eqv (SFrac.add a (SFrac.neg b)) SFrac.zero → SFrac.Eqv a b := fun {a b} h =>
      SFrac.eqv_trans (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [a, b]) (Ring.v 0) ((Ring.v 0 + -Ring.v 1) + Ring.v 1) rfl)
        (SFrac.eqv_trans (SFrac.add_congr h (SFrac.eqv_refl _))
          (Ring.eqv_of_check SFrac.cring (Ring.env SFrac.cring [b]) (0 + Ring.v 0) (Ring.v 0) rfl))
    have sub : ∀ a b : SFrac, Real.Eqv (Real.ofRat (SFrac.add a (SFrac.neg b))) (Real.add (Real.ofRat a) (Real.neg (Real.ofRat b))) :=
      fun a b => Real.eqv_trans (Real.ofRat_add _ _) (Real.add_congr (Real.eqv_refl _) (Real.eqv_symm (Circle.ofRat_neg _)))
    have h0 := gold_zero (p := SFrac.add z.re (SFrac.neg w.re)) (r := SFrac.add z.im (SFrac.neg w.im))
      (Real.eqv_trans (Real.add_congr (sub _ _) (Real.mul_congr (sub _ _) (Real.eqv_refl _)))
        (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat z.re, Real.ofRat w.re, Real.ofRat z.im, Real.ofRat w.im, Real.sqrt5])
            ((Ring.v 0 + -Ring.v 1) + (Ring.v 2 + -Ring.v 3) * Ring.v 4) ((Ring.v 0 + Ring.v 2 * Ring.v 4) + -(Ring.v 1 + Ring.v 3 * Ring.v 4)) rfl)
          (Real.eqv_trans (Real.add_congr h (Real.eqv_refl _)) (Real.add_neg _))))
    exact ⟨back h0.1, back h0.2⟩
  · intro h
    exact Real.add_congr ((Real.ofRat_eqv_iff _ _).2 h.1) (Real.mul_congr ((Real.ofRat_eqv_iff _ _).2 h.2) (Real.eqv_refl _))

/-- **`ℚ(√5)` in the reals.** -/
def goldEmb : Emb Q5.cring Real.cring where
  f := goldR
  iff := goldR_iff
  zero := Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Ring.CRing.zero_mul Real.cring _)) (Real.add_zero _)
  one := Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Ring.CRing.zero_mul Real.cring _)) (Real.add_zero _)
  add z w := Real.eqv_trans (Real.add_congr (Real.ofRat_add _ _) (Real.mul_congr (Real.ofRat_add _ _) (Real.eqv_refl _)))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat z.re, Real.ofRat w.re, Real.ofRat z.im, Real.ofRat w.im, Real.sqrt5])
      ((Ring.v 0 + Ring.v 1) + (Ring.v 2 + Ring.v 3) * Ring.v 4) ((Ring.v 0 + Ring.v 2 * Ring.v 4) + (Ring.v 1 + Ring.v 3 * Ring.v 4)) rfl)
  mul z w := by
    have h1 : Real.Eqv (Real.ofRat (Q5.mul z w).re) (Real.add (Real.mul (Real.ofRat z.re) (Real.ofRat w.re))
        (Real.mul (Real.mul Real.sqrt5 Real.sqrt5) (Real.mul (Real.ofRat z.im) (Real.ofRat w.im)))) :=
      Real.eqv_trans (Real.ofRat_add _ _) (Real.add_congr (Real.ofRat_mul _ _) (Real.eqv_trans (Real.ofRat_mul _ _)
        (Real.mul_congr (Real.eqv_symm Real.sqrt5_mul_self) (Real.ofRat_mul _ _))))
    have h2 : Real.Eqv (Real.ofRat (Q5.mul z w).im) (Real.add (Real.mul (Real.ofRat z.re) (Real.ofRat w.im))
        (Real.mul (Real.ofRat z.im) (Real.ofRat w.re))) :=
      Real.eqv_trans (Real.ofRat_add _ _) (Real.add_congr (Real.ofRat_mul _ _) (Real.ofRat_mul _ _))
    exact Real.eqv_trans (Real.add_congr h1 (Real.mul_congr h2 (Real.eqv_refl _)))
      (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat z.re, Real.ofRat w.re, Real.ofRat z.im, Real.ofRat w.im, Real.sqrt5])
        ((Ring.v 0 * Ring.v 1 + (Ring.v 4 * Ring.v 4) * (Ring.v 2 * Ring.v 3)) + (Ring.v 0 * Ring.v 3 + Ring.v 2 * Ring.v 1) * Ring.v 4)
        ((Ring.v 0 + Ring.v 2 * Ring.v 4) * (Ring.v 1 + Ring.v 3 * Ring.v 4)) rfl)
  neg z := Real.eqv_trans (Real.add_congr (Real.eqv_symm (Circle.ofRat_neg _)) (Real.mul_congr (Real.eqv_symm (Circle.ofRat_neg _)) (Real.eqv_refl _)))
    (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat z.re, Real.ofRat z.im, Real.sqrt5])
      (-Ring.v 0 + -Ring.v 1 * Ring.v 2) (-(Ring.v 0 + Ring.v 1 * Ring.v 2)) rfl)

theorem goldR_one : Real.Eqv (goldR Q5.one) Real.one :=
  Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Ring.CRing.zero_mul Real.cring _)) (Real.add_zero _)

/-- The golden element of `ℚ(√5)` is the real `φ`. -/
theorem goldR_phi : Real.Eqv (goldR Q5.phi) Real.phi :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.ofRat SFrac.half, Real.sqrt5])
    (Ring.v 0 + Ring.v 0 * Ring.v 1) ((1 + Ring.v 1) * Ring.v 0) rfl

/-- `1/√2`. -/
def rhalf : Real := Real.sqrt Circle.halfR

theorem rhalf_sq : Real.Eqv (Real.mul rhalf rhalf) Circle.halfR := Real.sqrt_mul_self Circle.nonNeg_halfR

theorem rhalf_two : Real.Eqv (Real.mul rhalf (Real.mul rhalf (Real.add Real.one Real.one))) Real.one :=
  Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [rhalf]) (Ring.v 0 * (Ring.v 0 * (1 + 1)))
      (Ring.v 0 * Ring.v 0 + Ring.v 0 * Ring.v 0) rfl)
    (Real.eqv_trans (Real.add_congr rhalf_sq rhalf_sq) Circle.halfR_add_halfR)

/-- Scaling both weights scales the points. -/
def scale3 (s : Real) (p : Real × Real × Real) : Real × Real × Real := (Real.mul s p.1, Real.mul s p.2.1, Real.mul s p.2.2)

theorem pt_scale (s a b : Real) : ∀ l, PEqv Real.cring (pt Real.cring (Real.mul s a) (Real.mul s b) l) (scale3 s (pt Real.cring a b l)) := by
  have z : Real.Eqv Real.zero (Real.mul s Real.zero) := Ring.eqv_of_check Real.cring (Ring.env Real.cring [s]) 0 (Ring.v 0 * 0) rfl
  have g : ∀ u t, Real.Eqv (sg Real.cring t (Real.mul s u)) (Real.mul s (sg Real.cring t u)) := fun u t =>
    match t with
    | true => Real.eqv_refl _
    | false => Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, u]) (-(Ring.v 0 * Ring.v 1)) (Ring.v 0 * -Ring.v 1) rfl
  exact fun | (.x, t, t') => ⟨z, g a t, g b t'⟩ | (.y, t, t') => ⟨g b t', z, g a t⟩ | (.z, t, t') => ⟨g a t, g b t', z⟩

theorem d2_scale (s : Real) (p q : Real × Real × Real) :
    Real.Eqv (d2 Real.cring (scale3 s p) (scale3 s q)) (Real.mul (Real.mul s s) (d2 Real.cring p q)) :=
  Ring.eqv_of_check Real.cring (Ring.env Real.cring [s, p.1, p.2.1, p.2.2, q.1, q.2.1, q.2.2])
    ((Ring.v 0 * Ring.v 1 + -(Ring.v 0 * Ring.v 4)) * (Ring.v 0 * Ring.v 1 + -(Ring.v 0 * Ring.v 4))
      + (Ring.v 0 * Ring.v 2 + -(Ring.v 0 * Ring.v 5)) * (Ring.v 0 * Ring.v 2 + -(Ring.v 0 * Ring.v 5))
      + (Ring.v 0 * Ring.v 3 + -(Ring.v 0 * Ring.v 6)) * (Ring.v 0 * Ring.v 3 + -(Ring.v 0 * Ring.v 6)))
    (Ring.v 0 * Ring.v 0 * ((Ring.v 1 + -Ring.v 4) * (Ring.v 1 + -Ring.v 4)
      + (Ring.v 2 + -Ring.v 5) * (Ring.v 2 + -Ring.v 5) + (Ring.v 3 + -Ring.v 6) * (Ring.v 3 + -Ring.v 6))) rfl

/-- The golden weights on the flex: `1/√2` and `φ/√2`. -/
def gA : Real := Real.mul rhalf Real.one
def gB : Real := Real.mul rhalf Real.phi

theorem golden_flex : Flex gA gB :=
  ⟨Real.nonNeg_mul (Real.sqrt_nonneg _) Real.nonNeg_one, Real.nonNeg_mul (Real.sqrt_nonneg _) Real.phi_nonneg, by
    -- `s²(1 − φ + φ²) = s² · 2 = 1`
    have h : Real.Eqv (nf Real.cring gA gB) (Real.mul (Real.mul rhalf rhalf)
        (Real.add (Real.add Real.one (Real.neg Real.phi)) (Real.mul Real.phi Real.phi))) :=
      Ring.eqv_of_check Real.cring (Ring.env Real.cring [rhalf, Real.phi])
        ((Ring.v 0 * 1) * (Ring.v 0 * 1) + -((Ring.v 0 * 1) * (Ring.v 0 * Ring.v 1)) + (Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1))
        (Ring.v 0 * Ring.v 0 * ((1 + -Ring.v 1) + Ring.v 1 * Ring.v 1)) rfl
    exact Real.eqv_trans h (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) (Real.eqv_trans
        (Real.add_congr (Real.eqv_refl _) Real.phi_mul_self)
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.phi]) ((1 + -Ring.v 0) + (Ring.v 0 + 1)) (1 + 1) rfl)))
      (Real.eqv_trans (Real.mul_assoc _ _ _) rhalf_two))⟩

theorem q5B_iff (z w : Q5) : q5B z w = true ↔ Q5.Eqv z w :=
  ⟨fun h => have ⟨h1, h2⟩ := Squares.band_true h; ⟨(Hurwitz.qB_iff _ _).1 h1, (Hurwitz.qB_iff _ _).1 h2⟩,
   fun ⟨h1, h2⟩ => by
    show (qB z.re w.re && qB z.im w.im) = true
    rw [(Hurwitz.qB_iff _ _).2 h1, (Hurwitz.qB_iff _ _).2 h2]; rfl⟩

theorem pq5B_iff (p q : Q5 × Q5 × Q5) : pq5B p q = true ↔ PEqv Q5.cring p q :=
  and3_iff (q5B_iff _ _) (q5B_iff _ _) (q5B_iff _ _)

/-- The golden points on the flex, scaled from `ℚ(√5)`. -/
theorem golden_pt (l : Lbl) : PEqv Real.cring (pt Real.cring gA gB l)
    (scale3 rhalf (pt Real.cring (goldR Q5.one) (goldR Q5.phi) l)) :=
  pEqv_trans (pt_scale rhalf Real.one Real.phi l)
    (have h := pt_congr (Real.eqv_symm goldR_one) (Real.eqv_symm goldR_phi) l
     ⟨Real.mul_congr (Real.eqv_refl _) h.1, Real.mul_congr (Real.eqv_refl _) h.2.1, Real.mul_congr (Real.eqv_refl _) h.2.2⟩)

/-- Scaling by `1/√2` reflects equality. -/
theorem rhalf_cancel {x y : Real} (h : Real.Eqv (Real.mul rhalf x) (Real.mul rhalf y)) : Real.Eqv x y :=
  have t : ∀ u : Real, Real.Eqv u (Real.mul (Real.mul rhalf (Real.add Real.one Real.one)) (Real.mul rhalf u)) := fun u =>
    Real.eqv_symm (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [rhalf, u])
      (Ring.v 0 * (1 + 1) * (Ring.v 0 * Ring.v 1)) (Ring.v 0 * (Ring.v 0 * (1 + 1)) * Ring.v 1) rfl)
      (Real.eqv_trans (Real.mul_congr rhalf_two (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _)))
  Real.eqv_trans (t x) (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) h) (Real.eqv_symm (t y)))

theorem scale_iff (p q : Real × Real × Real) :
    PEqv Real.cring (scale3 rhalf p) (scale3 rhalf q) ↔ PEqv Real.cring p q :=
  ⟨fun h => ⟨rhalf_cancel h.1, rhalf_cancel h.2.1, rhalf_cancel h.2.2⟩,
   fun h => ⟨Real.mul_congr (Real.eqv_refl _) h.1, Real.mul_congr (Real.eqv_refl _) h.2.1,
     Real.mul_congr (Real.eqv_refl _) h.2.2⟩⟩

theorem same_scaled {P Q P' Q' : Real × Real × Real} (hP : PEqv Real.cring P (scale3 rhalf P'))
    (hQ : PEqv Real.cring Q (scale3 rhalf Q')) : PEqv Real.cring P' Q' ↔ PEqv Real.cring P Q :=
  ⟨fun h => pEqv_trans hP (pEqv_trans ((scale_iff P' Q').2 h) (pEqv_symm hQ)),
   fun h => (scale_iff P' Q').1 (pEqv_trans (pEqv_symm hP) (pEqv_trans h hQ))⟩

theorem golden_same (l m : Lbl) :
    pq5B (pt Q5.cring Q5.one Q5.phi l) (pt Q5.cring Q5.one Q5.phi m) = true ↔ Same gA gB l m :=
  (pq5B_iff _ _).trans ((goldEmb.pt_iff Q5.one Q5.phi l m).symm.trans (same_scaled (golden_pt l) (golden_pt m)))

theorem goldR_four : Real.Eqv (goldR four) (Real.mul (Real.add Real.one Real.one) (Real.add Real.one Real.one)) :=
  Real.eqv_trans (Real.add_congr (Real.eqv_refl _) (Ring.CRing.zero_mul Real.cring _))
    (Real.eqv_trans (Real.add_zero _) (Real.eqv_of_pointwise fun _ => rfl))

theorem golden_near (l m : Lbl) : adjQ Q5.one Q5.phi l m = true ↔ Near2 gA gB l m := by
  let D := d2 Real.cring (pt Real.cring (goldR Q5.one) (goldR Q5.phi) l) (pt Real.cring (goldR Q5.one) (goldR Q5.phi) m)
  let two := Real.add Real.one Real.one
  have e : Real.Eqv (d2 Real.cring (pt Real.cring gA gB l) (pt Real.cring gA gB m)) (Real.mul (Real.mul rhalf rhalf) D) :=
    Real.eqv_trans (d2_congr (L := Real.cring) (golden_pt l) (golden_pt m)) (d2_scale rhalf _ _)
  have h2 : Real.Eqv (Real.mul (Real.mul rhalf rhalf) two) Real.one := Real.eqv_trans (Real.mul_assoc _ _ _) rhalf_two
  refine (q5B_iff _ _).trans ((goldEmb.d2_iff Q5.one Q5.phi four l m).symm.trans ⟨fun h => ?_, fun h => ?_⟩)
  · have h' : Real.Eqv D (Real.mul two two) := Real.eqv_trans h goldR_four
    exact Real.eqv_trans e (Real.eqv_trans (Real.mul_congr (Real.eqv_refl _) h') (Real.eqv_trans (Real.eqv_symm (Real.mul_assoc _ _ _))
      (Real.eqv_trans (Real.mul_congr h2 (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _))))
  · have h' : Real.Eqv (Real.mul (Real.mul rhalf rhalf) D) two := Real.eqv_trans (Real.eqv_symm e) h
    refine Real.eqv_trans (?_ : Real.Eqv D (Real.mul two two)) (Real.eqv_symm goldR_four)
    have t : Real.Eqv D (Real.mul two (Real.mul (Real.mul rhalf rhalf) D)) :=
      Real.eqv_symm (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [two, Real.mul rhalf rhalf, D])
        (Ring.v 0 * (Ring.v 1 * Ring.v 2)) (Ring.v 1 * Ring.v 0 * Ring.v 2) rfl)
        (Real.eqv_trans (Real.mul_congr h2 (Real.eqv_refl _)) (Ring.CRing.one_mul Real.cring _)))
    exact Real.eqv_trans t (Real.mul_congr (Real.eqv_refl _) h')

def sameG (l m : Lbl) : Bool := pq5B (pt Q5.cring Q5.one Q5.phi l) (pt Q5.cring Q5.one Q5.phi m)

set_option maxRecDepth 100000 in
theorem golden_counts :
    labels.all (fun l => Nat.beq (filterL (sameG l) labels).length 1) = true ∧
    labels.all (fun l => Nat.beq (filterL (adjQ Q5.one Q5.phi l) labels).length 5) = true ∧
    (filterL (fun p : Lbl × Lbl => adjQ Q5.one Q5.phi p.1 p.2) pairsL).length = 60 ∧
    (triplesL (adjQ Q5.one Q5.phi)).length = 120 := ⟨rfl, rfl, rfl, rfl⟩

/-- **The golden points lie on one sphere**: length² `(2 + φ)/2`. -/
theorem golden_radius (l : Lbl) : Real.Eqv (d2 Real.cring (pt Real.cring gA gB l) (origin Real.cring))
    (Real.mul Circle.halfR (Real.add (Real.add Real.one Real.one) Real.phi)) :=
  Real.eqv_trans (radius Real.cring gA gB l)
    (Real.eqv_trans (Ring.eqv_of_check Real.cring (Ring.env Real.cring [rhalf, Real.phi])
        ((Ring.v 0 * 1) * (Ring.v 0 * 1) + (Ring.v 0 * Ring.v 1) * (Ring.v 0 * Ring.v 1))
        (Ring.v 0 * Ring.v 0 * (1 + Ring.v 1 * Ring.v 1)) rfl)
      (Real.mul_congr rhalf_sq (Real.eqv_trans (Real.add_congr (Real.eqv_refl _) Real.phi_mul_self)
        (Ring.eqv_of_check Real.cring (Ring.env Real.cring [Real.phi]) (1 + (Ring.v 0 + 1)) ((1 + 1) + Ring.v 0) rfl))))

/-- **The golden moment is the icosahedron, on the reals**: the points `(0, ±1, ±φ)/√2` and their cyclic
permutations. `(1, φ)/√2` lies on the flex; the twelve points are distinct, all at length² `(2 + φ)/2`, each with exactly five others at distance² `2`; 60 ordered pairs, 30 edges; 120 ordered triples of
mutual neighbours, 20 triangles. -/
theorem real_icosa : Flex gA gB ∧
    (∀ l, Count (Same gA gB l) 1) ∧
    (∀ l, Real.Eqv (d2 Real.cring (pt Real.cring gA gB l) (origin Real.cring))
      (Real.mul Circle.halfR (Real.add (Real.add Real.one Real.one) Real.phi))) ∧
    (∀ l, Count (Near2 gA gB l) 5) ∧
    Count (fun p : Lbl × Lbl => Near2 gA gB p.1 p.2) 60 ∧
    Count (fun t : (Lbl × Lbl) × Lbl => Near2 gA gB t.1.1 t.1.2 ∧ Near2 gA gB t.1.2 t.2 ∧ Near2 gA gB t.1.1 t.2) 120 :=
  ⟨golden_flex, count_each sameG golden_same golden_counts.1, golden_radius,
   count_each (adjQ Q5.one Q5.phi) golden_near golden_counts.2.1,
   golden_counts.2.2.1 ▸ count_pairs _ (fun p => golden_near p.1 p.2),
   golden_counts.2.2.2 ▸ count_triples (adjQ Q5.one Q5.phi) golden_near⟩

end Jitter

end Geometry
