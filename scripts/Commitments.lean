import Lean
import Potentiality
import Distinction
import NumberTheory
import Geometry

/-! Commitment tags (legend at the top of `CLAIMS.md`). For every named declaration of the four libraries,
follow types, definition bodies and proof terms, and report the join of the commitments reached:

* **A** (ambient): a universe is used as a term. A `Sort` other than `Prop` occurs inside a type
  or a body, not merely as the type of an outer (schematic) binder or as the type a definition
  returns: quantifying over types inside a statement (`∀ P : Type → Prop`), `Σ α : Type, α`, a
  type as a structure field, equality of types.
* **N** (infinite data): a recursive inductive type outside `Prop` (`Nat`, `Code`, `List`, …), a
  numeral, or recursion on `Acc` (`Acc.rec`, `WellFounded.fix`).
* **K** (kernel convenience): Lean's primitive quotient `Quot`. In a topos quotients exist and
  `Quot.lift` is valid (by unique choice); flagged so that each use is justified.
* **X** (extensional): `propext` or `Quot.sound`.
* **L** (logic): none of these.

Not counted as **A** (kernel plumbing whose topos reading needs no universe object): the
equality-transport constants (`Eq.mpr`, `Eq.mp`, `cast`, `congrArg`, `eq_of_heq`, …) and their
type arguments, the generated `noConfusionType`/`noConfusion` (disjointness of constructors) and
`below`/`brecOn` (structural recursion), and the annotations `outParam`, `semiOutParam`,
`optParam`, `autoParam`. The statement of every declaration of the four libraries is scanned in
full, so an equality of types *stated* there is still **A**.

Each tag is printed with a witness: a constant reached by the declaration that carries the tag
itself. Output: one tab-separated line per declaration (module, name, kind, tags, witnesses),
then a summary per module. Compiler-generated auxiliaries are omitted. -/

open Lean Elab Command

/-- The first constant found carrying each commitment. -/
structure Flags where
  a : Option Name := none
  n : Option Name := none
  k : Option Name := none
  x : Option Name := none
deriving Inhabited

def Flags.join (f g : Flags) : Flags :=
  { a := f.a <|> g.a, n := f.n <|> g.n, k := f.k <|> g.k, x := f.x <|> g.x }

def Flags.tags (f : Flags) : String :=
  let ts := (if f.a.isSome then ["A"] else []) ++ (if f.n.isSome then ["N"] else []) ++
    (if f.k.isSome then ["K"] else []) ++ (if f.x.isSome then ["X"] else [])
  if ts.isEmpty then "L" else "+".intercalate ts

def Flags.witnesses (f : Flags) : String :=
  let w (t : String) (o : Option Name) := match o with | some n => [s!"{t}:{n}"] | none => []
  " ".intercalate (w "A" f.a ++ w "N" f.n ++ w "K" f.k ++ w "X" f.x)

def isPropLevel (l : Level) : Bool := l.normalize == Level.zero

/-- A `Sort` other than `Prop` occurs in `e`. -/
def hasBigSort (e : Expr) : Bool :=
  (e.find? fun t => match t with | .sort l => !isPropLevel l | _ => false).isSome

/-- Remove the binder annotations `outParam`, `semiOutParam`, `optParam`, `autoParam`. -/
partial def unannotate (e : Expr) : Expr :=
  if e.isAppOfArity ``outParam 1 || e.isAppOfArity ``semiOutParam 1 then unannotate e.appArg!
  else if e.isAppOfArity ``optParam 2 || e.isAppOfArity ``autoParam 2 then
    unannotate e.appFn!.appArg!
  else match e with
    | .mdata _ e => unannotate e
    | e => e

/-- `e` only names a type or a type family: `∀ xs, Sort l` with no universe among the `xs`. -/
partial def isTypeFormer (e : Expr) : Bool :=
  match unannotate e with
  | .sort _ => true
  | .forallE _ d b _ => !hasBigSort d && isTypeFormer b
  | _ => false

/-- Equality transport: constants whose universe arguments only say along which family an
equality is transported. -/
def transport : List Name :=
  [``Eq, ``HEq, ``Eq.mpr, ``Eq.mp, ``cast, ``congrArg, ``congrFun, ``congr, ``Eq.symm,
   ``Eq.trans, ``Eq.subst, ``Eq.ndrec, ``Eq.rec, ``Eq.casesOn, ``Eq.refl, ``rfl, ``id,
   ``HEq.refl, ``HEq.rec, ``HEq.casesOn, ``eq_of_heq, ``heq_of_eq, ``cast_eq, ``Eq.mpr_prop,
   ``Eq.mpr_not, ``Eq.propIntro, ``of_eq_true, ``eq_self, ``Iff.intro, ``propext]

/-- Generated plumbing: disjointness of constructors, structural recursion. -/
def isPlumbing (n : Name) : Bool :=
  transport.contains n ||
  match n with
  | .str _ last => ["noConfusionType", "noConfusion", "below", "brecOn", "binductionOn",
      "ibelow"].contains last
  | _ => false

/-- A universe occurs in a body other than as a type argument of equality transport. -/
partial def hasBigSortValue (e : Expr) : Bool :=
  match e with
  | .sort l => !isPropLevel l
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let skip := match f with | .const c _ => transport.contains c | _ => false
    hasBigSortValue f || args.any fun a => !(skip && isTypeFormer a) && hasBigSortValue a
  | .lam _ d b _ | .forallE _ d b _ => hasBigSortValue d || hasBigSortValue b
  | .letE _ t v b _ => hasBigSortValue t || hasBigSortValue v || hasBigSortValue b
  | .mdata _ e | .proj _ _ e => hasBigSortValue e
  | _ => false

/-- What remains of a type after its outer binders over types or type families and its
returned sort are set aside (they are schematic). -/
partial def innerOfType (e : Expr) : List Expr :=
  match unannotate e with
  | .forallE _ d b _ => (if isTypeFormer d then [] else [unannotate d]) ++ innerOfType b
  | e => if isTypeFormer e then [] else [e]

/-- What remains of a body after its outer `fun` binders over types are set aside. -/
partial def innerOfValue : Expr → List Expr
  | .lam _ d b _ => (if isTypeFormer d then [] else [d]) ++ innerOfValue b
  | .mdata _ e => innerOfValue e
  | e => [e]

/-- The field types of a constructor (binders after its parameters). -/
partial def fieldTypes (e : Expr) (params : Nat) : List Expr :=
  match e with
  | .forallE _ d b _ => (if params == 0 then [d] else []) ++ fieldTypes b (params - 1)
  | .mdata _ e => fieldTypes e params
  | _ => []

def ctorFieldsBig (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo cv) => (fieldTypes cv.type cv.numParams).any hasBigSort
  | _ => false

partial def resultSort : Expr → Option Level
  | .forallE _ _ b _ => resultSort b
  | .mdata _ e => resultSort e
  | .sort l => some l
  | _ => none

def hasNatLit (e : Expr) : Bool :=
  (e.find? fun t => match t with | .lit (.natVal _) => true | _ => false).isSome

/-- The commitments a constant carries by itself. -/
def ownFlags (env : Environment) (n : Name) (ci : ConstantInfo) : Flags :=
  let vals := match ci with
    | .thmInfo t => [t.value] | .defnInfo d => [d.value] | .opaqueInfo o => [o.value] | _ => []
  let innerA := !isPlumbing n &&
    ((innerOfType ci.type).any hasBigSort || (vals.flatMap innerOfValue).any hasBigSortValue)
  let ctorA := match ci with
    | .inductInfo iv => iv.ctors.any (ctorFieldsBig env)
    | .ctorInfo _ => ctorFieldsBig env n
    | _ => false
  let recData := match ci with
    | .inductInfo iv => iv.isRec && !((resultSort iv.type).map isPropLevel).getD false
    | _ => false
  let natLit := hasNatLit ci.type || vals.any hasNatLit
  { a := if innerA || ctorA then some n else none
    n := if recData || natLit || n == ``Acc.rec || n == ``WellFounded.fix then some n else none
    k := if n == ``Quot then some n else none
    x := if n == ``propext || n == ``Quot.sound then some n else none }

/-- The constants a constant uses directly. For an inductive type, its constructors' types too. -/
def deps (env : Environment) (ci : ConstantInfo) : List Name :=
  let vs := match ci with
    | .thmInfo t => t.value.getUsedConstants.toList
    | .defnInfo d => d.value.getUsedConstants.toList
    | .opaqueInfo o => o.value.getUsedConstants.toList
    | _ => []
  let cs := match ci with
    | .inductInfo iv => iv.ctors.flatMap fun c => match env.find? c with
        | some cc => cc.type.getUsedConstants.toList
        | none => []
    | _ => []
  ci.type.getUsedConstants.toList ++ vs ++ cs

/-- The join of the commitments reached from `n`, memoized. -/
partial def flagsOf (env : Environment) (n : Name) : StateM (NameMap Flags × NameSet) Flags := do
  if let some f := (← get).1.find? n then return f
  if (← get).2.contains n then return {}
  modify fun (m, s) => (m, s.insert n)
  match env.find? n with
  | none => return {}
  | some ci =>
    let mut acc := ownFlags env n ci
    for d in deps env ci do
      if d != n then acc := acc.join (← flagsOf env d)
    modify fun (m, s) => (m.insert n acc, s)
    return acc

def auxSuffixes : List String :=
  ["rec", "recOn", "casesOn", "below", "brecOn", "ctorIdx", "ctorElim", "ctorElimType",
   "noConfusion", "noConfusionType", "inj", "injEq", "sizeOf_spec", "elim", "go", "eq"]

def isAux (n : Name) : Bool :=
  n.isInternal ||
  (let s := n.toString; (s.splitOn ".match_").length > 1 || (s.splitOn ".proof_").length > 1) ||
  (match n with | .str _ last => auxSuffixes.contains last | _ => false)

elab "#commitments" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  let mut perMod : NameMap (NameMap Nat) := {}
  let mut st : NameMap Flags × NameSet := ({}, {})
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless [`Potentiality, `Distinction, `NumberTheory, `Geometry].any (·.isPrefixOf mod) do
      continue
    -- `C.inj` is generated when `C` is a constructor; a structure field named `inj` is a declaration
    let isField := match n with
      | .str p "inj" => !((env.find? p).any (· matches .ctorInfo _))
      | _ => false
    if isAux n && !isField then continue
    if let .ctorInfo _ := ci then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | _ => "other"
    let (f, st') := (flagsOf env n).run st
    st := st'
    rows := rows.push s!"{mod}\t{n}\t{kind}\t{f.tags}\t{f.witnesses}"
    let m := (perMod.find? mod).getD {}
    let t := Name.mkSimple f.tags
    perMod := perMod.insert mod (m.insert t ((m.find? t).getD 0 + 1))
  for r in rows.qsort (· < ·) do IO.println r
  IO.println "== summary per module =="
  for (mod, m) in perMod.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    let parts := m.toList.map fun (t, c) => s!"{t} {c}"
    IO.println s!"{mod}\t{", ".intercalate parts}"

#commitments
