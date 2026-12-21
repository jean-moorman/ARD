import Lean
import Potentiality
import Distinction
import NumberTheory.Isos
import NumberTheory.«14_TheCarryFromEmptinessReachesTheNumbers»
import NumberTheory.«15_CarryingSelfRelationIsCounting»
import Geometry.«09_TheAmbientIsLocallyAndGloballyExtendedToPoints»

/-! Checks that no named declaration built before `NumberTheory/15` (where `Nat` is shown to be
the initial fixed point of the carry) depends on `Nat`, following types, definition bodies and
proof terms, including the auxiliary terms that compiled `match` expressions produce.

Lean generates `Nat`-valued auxiliaries for every inductive type (`ctorIdx`, `sizeOf` lemmas,
constructor eliminators); they are not reported, but a named declaration that uses one is.
Fails with an error if any named declaration reaches `Nat`. Run by `scripts/audit.sh`. -/

open Lean Elab Command

/-- Constants reachable from `todo` through types and values (including theorem bodies). -/
partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then reach env rest seen else
    let seen := seen.insert n
    match env.find? n with
    | none => reach env rest seen
    | some ci =>
      let vs := match ci with
        | .thmInfo t => t.value.getUsedConstants.toList
        | .defnInfo d => d.value.getUsedConstants.toList
        | .opaqueInfo o => o.value.getUsedConstants.toList
        | _ => []
      reach env (ci.type.getUsedConstants.toList ++ vs ++ rest) seen

/-- Compiler-generated auxiliaries, which are not reported themselves. -/
def isGenerated (n : Name) : Bool :=
  n.isInternal ||
  let s := n.toString
  ["ctorIdx", "ctorElim", "sizeOf", "match_", "proof_", "noConfusion", "below", "brecOn",
   "casesOn", "recOn", "injEq", "._f", "._impl"].any (fun p => (s.splitOn p).length > 1) ||
  (match n with
   | .str _ last => ["rec", "inj", "elim", "eq", "eq_def"].contains last ||
       (last.startsWith "eq_" && (last.drop 3).all Char.isDigit)
   | _ => false)

/-- The declarations of `NumberTheory/15` that precede `natIsoCarry` (the carry itself). -/
def preNat : List Name :=
  [`NumberTheory.carry, `NumberTheory.coupling, `NumberTheory.carrySection, `NumberTheory.passage,
   `NumberTheory.carry_coupling_section, `NumberTheory.carry_section_injective,
   `NumberTheory.carry_passage_injective, `NumberTheory.carry_passage_ne_section]

elab "#nat_free" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut checked := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Potentiality).isPrefixOf mod || (`Distinction).isPrefixOf mod ||
      mod == `NumberTheory.Isos ||
      mod == `NumberTheory.«14_TheCarryFromEmptinessReachesTheNumbers» ||
      mod == `Geometry.«09_TheAmbientIsLocallyAndGloballyExtendedToPoints» ||
      preNat.contains n do continue
    if isGenerated n then continue
    if let .ctorInfo _ := ci then continue
    checked := checked + 1
    if (reach env [n] {}).contains ``Nat then bad := bad.push n
  if bad.isEmpty then
    IO.println s!"NAT-FREE PASSED: {checked} named declarations before NumberTheory/15 do not use Nat"
  else
    for b in bad.qsort (·.toString < ·.toString) do IO.println s!"uses Nat: {b}"
    throwError s!"NAT-FREE FAILED: {bad.size} declarations use Nat"

#nat_free
