import Lean
import Potentiality
import Distinction
import NumberTheory
import Geometry

/-! Fails unless every declaration in the `Potentiality`, `Distinction`, `NumberTheory` and `Geometry` modules depends only on
`propext` and `Quot.sound` (Lean's built-in, constructively acceptable axioms),
and no `axiom` is declared there. `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`
(native_decide) and any user axiom are rejected. -/

open Lean Elab Command

def allowed : List Name := [``propext, ``Quot.sound]

elab "#audit_potentiality" : command => do
  let env ← getEnv
  let mut rows : Array (Name × Array Name) := #[]
  let mut bad : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Potentiality).isPrefixOf mod || (`Distinction).isPrefixOf mod ||
      (`NumberTheory).isPrefixOf mod || (`Geometry).isPrefixOf mod do continue
    if let .axiomInfo _ := ci then bad := bad.push m!"declared axiom {n}"
    if n.isInternal then continue
    let axs ← collectAxioms n
    rows := rows.push (n, axs)
    let off := axs.filter (!allowed.contains ·)
    unless off.isEmpty do bad := bad.push m!"{n} uses {off}"
  let sorted := rows.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, axs) in sorted do
    logInfo m!"{n}: {if axs.isEmpty then m!"no axioms" else m!"{axs}"}"
  if bad.isEmpty then
    logInfo m!"AUDIT PASSED: {rows.size} declarations, axioms ⊆ \{propext, Quot.sound}"
  else
    throwError m!"AUDIT FAILED:\n{MessageData.joinSep bad.toList "\n"}"

#audit_potentiality
