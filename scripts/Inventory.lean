import Lean
import Potentiality

/-! Prints one tab-separated line per named declaration in the `Potentiality` modules:
module, name, kind, axioms. Compiler-generated auxiliaries are omitted. -/

open Lean Elab Command

elab "#inventory_potentiality" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Potentiality).isPrefixOf mod do continue
    if n.isInternal then continue
    let s := n.toString
    if (s.splitOn ".match_").length > 1 || (s.splitOn ".proof_").length > 1 then continue
    -- auxiliaries Lean generates for the structures `Iso` and `HeytingAlg`
    if [`Potentiality.Iso, `Potentiality.HeytingAlg].any fun st =>
        [`casesOn, `ctorIdx, `mk, `noConfusion, `noConfusionType, `rec, `recOn, `mk.inj,
         `mk.injEq, `mk.noConfusion, `mk.sizeOf_spec].any fun sfx => n == st ++ sfx then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "structure"
      | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | _ => "other"
    let axs ← collectAxioms n
    let axStr := if axs.isEmpty then "none" else ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"{mod}\t{(n.replacePrefix `Potentiality .anonymous)}\t{kind}\t{axStr}"
  for r in rows.qsort (· < ·) do
    IO.println r

#inventory_potentiality
