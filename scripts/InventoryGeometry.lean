import Lean
import Geometry

/-! Prints one tab-separated line per named declaration in the `Geometry` modules: module, name, kind,
axioms. Compiler-generated auxiliaries are omitted, as in `InventoryII.lean`. Used by Paper V and later
geometry papers: each paper's `gen_inventory.py` keeps only the modules in that paper's scope. -/

open Lean Elab Command

def auxSuffixes : List String :=
  ["rec", "recOn", "casesOn", "below", "brecOn", "ctorIdx", "ctorElim", "ctorElimType",
   "noConfusion", "noConfusionType", "inj", "injEq", "sizeOf_spec", "elim", "go", "eq"]

elab "#inventory_geometry" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Geometry).isPrefixOf mod do continue
    if n.isInternal then continue
    let s := n.toString
    if (s.splitOn ".match_").length > 1 || (s.splitOn ".proof_").length > 1 then continue
    if let .str _ last := n then
      -- `C.inj` is generated when `C` is a constructor; a structure field named `inj` is a declaration
      let isField := last == "inj" && !((env.find? n.getPrefix).any (· matches .ctorInfo _))
      if auxSuffixes.contains last && !isField then continue
    if let .ctorInfo _ := ci then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | _ => "other"
    let axs ← collectAxioms n
    let axStr := if axs.isEmpty then "none" else ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"{mod}\t{s}\t{kind}\t{axStr}"
  for r in rows.qsort (· < ·) do
    IO.println r

#inventory_geometry
