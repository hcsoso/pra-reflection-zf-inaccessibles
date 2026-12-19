import TimeTravelZF.BoundaryTITransferRoute
import Lean.Elab.Command
set_option autoImplicit false

namespace TimeTravelZF.Inaccessible.Induction.Transfer.Enlarge
open Lean

/-- Change the predicate list uniformly in the definitions of the controller,
its invariants and its deductions. The transfer book index is fixed before
this change. In particular its fallback remains the original catalog. -/
def renameRefs (names : NameMap Name) (e : Expr) :=
  e.replace fun part => match part with
    | .const name levels => (names.find? name).map fun out => mkConst out levels
    | _ => none

partial def rebuild (x : Name) : StateT (NameMap Name) CoreM Unit := do
  if (← get).contains x then return
  unless (`TimeTravelZF).isPrefixOf x do return
  if (`TimeTravelZF.Inaccessible.Induction.Transfer.Index).isPrefixOf x then return
  modify (·.insert x x)
  let some info := (← getEnv).find? x | throwError "unknown declaration {x}"
  let some value := info.value? (allowOpaque := true) | return
  let deps := info.type.getUsedConstants ++ value.getUsedConstants
  for dep in deps do rebuild dep
  let names ← get
  unless deps.any (fun dep => (names.find? dep).getD dep != dep) do return
  let dest := x.replacePrefix `TimeTravelZF `TimeTravelZF.Expanded
  let type := renameRefs names info.type
  let body := renameRefs names value
  match info with
  | .defnInfo d =>
    addAndCompile (.defnDecl {d with name := dest, type := type, value := body, all := [dest]})
  | .thmInfo d =>
    addDecl (.thmDecl {d with name := dest, type := type, value := body, all := [dest]})
  | _ => throwError "unsupported declaration {x}"
  modify (·.insert x dest)

def derive (targets : List Name) : CoreM Unit := do
  let mut names : NameMap Name := {}
  names := names.insert ``TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Minimum.Gate.catalog ``Index.bodies
  for target in targets do
    let (_,updated) ← (rebuild target).run names
    names := updated
    unless (names.find? target).getD target != target do
      throwError "no catalog dependency found in {target}"

end TimeTravelZF.Inaccessible.Induction.Transfer.Enlarge
