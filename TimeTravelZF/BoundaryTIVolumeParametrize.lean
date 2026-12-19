import TimeTravelZF.BoundaryTIVolumeIssue
import Lean.Elab.Command
set_option autoImplicit false

namespace TimeTravelZF.Inaccessible.Induction.Transfer.Parametrize
open Lean

/-- Abstract the minimum catalogue in both the controller and its proofs.
The kernel checks each resulting declaration with an arbitrary list as
its first parameter. -/
def catalog := ``TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Minimum.Gate.catalog

def replaceRefs (names : NameMap Name) (param e : Expr) :=
  e.replace fun part => match part with
    | .const name levels =>
      if name == catalog then some param else
      match names.find? name with
      | some other => if name != other then some (mkApp (mkConst other levels) param) else none
      | none => none
    | _ => none

partial def rebuild (x : Name) : StateT (NameMap Name) CoreM Unit := do
  if (← get).contains x then return
  unless (`TimeTravelZF).isPrefixOf x do return
  if (`TimeTravelZF.Inaccessible.Induction.Transfer).isPrefixOf x then return
  modify (·.insert x x)
  let some info := (← getEnv).find? x | throwError "unknown declaration {x}"
  let some value := info.value? (allowOpaque := true) | return
  let deps := info.type.getUsedConstants ++ value.getUsedConstants
  for dep in deps do rebuild dep
  let names ← get
  unless deps.any (fun dep => (names.find? dep).getD dep != dep) do return
  let dest := x.replacePrefix `TimeTravelZF `TimeTravelZF.ParametricCatalog
  let param := mkFVar (← mkFreshFVarId)
  let ty := (← getConstInfo catalog).type
  let type := mkForall `catalogue .default ty ((replaceRefs names param info.type).abstract #[param])
  let body := mkLambda `catalogue .default ty ((replaceRefs names param value).abstract #[param])
  match info with
  | .defnInfo d =>
    addAndCompile (.defnDecl {d with name := dest, type := type, value := body, all := [dest]})
  | .thmInfo d =>
    addDecl (.thmDecl {d with name := dest, type := type, value := body, all := [dest]})
  | _ => throwError "unsupported declaration {x}"
  modify (·.insert x dest)

def derive (targets : List Name) : CoreM Unit := do
  let mut names : NameMap Name := {}
  names := names.insert catalog `catalogue
  for target in targets do
    let (_,updated) ← (rebuild target).run names
    names := updated
    unless (names.find? target).getD target != target do
      throwError "no catalog dependency found in {target}"

end TimeTravelZF.Inaccessible.Induction.Transfer.Parametrize
