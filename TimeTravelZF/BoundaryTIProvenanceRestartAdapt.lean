import TimeTravelZF.BoundaryTIProvenanceRestartHeader
import Lean.Elab.Command
set_option autoImplicit false

namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Adapt
open Lean

/-- Recheck the existing transition proofs with the same alternative
initial register in the controller and the physical stream. -/
def roots : List (Name × Name) := [
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.beginCode, ``firstRow),
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.initial, ``initial),
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.baseCode, ``firstTags)]

def replaceRefs (names : NameMap Name) (e : Expr) :=
  e.replace fun part => match part with
    | .const name levels =>
      match names.find? name with
      | some other => if name != other then some (mkConst other levels) else none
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
  let dest := x.replacePrefix `TimeTravelZF `TimeTravelZF.RestartEngine
  if (← getEnv).contains dest then
    modify (·.insert x dest)
    return
  let type := replaceRefs names info.type
  let body := replaceRefs names value
  match info with
  | .defnInfo d =>
    addAndCompile (.defnDecl {d with name := dest, type := type, value := body, all := [dest]})
  | .thmInfo d =>
    addDecl (.thmDecl {d with name := dest, type := type, value := body, all := [dest]})
  | _ => throwError "unsupported declaration {x}"
  modify (·.insert x dest)

def deriveWith (more : List (Name × Name)) (targets : List Name) : CoreM Unit := do
  let mut names : NameMap Name := {}
  for (src,dst) in roots ++ more do names := names.insert src dst
  for target in targets do
    let (_,updated) ← (rebuild target).run names
    names := updated
    unless (names.find? target).getD target != target do
      throwError "no restart dependency found in {target}"

def derive := deriveWith []

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Adapt
