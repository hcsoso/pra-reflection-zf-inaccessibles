import TimeTravelZF.BoundaryTIProvenanceFrozenNumberApply
import Lean.Elab.Command
set_option autoImplicit false

namespace TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.SiteList
open Lean

/-- Abstract the minimum request table in both the controller and its proofs.
The kernel checks each resulting declaration with an arbitrary list as
its first parameter. -/
def catalog := ``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.catalog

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
  let dest := x.replacePrefix `TimeTravelZF `TimeTravelZF.SiteEngine
  if (← getEnv).contains dest then
    modify (·.insert x dest)
    return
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

end TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.SiteList

open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.SiteList in
set_option maxHeartbeats 30000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| derive [``TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Instance.sendNumber,
    ``TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Binder.descend]
