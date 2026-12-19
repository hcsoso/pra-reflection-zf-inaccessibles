import TimeTravelZF.BoundaryTIFundedModel
import Lean.Elab.Command
set_option autoImplicit false

namespace TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Adapt
open Arithmetic PRLogic
def initialFunds (M : Model) {n : Nat} {Δ : List (Formula n)} (k : Nat) (driver : Program 3) (p : Term n) :=
  M.startFunds (Δ := Δ) k driver p
def initialDemand (M : Model) {n : Nat} {Δ : List (Formula n)} (k : Nat) (p : Term n) :=
  M.start (Δ := Δ) k p
def towerReserve (M : Model) {n : Nat} {Δ : List (Formula n)} (k : Nat) (p : Term n) :=
  M.tower (Δ := Δ) k p

open Lean
def roots : List (Name × Name) := [
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.SourceBudget.program, ``Model.program),
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.SourceBudget.fuel, ``Model.fuel),
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.SourceBudget.startFunds, ``initialFunds),
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.start, ``initialDemand),
  (``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.tower, ``towerReserve),
  (``TimeTravelZF.Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Minimum.Gate.catalog, ``Model.catalogue)]

def replaceRefs (names : NameMap Name) (param e : Expr) :=
  e.replace fun part => match part with
    | .const name levels =>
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
  let dest := x.replacePrefix `TimeTravelZF `TimeTravelZF.ReflectionEngine
  if (← getEnv).contains dest then
    modify (·.insert x dest)
    return
  let param := mkFVar (← mkFreshFVarId)
  let ty := mkConst ``Model
  let type := mkForall `model .default ty ((replaceRefs names param info.type).abstract #[param])
  let body := mkLambda `model .default ty ((replaceRefs names param value).abstract #[param])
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
      throwError "no catalog dependency found in {target}"

def derive := deriveWith []

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Adapt
