import TimeTravelZF.BoundaryTIProvenanceRestartRoutes

namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Adapt
open Lean
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.DispatchAll (Steps Handler)

/-- Split the correctness component from the structure before changing
the register. Rebuild its type directly from the actual gate and program. -/
partial def splitHandler (e : Expr) : CoreM (Expr × Expr) := do
  match e with
  | .lam name ty body bi =>
    let (t,v) ← splitHandler body
    return (.forallE name ty t bi, .lam name ty v bi)
  | _ =>
    unless e.isAppOfArity ``Handler.mk 8 do throwError "expected a literal handler, got {e.getAppFn}"
    let args := e.getAppArgs
    return (mkAppN (mkConst ``Steps) args.pop, args.back!)

def extractHandler (src dst : Name) : CoreM Unit := do
  let some (.defnInfo info) := (← getEnv).find? src | throwError "missing handler {src}"
  let (type,value) ← splitHandler info.value
  addAndCompile (.defnDecl {info with name := dst, type, value, all := [dst]})

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Adapt
