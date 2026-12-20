import TimeTravelZF.BoundaryTIProvenanceFrozenObjectPrice

namespace TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Adapt
open Lean

/-- The two cost queries concern exactly the collection and insertion targets.
Their ordinary callers supply the bound even at a variable budget. -/
def objectPrices (collect : Bool) (e : Expr) : Expr :=
  e.replace fun part => Id.run do
    unless part.isAppOfArity ``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Least.originalCost 16 do return none
    let args := part.getAppArgs
    let f := args[8]!
    let x := if collect then f.getAppArgs.back! else
      f.getAppArgs.back!.getAppArgs[1]!.getAppArgs.back!
    let name := if collect then ``collectPrice else ``insertPrice
    return some (mkAppN (mkConst name) (args.set! 8 x))

set_option maxHeartbeats 20000000 in
run_cmd do
  let cost := ``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Least.originalCost
  let more := [(cost,cost),
    (``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cutting.source, ``TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.source),
    (``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.read, ``TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.read),
    (``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.previous, ``TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.previous),
    (``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetCall.ordinaryInsert, ``TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.ordinaryInsert),
    (``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetCall.ordinaryCollect, ``TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.ordinaryCollect)]
  Elab.Command.liftCoreM do
    specializeBody ``TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetCall.Adapted.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.reserve more (objectPrices true)
    specializeBody ``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetCall.Adapted.Controller.Labels.Active.Edges.Source.Selected.costs more (objectPrices false)

end TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Adapt
