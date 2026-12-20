import TimeTravelZF.BoundaryTIProvenanceFrozenSpecialize
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Adapt

set_option maxHeartbeats 20000000 in
run_cmd do
  let pair := ``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Records.pairStep
  let target := ``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.through
  Lean.Elab.Command.liftCoreM <| specializeBody target [(pair,pair)] frameWrites
