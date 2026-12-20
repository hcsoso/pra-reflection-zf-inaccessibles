import TimeTravelZF.BoundaryTIProvenanceFrozenAdapt
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Adapt

set_option maxHeartbeats 20000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| derive [``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.read,
    ``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.pairs,
    ``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.binder]
