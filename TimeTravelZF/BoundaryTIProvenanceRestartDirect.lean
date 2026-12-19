import TimeTravelZF.BoundaryTIProvenanceRestartSimple
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.Adapt
set_option maxHeartbeats 20000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| derive [``TimeTravelZF.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.read,
    ``TimeTravelZF.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.pairs,
    ``TimeTravelZF.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.binder,
    ``TimeTravelZF.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.cut,
    ``TimeTravelZF.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.replace,
    ``TimeTravelZF.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps.insert]
