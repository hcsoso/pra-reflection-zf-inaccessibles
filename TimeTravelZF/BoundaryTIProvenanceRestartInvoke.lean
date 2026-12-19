import TimeTravelZF.BoundaryTIProvenanceRestartWaiting
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Adapt
set_option maxHeartbeats 20000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| deriveWith serviceRoots [``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.invoke,
    ``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.clash]
