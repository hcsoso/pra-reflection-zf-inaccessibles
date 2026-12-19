import TimeTravelZF.BoundaryTIProvenanceRestartRules
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Adapt
set_option maxHeartbeats 20000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| recheck [``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.read,
    ``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.pairs,
    ``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.binder,
    ``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.cut,
    ``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.replace,
    ``TimeTravelZF.Inaccessible.Induction.Provenance.Restart.BaseSteps.insert]
