import TimeTravelZF

/-! Inspect the trust dependencies of the main proof terms in the current build. -/
open TimeTravelZF

#print axioms Game.recorded_run
#print axioms Game.companion_iff
#print axioms Budget.trip
#print axioms Return.Page.openSeal
#print axioms Return.Page.collect
#print axioms Induction.ordinary_induction
#print axioms Prefixes.Machine.stages
#print axioms reject_contradiction
#print axioms Signed.entails
#print axioms Signed.canonical_valid
#print axioms Reflection.of_progress
#print axioms ZF.Formula.holds_instantiate
#print axioms Arithmetic.Stopping.Data.finitePrefixes
#print axioms Arithmetic.Stopping.Data.consistencyFromProgress
