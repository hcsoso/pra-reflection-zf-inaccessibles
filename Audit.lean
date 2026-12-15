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
#print axioms Game.Travel.openSeal
#print axioms Game.Travel.collect
#print axioms Game.Travel.return_below
#print axioms Game.return_after_draw
#print axioms Game.Regularity.pin_candidate
#print axioms Game.Minimum.Pair.next
#print axioms Game.Minimum.Pair.later
#print axioms Game.legalCode_iff
#print axioms Game.properCode_iff
#print axioms Signed.formArith_iff
#print axioms Signed.Deduction.implication_checked
#print axioms Signed.Deduction.rootCut_checked
#print axioms Signed.Deduction.sound
#print axioms ZF.AxiomInstance.scoped_formula
#print axioms ZF.holds_replacementTemplate
#print axioms ZF.holds_separationTemplate
#print axioms ZF.Script.proves_sound
#print axioms ZF.prfZF_iff
#print axioms ZF.contradictionZF_iff
#print axioms ZF.accepts_instance
#print axioms ZF.Omega.scoped_sentence
#print axioms ZF.Omega.Numerals.sentence_iff
#print axioms Arithmetic.PRA.evaluationProof
#print axioms Arithmetic.Program.eval_fields_node
#print axioms Arithmetic.Program.eval_properHistory
#print axioms Arithmetic.Stopping.stop_stream_iff
#print axioms Arithmetic.HistoryInduction.instance_iff
#print axioms Arithmetic.Reflection.specification
#print axioms Arithmetic.Reflection.derive
#print axioms Arithmetic.PiOne.withStop
#print axioms Arithmetic.Program.eval_readTable
#print axioms Arithmetic.Program.eval_validArith
