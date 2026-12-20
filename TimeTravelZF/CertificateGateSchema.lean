import TimeTravelZF.CertificateGateBody

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GateCode
open Program Stopping PRLogic
open Inaccessible.Induction.Transfer
open Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Pattern (eval consEval numeralEval)
open Scan (cons)
open Aux Aux.Replay.Numeric
open TreeScan.Travel.Inputs
open TupleCode (binaryEval)
open Source.Quote (form)

variable {m : Nat}


open TreeScan TreeScan.Travel

theorem question : Generates (fun A => Test.term (Minimum.question (n := m) A)) := by
  unfold Minimum.question tagTerm
  apply Generates.term (Generates.fixed _) (Generates.fixed _)
  apply Generates.value
  exact Generates.quoted (fun A => lowerEq A (x := .var 0) rfl)

theorem receiver : Generates (fun A => Test.term (Minimum.receiver (n := m) A)) := by
  unfold Minimum.receiver Exit.neg push
  apply Generates.term (Generates.fixed _) (Generates.fixed _)
  exact Generates.value (Generates.quoted receiverBody)

theorem parameters : Generates (fun A => Test.term (Minimum.parameters (n := m) A)) := by
  unfold Minimum.parameters Travel.pair Minimum.rest
  apply Generates.term (Generates.fixed _) (Generates.fixed _)
  apply Generates.value
  apply Generates.quoted (x := BinderCode.raiseN (.var 0))
  intro A
  exact BinderCode.raiseNEq (x := .var 0) (C := A) rfl

theorem contextAt (t : Term m) :
    Generates (fun A => Test.term (Minimum.contextAt A t)) := by
  unfold Minimum.contextAt push Travel.mapped
  apply Generates.term (Generates.fixed _) receiver
  exact Generates.term (Generates.fixed _) (Generates.fixed _) parameters

theorem schema : Generates (fun A => Test.code (Minimum.Gate.schema A)) := by
  unfold Minimum.Gate.schema Minimum.Gate.matchesRow
  simp only [Test.code]
  exact Generates.meet (Generates.equal (Generates.fixed _) question)
    (Generates.meet (Generates.fixed _) (Generates.meet (Generates.fixed _)
      (Generates.equal (Generates.fixed _) (contextAt _))))

theorem singleGate : Generates Minimum.Gate.code := by
  obtain ⟨u,h⟩ := schema
  refine ⟨app 3 u (.numeral (args Minimum.Gate.fields)),fun A => ?_⟩
  rw [Minimum.Gate.code,program,app,consEval,numeralEval,consEval,numeralEval,consEval,
    h,numeralEval]

end TimeTravelZF.Arithmetic.Certificate.GateCode