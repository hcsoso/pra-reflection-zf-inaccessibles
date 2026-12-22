import TimeTravelZF.CertificateSessionMinimumSeedRecordMatch
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)




open AnswerCode.Route.Service (Site ρ relocate)
open AnswerCode.Route.Service.Site (Supply)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)
open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
variable (v : Admissible hypotheses σ width)

open AnswerCode.Route.Service (liftProof localValid subPlug packedArgs)
open Template.Bundle (Family shifted shiftOk)
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

open ClaimCode.Path.ArithmeticRead (directValid)
open Template (Row)

open AnswerCode.Route.Service (subExpr)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

open Admission.Verify.Ceiling (physicalAt plugCost align plugged)

theorem recordIndex :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.recordArguments k P rest fallback T a 21 =
      (Admission.Verify.Ceiling.physical k).subst (plugCost D.fuel (rise a.p)) := by
  intro D
  rw [plugged]
  rfl

def recordBudget :
    let Q := firstPorts k P T
    let s := z.serviceSlot k Q
    let ν := s.plug (recordSlots σ) (z.recordArguments k P rest fallback T a)
    HeaderBound localInputs k (layer (z.recordLayout k P rest fallback T a σ v)) (ν 0 21)
      (s.expr (recordSlots σ 0) (rise a.p)) := by
  intro Q s ν
  let M := modePorts k (launchPorts k P T.scan)
  let w := selected k z M
  let ok := w.guardedFrame k (fullPorts k Q)
  let valid := z.recordValid k P rest fallback T a σ v h
  let good := AnswerCode.Route.Service.good ok
  refine ⟨s.exprOk good _ (valid.valid 0) (rise a.p),?_⟩
  change Proof localInputs (.eq (s.expr (recordSlots σ 0) (z.recordArguments k P rest fallback T a 21)) _)
  rw [recordIndex]
  exact align (z.serviceCost k Q rest fallback (.zero 2)) (z.responseRoom k M).journal.space.header _ _

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
