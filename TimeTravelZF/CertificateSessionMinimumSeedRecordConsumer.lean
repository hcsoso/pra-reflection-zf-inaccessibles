import TimeTravelZF.CertificateSessionMinimumSeedRecordEvidence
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
set_option maxHeartbeats 150000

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
variable (books : z.recordBegin k P rest fallback T a σ)
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

open ClaimCode.Path.ArithmeticRead (directValid)
open Template (Row)

open AnswerCode.Route.Service (subExpr)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

variable (xs : List (Supply (z.recordLayout k P rest fallback T a σ v)))

def recordConsumer
    (start : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.src.tape)) (z.firstVector k P T 0)))
    (input : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.p)) (z.firstVector k P T 1)))
    (price : let D := z.seedRun k P rest fallback T.scan (.zero 2)
             Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (.unary D.fuel (rise a.p))) (z.firstVector k P T 2)))
    (table : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.table)) (z.firstVector k P T 3))) :=
  let M := modePorts k (launchPorts k P T.scan)
  let Q := firstPorts k P T
  let R := fullPorts k Q
  let w := selected k z M
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let B := z.recordLayout k P rest fallback T a σ v
  let files := z.recordFiles k P rest fallback T a σ v books xs
  let S := Supply.add (z.recordSite k P rest fallback T a σ v) files
  let s := z.serviceSlot k Q
  let r := z.recordIssued k P rest fallback T a σ v books h xs
  let cap := z.roomAt k M
  let headroom : headerWidth k ≤ s.arity := Nat.le_trans (frameHeader k) (w.frameSize k R.guarded)
  let move := z.recordAlignment k P rest fallback T a σ v h
  z.recordClose k M rest fallback (B := B) files (S := S) (s := s) (τ := recordSlots σ)
    (q := z.recordArgs k P T) D rfl (rise a.p) (rise a.base) (rise a.input) (rise a.table)
    (.var 0) (rise a.src.tape) r.arrival.paid (z.recordValid k P rest fallback T a σ v h)
    cap.2.1 (z.responseRoom k M).issue headroom cap.2.2
    (z.recordEvidence k P rest fallback T a σ v books h xs)
    (z.recordArgsOk k P rest fallback T a σ v)
    (move _ 0 start) (move _ 1 input) (move _ 2 price) (move _ 3 table)
    (z.recordRefusal k P rest fallback T a σ v books xs)
    (s.expr (recordSlots σ 0) (rise a.p))
    (z.recordResources k P rest fallback T a σ v books h xs)
    (z.recordBudget k P rest fallback T a σ v h)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
