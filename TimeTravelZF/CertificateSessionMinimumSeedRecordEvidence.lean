import TimeTravelZF.CertificateSessionMinimumSeedRecordDelivery
import TimeTravelZF.CertificateSessionMinimumSeedRecordClose
import TimeTravelZF.CertificateSessionMinimumSeedRecordBudget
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

def recordResources :
    let Q := firstPorts k P T
    let S := Supply.add (z.recordSite k P rest fallback T a σ v) (z.recordFiles k P rest fallback T a σ v books xs)
    let r := z.recordIssued k P rest fallback T a σ v books h xs
    Resources S k (Trip.patch r.arrival.paid ((z.serviceSlot k Q).plug (recordSlots σ)
      (z.recordMap k P rest fallback T a))) := by
  intro Q S r
  exact r.resources (z.responseRoom k (modePorts k (launchPorts k P T.scan))).issue

def recordEvidence :
    let Q := firstPorts k P T
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    let S := Supply.add (z.recordSite k P rest fallback T a σ v) (z.recordFiles k P rest fallback T a σ v books xs)
    S.fact ((z.serviceSlot k Q).form (recordSlots σ) (a.response D)) := by
  intro Q D S
  let w := z.catalogFields k Q
  let root := z.recordSite k P rest fallback T a σ v
  let pre := z.recordPrefix k P rest fallback T a σ v books
  let row := Supply.access root pre (z.recordDenial k P rest fallback T a σ v :: xs)
    (z.recordCertificate k P rest fallback T a σ v)
  let e := across (z.seedFrame k P T) (w.guardedFrame k (fullPorts k Q)) (extend σ)
    (z.recordFrameOk k P rest fallback T a σ v h) (a.response D)
  exact Row.cast row e

def recordRefusal :
    let M := modePorts k (launchPorts k P T.scan)
    let S := Supply.add (z.recordSite k P rest fallback T a σ v) (z.recordFiles k P rest fallback T a σ v books xs)
    S.fact ((chosen (Ξ := localInputs) k z M rest fallback (.zero 2)).denial.atArgs (z.recordArgs k P T)) := by
  intro M S
  let root := z.recordSite k P rest fallback T a σ v
  let pre := z.recordPrefix k P rest fallback T a σ v books
  let data := z.recordCertificate k P rest fallback T a σ v
  exact Row.cast (accessSecond root pre xs data (z.recordDenial k P rest fallback T a σ v))
    (z.recordMatch k P rest fallback T a σ v)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
