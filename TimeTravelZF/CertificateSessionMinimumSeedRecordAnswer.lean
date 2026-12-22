import TimeTravelZF.CertificateSessionMinimumSeedRecordConsumer
import TimeTravelZF.CertificateSessionMinimumSeedRecordLocal
import TimeTravelZF.CertificateSessionMinimumSeedLegalPrice
import TimeTravelZF.CertificateSessionMinimumSeedRecordLedgerActive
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


def recordFinish
    (start : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.src.tape)) (z.firstVector k P T 0)))
    (input : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.p)) (z.firstVector k P T 1)))
    (price : let D := z.seedRun k P rest fallback T.scan (.zero 2)
             Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (.unary D.fuel (rise a.p))) (z.firstVector k P T 2)))
    (table : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.table)) (z.firstVector k P T 3))) :
    z.seedAnswer k P rest fallback T a σ := by
  let root := z.recordSite k P rest fallback T a σ v
  let xs := z.recordExtra k P rest fallback T a σ v books
  let ys := z.recordCopy k P rest fallback T a σ v :: xs
  let files := z.recordFiles k P rest fallback T a σ v books ys
  let active := z.recordActive k P rest fallback T a σ v books h xs
  let records := z.recordRecords k P rest fallback T a σ v books h
  let out := z.recordConsumer k P rest fallback T a σ v books h ys start input price table active records
  exact dischargeSupplies k (B := z.recordLayout k P rest fallback T a σ v)
    root files rfl out (z.seedAnswerLookup k P rest fallback T a σ v books)

def recordAnswer (τ : Slots 2 6) (u : Admissible hypotheses τ width)
    (ok : Admissible localInputs (Pattern.replace ρ τ) (width.subst ρ))
    (book : let D := z.seedRun k P rest fallback T.scan (.zero 2)
            z.recordBegin k P rest fallback T (SeedInput.args D) (z.launchSlots k τ)) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.seedAnswer k P rest fallback T (SeedInput.args D) (z.launchSlots k τ) := by
  intro D
  exact z.recordFinish k P rest fallback T (SeedInput.args D) (z.launchSlots k τ)
    (z.launchValid k u) book (z.localLaunch k ok)
    (z.firstAlignment k P T τ D) (z.firstInput k P T τ D)
    (z.firstPrice k P rest fallback T τ) (z.firstTable k P T τ D)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
