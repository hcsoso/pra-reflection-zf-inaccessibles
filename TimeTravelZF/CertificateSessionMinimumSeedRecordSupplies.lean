import TimeTravelZF.CertificateSessionMinimumSeedRecordSlots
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

def recordCertificate : Supply (z.recordLayout k P rest fallback T a σ v) :=
  let H := ((z.seedFields k P T).launching k).up
  let good := z.responseOk k P rest fallback T a σ v
  let A := z.responseAt k P rest fallback T a σ
  let row : Row hypotheses (.unary .succ width) (cons A (H.tail 0)) A :=
    ⟨_,Assembly.premise (H.valid 0) good⟩
  ⟨_,good,row.history (language k)⟩

def recordDenial : Supply (z.recordLayout k P rest fallback T a σ v) :=
  let w := z.catalogFields k (firstPorts k P T)
  let ok := ((z.firstData k P T).extension k).deny.valid (directValid (shiftOk ((w.startValid k).valid 0)))
  ⟨_,ok,(z.answerDenial k P rest fallback T a σ v).history (language k)⟩

def recordCopy : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let M := modePorts k (launchPorts k P T.scan)
  let w := selected k z M
  let R := fullPorts k (firstPorts k P T)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let s := z.seedFrame k P T
  let ok := w.guardedFrame k R
  let f := z.recordCopyFormula k P rest fallback T a
  have good := s.formulaOk ok v.up f
  have r := s.trialCopyFree D (z.responseRoom k M).copy ok v ((z.seedFields k P T).launching k)
    a.p a.labels a.base a.aux a.table a.word a.src
  exact ⟨_,good,r.history (language k)⟩

def recordCycle : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let M := modePorts k (launchPorts k P T.scan)
  let w := selected k z M
  let R := fullPorts k (firstPorts k P T)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let s := z.seedFrame k P T
  let ok := w.guardedFrame k R
  let cap := z.roomAt k M
  let f := z.recordCycleFormula k P rest fallback T a
  have good := s.formulaOk ok v.up f
  have r := s.trialCycleFree D cap.2.1 cap.2.2 ok v ((z.seedFields k P T).launching k)
    a.p a.labels a.base a.aux a.table a.word a.src
  exact ⟨_,good,r.history (language k)⟩

def recordTransit : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let M := modePorts k (launchPorts k P T.scan)
  let w := selected k z M
  let R := fullPorts k (firstPorts k P T)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let s := z.seedFrame k P T
  let ok := w.guardedFrame k R
  let cap := z.roomAt k M
  let f := z.recordMap k P rest fallback T a
  have good := s.formulaOk ok v.up ((Frozen.Transit.before k).subst f)
  have r := s.trialTransitFree D cap.2.1 ok v ((z.seedFields k P T).launching k)
    a.p a.labels a.base a.aux a.table a.word a.src
  exact ⟨_,good,r.history (language k)⟩


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
