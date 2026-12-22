import TimeTravelZF.CertificateSessionMinimumSeedRecordLayout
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

def recordSlots := twice (Pattern.replace ρ (extend σ))

include h in
def recordFrameOk :
    Admissible localInputs (Pattern.replace ρ (extend σ)) (W (z.recordLayout k P rest fallback T a σ v)) := by
  rw [Pattern.substExtend]
  exact h.up

include h in
def recordValid :
    Admissible localInputs (recordSlots σ) (layer (z.recordLayout k P rest fallback T a σ v)) :=
  twiceOk (z.recordFrameOk k P rest fallback T a σ v h)

def recordArguments :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  D.cycleMap (rise a.p) (rise a.input) (rise a.table) (Term.var (n := 30) 0)

def recordCycleFormula :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  D.cycled (rise a.p) (rise a.input) (rise a.table) (Term.var (n := 30) 0)

def recordCopyFormula :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  D.copiedAt (rise a.p) (rise a.input) (rise a.table) (Term.var (n := 30) 0)

def recordMap :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  D.transitMap (rise a.p) (rise a.input) (rise a.table) (Term.var (n := 30) 0)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
