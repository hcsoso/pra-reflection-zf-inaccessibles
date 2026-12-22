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

def localStart :
    Admissible localInputs (Pattern.replace ρ (z.startSlots k)) (width.subst ρ) := by
  rw [startSlots,subPlug]
  exact (packedArgs k width z.symbol).plug _

theorem localPrepend {m : Nat} (u : Nat → Term 2) (τ : Slots 2 m) :
    Pattern.replace ρ (SeedInput.prepend u τ) =
      SeedInput.prepend (fun d => (u d).subst ρ) (Pattern.replace ρ τ) := by
  funext d i
  cases i using Fin.cases <;> rfl

def localLaunch {τ : Slots 2 6}
    (ok : Admissible localInputs (Pattern.replace ρ τ) (width.subst ρ)) :
    Admissible localInputs (Pattern.replace ρ (z.launchSlots k τ)) (width.subst ρ) := by
  unfold launchSlots SeedInput.slots
  simp only [subPlug,SeedInput.join,localPrepend]
  exact (SeedInput.joinOk (z.localStart k) ok).plug _

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
