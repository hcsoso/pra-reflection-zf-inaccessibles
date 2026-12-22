import TimeTravelZF.CertificateSessionMinimumSeedKey
import TimeTravelZF.CertificateSessionMinimumSeedRecordAnswer
import TimeTravelZF.CertificatePackedDirect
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


open TreeScan.Travel (mem)
open Template (Row pairMove)

open AnswerCode.Route.Service (packedArgs localValid subPlug)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput (withFormula actualCode)

def localFormula :
    Admissible localInputs (Pattern.replace ρ (withFormula z k)) (width.subst ρ) := by
  let u := fun _ : Fin 4 => actualCode
  have h := localValid (directValid (Δ := hypotheses) (w := width) (xs := u)
    (fun _ => SeedInput.safeOk _ _)).valid
  have r := directValid (xs := fun i => (u i).subst ρ) (h 0)
  have e := PathFold.Packed.Rename.subDirect ρ u
  rw [withFormula,localPrepend]
  change Admissible localInputs (SeedInput.prepend
    (fun d => Pattern.replace ρ (direct u) d 0) (Pattern.replace ρ (z.initialSlots k))) _
  rw [e]
  exact SeedInput.prependOk r 0 (packedArgs k width z.symbol)

def localPhysicalRoot :
    Admissible localInputs (Pattern.replace ρ (z.rootSlots k)) (width.subst ρ) := by
  rw [rootSlots,subPlug]
  exact (z.localFormula k).plug _

def deliverSeed
    (book : let D := z.seedRun k P rest fallback T.scan (.zero 2)
            z.recordBegin k P rest fallback T (SeedInput.args D) (z.physicalSlots k)) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.seedAnswer k P rest fallback T (SeedInput.args D) (z.physicalSlots k) :=
  z.recordAnswer k P rest fallback T (z.rootSlots k) (z.rootSlotsValid k)
    (z.localPhysicalRoot k) book

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
