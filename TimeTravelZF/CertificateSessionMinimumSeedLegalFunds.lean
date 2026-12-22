import TimeTravelZF.CertificateSessionMinimumSeedLegalCredit
import TimeTravelZF.CertificateSessionMinimumSeedAssembly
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
open Dynamic.Session
open Dynamic.Session.Seed (ordinary routeSchema)

/-- The same prior recognition pays the old entries and dismisses the
    old answer obligations.  The new root uses its own grade equality. -/
def startingRecord (D : Dynamic.Session)
    (seen : z.answerRow k P rest fallback T (SeedInput.args D) (z.physicalSlots k)
      (SeedPrior.recognized z k P T))
    (root : z.firstAnswer k P rest fallback T D)
    (compat : z.answerRow k P rest fallback T (SeedInput.args D) (z.physicalSlots k)
      (SeedInput.gradeEq z k)) :
    z.recordBegin k P rest fallback T (SeedInput.args D) (z.physicalSlots k) := by
  let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
  let before := SeedPrior.close z k P T (G.valid 0) seen
  let credit := z.initialCredit k P T G seen compat
  exact z.initialRecord k P rest fallback T D before root credit

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
