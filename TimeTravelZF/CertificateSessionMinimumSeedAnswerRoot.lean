import TimeTravelZF.CertificateSessionMinimumSeedPrior
import TimeTravelZF.CertificateSessionMinimumSeedLinkCredit
import TimeTravelZF.CertificateSessionMinimumSeedWalkSteps
import TimeTravelZF.CertificateSessionMinimumRootSemantic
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

open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)

/-- All earlier log entries pass the ordinary check, including at
positive levels. Only the newly appended root requires a challenge. -/
def answerOfRoot {f y i : Term 2}
    (c :
      let D := z.seedRun k P rest fallback T.scan (.zero 2)
      let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
      Challenge hypotheses (.unary .succ width) (G.tail 0) f y i (.var 1))
    (link :
      let D := z.seedRun k P rest fallback T.scan (.zero 2)
      let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
      Row hypotheses (.unary .succ width) (G.tail 0)
        (agreesAt (SeedInput.newTicket z k) f (SourceProgram.value (.var 1)))) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.seedAnswer k P rest fallback T (SeedInput.args D) (z.physicalSlots k) :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  z.deliverFromLink k P rest fallback T
    (z.priorRecognized k P rest fallback T (SeedInput.args D)) c link

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
