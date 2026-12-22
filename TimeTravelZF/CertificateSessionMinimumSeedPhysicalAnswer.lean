import TimeTravelZF.CertificateSessionMinimumSeedWalkAgreement
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSigns
import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditChallenge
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming sites → oldSites
open SeedDenotation.FormLink (agreementRow)

/-- The source comparison is generated under the actual response assumption.
The root formula may use any number of free number parameters. -/
def physicalAnswer :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.seedAnswer k P rest fallback T (SeedInput.args D) (z.physicalSlots k) := by
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
  exact z.deliverFromRoot k P rest fallback T (agreementRow z k (G.valid 0))

/-- The same comparison run before the response supplies the admission checks. -/
def physicalSites :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      ((z.seedFrame k P T).form (z.physicalSlots k) (oldSites D.site (.var 10))) := by
  let G := (z.seedFields k P T).launching k
  exact z.launchSitesFromLink k P rest fallback T (agreementRow z k (G.outer.valid 0))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
