import TimeTravelZF.CertificateSessionMinimumSeedSplit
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

open JournalExtension
open SeedInput (oldBook newTicket oldBookOk newTicketOk)
variable (D : Dynamic.Session)

def priorAnswers :=
  let σ := z.physicalSlots k
  z.answerRow k P rest fallback T (SeedInput.args D) σ
    (book (oldBook z k) (z.seedGuard k P T σ) answerBody)

def firstAnswer :=
  z.answerRow k P rest fallback T (SeedInput.args D) (z.physicalSlots k)
    (instanceOf answerBody (newTicket z k))

def initialAnswers
    (before : z.priorAnswers k P rest fallback T D)
    (root : z.firstAnswer k P rest fallback T D) :
    let Q := firstPorts k P T
    let w := z.catalogFields k Q
    let q := w.ordinaryAtFrame k (fullPorts k Q).guarded
    let a := SeedInput.args D
    let τ := z.physicalSlots k
    z.answerRow k P rest fallback T a τ
      (logFormula (z.seedFrame k P T) (extend τ) (rise a.base) q answerBody) := by
  intro Q w q a τ
  let G := z.answerScope k P rest fallback T a τ (z.physicalValid k)
  have next := appendHistory (L := language k) (G.valid 0) (oldBookOk z k)
    (newTicketOk z k) (z.seedGuardOk k P T τ (z.physicalValid k))
    (answerClosed (.unary .succ width)) before root
  have e := z.seedBookMove k P T a τ (z.physicalValid k)
  exact HistoryRow.cast next e.symmEq

def initialRecord
    (before : z.priorAnswers k P rest fallback T D)
    (root : z.firstAnswer k P rest fallback T D)
    (cash :
      let Q := firstPorts k P T
      let w := z.catalogFields k Q
      let q := w.ordinaryAtFrame k (fullPorts k Q).guarded
      let a := SeedInput.args D
      let τ := z.physicalSlots k
      z.answerRow k P rest fallback T a τ
        ((z.seedFrame k P T).form (extend τ) (solvent q (rise a.base)))) :
    z.recordBegin k P rest fallback T (SeedInput.args D) (z.physicalSlots k) :=
  ⟨z.initialAnswers k P rest fallback T D before root,cash⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
