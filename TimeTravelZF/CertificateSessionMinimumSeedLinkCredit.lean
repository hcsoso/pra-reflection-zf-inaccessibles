import TimeTravelZF.CertificateSessionMinimumSeedKey
import TimeTravelZF.CertificateSessionMinimumSeedLegalFunds
import TimeTravelZF.CertificateSessionMinimumSeedDeliver
import TimeTravelZF.CertificateJournalClaim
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
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth
open OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Cross.Vault.Outer.SetBirth
open TreeScan.Travel.Reindex (emptyFrame)
open AnswerCode.Route
open Service (keyLine readKey numeralStep)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Path (fromEnv)
open Inaccessible.Induction
open Coding Stopping
open Admission.Verify.Issue (offsetEq)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)
open TreeScan.Travel.Inputs.Archive.Links (sourceF compatible)
open ClaimCode.Path.ArithmeticRead (direct)

namespace SeedInput

def rootSource (k : Nat) : Proof [] (.eq (sourceF (rootTicket k)) (.var 0)) :=
  let g := site k
  Provenance.sourceAt 11 k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)

def comparison (u t : Term 3) := compatible (sourceF u) t

def priceBySource : Formula 3 :=
  Formula.imp (.eq (sourceF (.var 0)) (.var 1))
    (.imp (comparison (.var 0) (.var 2))
      (.eq (.unary gradeCode (.var 1)) (.unary gradeCode (.var 2))))

def sourceLaw : Proof [] priceBySource := by
  refine .impIntro (.impIntro ?_)
  have src : Proof [comparison (.var 0) (.var 2),.eq (sourceF (.var 0)) (.var 1)]
      (.eq (sourceF (.var 0)) (.var 1)) := .logical (.premise (.succ .zero))
  have agree : Proof [comparison (.var 0) (.var 2),.eq (sourceF (.var 0)) (.var 1)]
      (comparison (.var 0) (.var 2)) := .logical (.premise .zero)
  exact (mapOne gradeCode src.symmEq).eqTrans agree.conjRight

def gradeFromLink {g f : Term 2} (ctx : Proof hypotheses (envOk (.unary .succ width) g))
    (link : Row hypotheses (.unary .succ width) g (agreesAt (newTicket z k) f (SourceProgram.value (.var 1)))) :
    HistoryRow (language k) hypotheses (.unary .succ width) g (gradeEq z k) := by
  let t := SourceProgram.value (Term.var (n := 2) 1)
  let x := withFormula z k 1 0
  let args : Fin 3 → Term 2 := Fin.cases (newTicket z k) (Fin.cases x (Fin.cases t Fin.elim0))
  have ok : ∀ j, Proof hypotheses (expression (.unary .succ width) (args j)) :=
    Fin.cases (newTicketOk z k) (Fin.cases ((withFormulaOk z k).valid 1 0)
      (Fin.cases (SourceProgram.valueOk _ _) (fun j => Fin.elim0 j)))
  let v := directValid ok
  let src := Template.Standard.applyFixed (directValid ((withFormulaOk z k).valid 1))
    (fromEnv ctx) (rootSource k)
  let law := Template.Standard.applyFixed v (fromEnv ctx) sourceLaw
  let eq := Row.left ctx (Pattern.formProof v.valid (comparison (.var 0) (.var 2))) link
  exact HistoryRow.apply (HistoryRow.apply (law.history _) (src.history _)) (eq.history _)

end SeedInput

def deliverFromLink {f y i : Term 2}
    (seen :
      let D := z.seedRun k P rest fallback T.scan (.zero 2)
      z.answerRow k P rest fallback T (SeedInput.args D) (z.physicalSlots k)
        (SeedPrior.recognized z k P T))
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
    z.seedAnswer k P rest fallback T (SeedInput.args D) (z.physicalSlots k) := by
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
  let grade := SeedInput.gradeFromLink z k (G.valid 0) link
  let root := z.firstAnswerFrom k P rest fallback T D c link
  exact z.deliverSeed k P rest fallback T (z.startingRecord k P rest fallback T D seen root grade)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
