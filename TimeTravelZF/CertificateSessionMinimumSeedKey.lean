import TimeTravelZF.CertificateSessionMinimumSeedAssembly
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
namespace SeedInput

def keyProof (k : Nat) : Proof (n := 4) [] (.eq (Provenance.key (rootTicket k)) (.numeral 11)) :=
  let g := site k
  Provenance.keyAt 11 k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)

def numeralAt (τ : Fin 4 → Term 2) (j : Nat) :
    Proof hypotheses (.eq (Pattern.expr τ (.numeral j)) (.unary Target.numerals (.numeral j))) := by
  induction j with
  | zero =>
    let f := program (.zero 0)
    have u := nodeNumeral (Δ := hypotheses) f 0
    have b := (nodeNumeral (Δ := hypotheses) 0 (node f 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
    have e := (nodeNumeral (Δ := hypotheses) 1 (node 0 (node f 0))).eqTrans (mapTwo .nodeCode (.refl _) b)
    exact e.symmEq.eqTrans ClaimCode.Matching.numeralBase.symmEq
  | succ j ih =>
    exact (ClaimCode.Path.unaryMove .succ ih).eqTrans (numeralStep _).symmEq

def keyEntry {g : Term 2} (ctx : Proof hypotheses (envOk (.unary .succ width) g)) :
    Row hypotheses (.unary .succ width) g
      (keyLine (newTicket z k) (Introduction.label (.unary .succ .zero))) := by
  have r := Template.Standard.applyFixed (directValid ((withFormulaOk z k).valid 1))
    (fromEnv ctx) (keyProof k)
  have e : Proof hypotheses (.eq (Introduction.label (.unary .succ .zero)) (.numeral 11)) :=
    offsetEq 10 _
  have h := (numeralAt (withFormula z k 1) 11).eqTrans (mapOne Target.numerals e.symmEq)
  exact Row.cast r (pairMove 1 (.refl _) h)

end SeedInput

open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)

def firstAnswerFrom (D : Dynamic.Session) {f y i : Term 2}
    (c :
      let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
      Challenge hypotheses (.unary .succ width) (G.tail 0) f y i (.var 1))
    (link :
      let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
      Row hypotheses (.unary .succ width) (G.tail 0)
        (agreesAt (SeedInput.newTicket z k) f (SourceProgram.value (.var 1)))) :
    z.firstAnswer k P rest fallback T D := by
  let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
  have ht := SeedInput.newTicketOk z k
  have h := AnswerCode.Route.Service.Packing.produce ht c.trim link
  exact (Introduction.introduce ClaimCode.safe (G.valid 0) ht
    (Enumeration.root (.var 1)) c.scope (SeedInput.keyEntry z k (G.valid 0)) h).history _

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
