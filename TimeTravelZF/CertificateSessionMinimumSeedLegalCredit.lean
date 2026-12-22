import TimeTravelZF.CertificateSessionMinimumSeedLegalPriceLaw
import TimeTravelZF.CertificateSessionMinimumSeedPriorObserved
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
set_option maxHeartbeats 125000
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
open TreeScan.Travel.Inputs.Archive
open TreeScan.Travel.Funding (required)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open Template.Bundle (Family)
open JournalExtension
open FamilyCode (presence)
open Inaccessible.Deduction.Permanent.Merge
open Inaccessible.Deduction.Permanent (controls)
open TreeScan (replaceBound)
open TreeScan.Travel (pair)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

open SourceProgram.Checked
open SourceProgram.Checked.RankRead (grade)
open AnswerCode.Route.Enumeration (permittedAt root)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked.NumeralOrder (bound)
open TreeScan (extendBound)
variable {g : Term 2}
namespace SeedInput

def chargeFamily := Family.plain (Δ := hypotheses) (charge (.var (n := 1) 0))
def chargeBody := chargeFamily.code (extend (direct (Fin.elim0 : Fin 0 → Term 2)))

def chargeValid (w : Term 2) :
    Proof hypotheses (well (.unary .succ w) chargeBody) :=
  chargeFamily.valid (directValid (w := w) (fun (i : Fin 0) => Fin.elim0 i)).up

def paidAtRoot (z : Fields) (k : Nat) (G : Template.Ambient hypotheses (.unary .succ width))
    (compat : HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0) (gradeEq z k)) :
    HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0)
      (instanceOf chargeBody (newTicket z k)) := by
  let law := Template.Standard.applyFixed (afterValid z k) G (ticketPaid k)
  let deal := HistoryRow.apply (law.history (language k)) (initialPrice z k G compat)
  let eq := chargeFamily.instantiate (xs := Fin.elim0) (fun i => Fin.elim0 i) (newTicketOk z k)
  exact deal.cast eq.symmEq

def priorFunds (z : Fields) (k : Nat) (P : Ports) (T : Symbols)
    (ctx : Proof hypotheses (envOk (.unary .succ width) g))
    (seen : HistoryRow (language k) hypotheses (.unary .succ width) g (SeedPrior.recognized z k P T)) :
    HistoryRow (language k) hypotheses (.unary .succ width) g
      (book (oldBook z k) (z.seedGuard k P T (z.physicalSlots k)) chargeBody) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  have hp : Proof hypotheses (well (.unary .succ (.unary .succ width)) (SeedPrior.body z k P T)) :=
    (z.seedFrame k P T).formulaOk (w.guardedFrame k (fullPorts k Q)) (SeedPrior.logOk z k).up _
  have h := SeedPrior.law ctx (memberOk (oldBookOk z k)) hp (chargeValid (.unary .succ width))
  exact HistoryRow.apply (h.history (language k)) (seen.cast (SeedPrior.reshape z k P T))

end SeedInput

open SeedInput (chargeBody)

include v in
def seedCreditMove (l : Term 29) :
    let S := z.seedFrame k P T
    let q := SeedPrior.gate z k P T
    Proof hypotheses (.eq (S.form (extend σ) (solvent q (rise l)))
      (book (S.expr (extend σ 0) (rise l)) (z.seedGuard k P T σ) chargeBody)) := by
  intro S q
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let R := fullPorts k Q
  have cap : creditWidth ≤ S.arity := Nat.le_trans (frameCredit k) (w.frameSize k R.guarded)
  have pre : Slot.formulaPeak presence < S.arity :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) cap
  have fee : Slot.formulaPeak FamilyCode.cost < S.arity :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) cap
  let C := SeedInput.charge (.var (n := 31) 0)
  let e := S.staticForm (Δ := hypotheses) (extend (extend σ)) C fee
  let d := seedBookEq S (w.guardedFrame k R) pre v.up (rise l) q chargeBody
  rw [solvent,Inaccessible.Induction.Stored.valid,atBalance]
  refine Proof.eqTrans ?_ d
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _) (pairMove 3 (.refl _) e.symmEq))

def initialCredit (G : Template.Ambient hypotheses (.unary .succ width))
    (seen : HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0)
      (SeedPrior.recognized z k P T))
    (compat : HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0)
      (SeedInput.gradeEq z k)) :
    HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0)
      ((z.seedFrame k P T).form (extend (z.physicalSlots k))
        (solvent (SeedPrior.gate z k P T) (rise (.var 10)))) := by
  have ctx := G.valid 0
  let old := SeedInput.priorFunds z k P T ctx seen
  let paid := SeedInput.paidAtRoot z k G compat
  let h := appendHistory ctx (SeedInput.oldBookOk z k) (SeedInput.newTicketOk z k)
    (z.seedGuardOk k P T (z.physicalSlots k) (z.physicalValid k))
    (SeedInput.chargeValid (.unary .succ width)) old paid
  let eq := z.seedCreditMove k P T (z.physicalSlots k) (z.physicalValid k) (.var 10)
  exact HistoryRow.cast h eq.symmEq

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
