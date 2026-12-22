import TimeTravelZF.CertificateInventoryBook

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 450000

open Template (HistoryRow Row pairMove)
open FamilyCode (presence inner)
open Walk (Action)
open Inaccessible.Induction (language)
open TreeScan.Travel (mem)


open Template.Standard (skip)
open Pattern (extend)
open PRA.Specialize
open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {g : Term 2}

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)




open AnswerCode.Route.Service (Site)

open AnswerCode.Route.Service.Site (Supply)


open AnswerCode.Route.Service (chargeLaw needed values body packedFrame ρ)
open AnswerCode.Route.Service.Site (Address)


open AnswerCode.Route.Service.Site



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
set_option maxHeartbeats 250000
set_option pp.maxSteps 310

def logFormula (s : Slot 2) (τ : Pattern.Slots 2 m) (log : Term m)
    (test : Program 1) (answer : Term 2) :=
  cons (.numeral 4) (arrow (s.form (extend τ) (mem (rise log) (.var 0)))
    (arrow (s.form (extend τ) (prior test (.var 0)).neg) answer))

def logFormulaEq (τ : Pattern.Slots 2 m) (log : Term m) {answer : Term 2}
    (ha : Proof hypotheses (.eq answer answerBody)) :
    Proof hypotheses (.eq (logFormula (z.frame k P) τ log (z.ordinaryAtFrame k P) answer)
      (z.logAt k (z.frame k P) τ log)) := by
  have cap : formulaPeak presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have a := memberRead (z.frame k P) τ log
    (Nat.le_trans cap (Nat.le_trans (frameCredit k) (z.frameSize k P)))
  have b := z.inspectionAgreement k P (frameWidth k)
    (Nat.le_trans (fitsController k) (frameController k)) (Layout.slotsFor k z.input)
  exact mapTwo .nodeCode (.refl _) (pairMove 3 a
    (pairMove 3 (pairMove 3 b.symmEq (.refl bottom)) ha))

def directLogEq :
    Proof hypotheses (.eq (cons (.numeral 4) (z.loggedBody k P))
      (z.logAt k (z.frame k P) (Layout.slotsFor k z.input) (.var 10))) :=
  z.logFormulaEq k P (Layout.slotsFor k z.input) (.var 10) (.refl answerBody)

def trialLogEq (log : Term 30) :
    Proof hypotheses (.eq (cons (.numeral 4) (z.logBody k P log))
      (z.logAt k (z.frame k P) (z.liftedSlots k) log)) :=
  z.logFormulaEq k P (z.liftedSlots k) log (answer := raisedAnswer)
    (Inert.fixedForm .shift (answerClosed .zero))


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields