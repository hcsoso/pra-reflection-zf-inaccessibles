import TimeTravelZF.CertificateLedgerNumerical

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

def numericalContradiction :
    let Q := responsePorts k P
    let w := selected k z P
    let G := w.numberScope k (fullPorts k Q) rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0) bottom :=
  z.trialFinish k P rest fallback cmd orig

def pending :=
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  Slot.PendingCases (w.frame k R.guarded) D (w.guardedFrame k R)
    (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current

def contractCases (h : z.pending k P rest fallback cmd orig) :
    (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig := by
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  exact (w.frame k R.guarded).useNumerical D (w.sessionRoom k (reserveScreen (receiverPorts k Q) k))
    (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current
    (z.numericalContradiction k P rest fallback cmd orig) h

def screenedContradiction (h : z.pending k P rest fallback cmd orig) :
    let w := selected k z P
    let Q := channels k P
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  z.screenFinish k P rest fallback cmd orig (z.contractCases k P rest fallback cmd orig h)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields