import TimeTravelZF.CertificateFreeScreen

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 4000000

open Dynamic
variable (D : Session)


open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate


structure RestartCases (S : Slot 2) (session : Session) (ok : S.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) where
  step :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := S.trialScope session ok v G (shield session p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ w)
        (H.tail 0) (S.form (extend σ) (session.contract (m+1)))
  start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := S.trialScope session ok v G (shield session p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language session.k) Δ (.unary .succ (.unary .succ w))
        (cons (S.form (extend (extend σ)) (Register.last (occurrences session (rise x) (rise y))))
          (H.up.tail 0))
        (S.form (extend (extend σ))
          (Session.Final.idle session (rise (rise x)) (rise (rise y)) (.var 0)).neg)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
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

def restarts :=
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  Slot.RestartCases (w.frame k R.guarded) D (w.guardedFrame k R)
    (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current


/-- No numerical case remains among the controller hypotheses. -/
def rejectInitial (h : z.restarts k P rest fallback cmd orig) :
    (selected k z P).screenCasesFree k (fullPorts k (responsePorts k P)) rest fallback cmd orig := by
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  let t := w.bind k R.guarded
  have pop : Template.Standard.Populated (u.opened k) :=
    Template.Standard.populated (u.withSaved k).outer (u.contentsOk k)
  exact (w.frame k R.guarded).fromFree D (t.returns k (frameWidth k) (frameController k))
    (w.sessionRoom k (reserveScreen (receiverPorts k Q) k)) (t.fits k (frameWidth k))
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) pop
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current (w.screenPrepared k R) h.step
    (z.numericalContradictionFree k P rest fallback cmd orig) h.start

def restartContradiction (h : z.restarts k P rest fallback cmd orig) :
    let w := selected k z P
    let Q := channels k P
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  z.screenFinishFree k P rest fallback cmd orig (z.rejectInitial k P rest fallback cmd orig h)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields