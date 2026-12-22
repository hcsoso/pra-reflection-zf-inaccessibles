import TimeTravelZF.CertificateSessionHistoryStartTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.CommandProof (minimumLaw)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session)
set_option maxHeartbeats 4000000

/-- The two branch obligations at their original binder levels. -/
structure LateRemainder
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) (cmd : Program 2) where
  minimum :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
        (slot.form (extend σ) (minimumLaw D cmd (m+1)))
  start :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let A := trialReady D p labels src
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ))
          (.imp (restartData D A x y)
            (Session.Final.lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg))


def resolveLate (area : Return.Room D.k slot) (room : Session.SessionRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) {G : Ambient Δ w} (pop : Template.Standard.Populated G)
    (p labels base aux y z : Term m) (src : History.Row m)
    {cmd : Program 2}
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (trialReady D p labels src)))
    (fixed : Procedure slot [] (.imp (minimumLaw D cmd (m+1)) (D.contract (m+1))))
    (answer :
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (cons (slot.form (extend σ) (freeResult D p labels base aux y src))
          (G.up.tail 0)) bottom)
    (pending : LateRemainder slot D ok v G p labels base aux y z src cmd) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.active x y z).neg) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := shield D p labels src x y
  let H := slot.trialScope D ok v G B x y z
  have step := slot.historyStep D ok v.up H fixed pending.minimum
  have start := HistoryRow.apply pending.start (slot.underLast D ok v G B x y z
    (slot.readRestart D room gate p labels src x y z))
  exact slot.fromLate D area room compat ok v pop p labels base aux y z src ready step answer start

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot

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
set_option maxHeartbeats 4000000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

def lateRemainder (r : Actions) :=
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback (route r)
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  Slot.LateRemainder (w.frame k R.guarded) D (w.guardedFrame k R)
    (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current r.minimum

def lateRestart (r : Actions)
    (branches :
      let Q := modePorts k P
      let s := selected k z Q
      let c := channels k Q
      let D := s.screenedService k c rest fallback (route r)
      FixedBranches (s.frame k c) D r (.var (n := 33) 2) (.var 1) (.var 0))
    (pending : z.lateRemainder k (modePorts k P) rest fallback orig r) :
    let w := selected k z (modePorts k P)
    let Q := channels k (modePorts k P)
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom := by
  let Q := responsePorts k (modePorts k P)
  let R := fullPorts k Q
  let w := selected k z (modePorts k P)
  let D := w.screenedService k R.guarded rest fallback (route r)
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  let t := w.bind k R.guarded
  have pop : Template.Standard.Populated (u.opened k) :=
    Template.Standard.populated (u.withSaved k).outer (u.contentsOk k)
  apply z.screenFinishFree k (modePorts k P) rest fallback (route r) orig
  exact (w.frame k R.guarded).resolveLate D (t.returns k (frameWidth k) (frameController k))
    (w.sessionRoom k (reserveScreen (receiverPorts k Q) k)) (t.fits k (frameWidth k))
    (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) pop
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current (w.screenPrepared k R) (z.historyModeProof k P rest fallback r branches)
    (z.numericalContradictionFree k (modePorts k P) rest fallback (route r) orig) pending

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
