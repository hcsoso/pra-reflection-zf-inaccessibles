import TimeTravelZF.CertificateSessionHistoryStep
import TimeTravelZF.CertificateSessionSpecialReturns

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open CommandProof (OrdinaryArm actions FixedBranches specialArm)
variable {n : Nat} {slot : Slot 2} {D : Session} {raw admission : Program 1} {a table t : Term n}
set_option maxHeartbeats 4000000

def assembleFixedBranches (room : SpecialRoom D.k slot)
    (gate : D.site = Mode.Screen.site D.k raw admission) (programs : CounterTables D)
    (channel : PriceFloor.Channel slot D)
    {regular minimum left right collect : Program 2}
    (one : OrdinaryArm slot D 1 regular a table t)
    (three : OrdinaryArm slot D 3 left a table t)
    (four : OrdinaryArm slot D 4 right a table t)
    (five : OrdinaryArm slot D 5 collect a table t) :
    FixedBranches slot D (actions D regular minimum left right collect) a table t :=
  let special := specialReturns (D := D) (a := a) (table := table) (t := t) room gate programs channel
  ⟨specialArm room.write (special .roof), specialArm room.write (special .collection),
    specialArm room.write (special .graph), specialArm room.write (special .counter),
    one,three,four,five⟩

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session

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
structure HistoryRemainder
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
            (Session.Final.idle D (rise (rise x)) (rise (rise y)) (.var 0)).neg))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 4000000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

def historyRemainder (r : Actions) :=
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback (route r)
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  Slot.HistoryRemainder (w.frame k R.guarded) D (w.guardedFrame k R)
    (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig) baseState.current r.minimum

def historyRestarts (r : Actions)
    (branches :
      let Q := modePorts k P
      let s := selected k z Q
      let c := channels k Q
      let D := s.screenedService k c rest fallback (route r)
      FixedBranches (s.frame k c) D r (.var (n := 33) 2) (.var 1) (.var 0))
    (pending : z.historyRemainder k (modePorts k P) rest fallback orig r) :
    z.restarts k (modePorts k P) rest fallback (route r) orig := by
  let Q := responsePorts k (modePorts k P)
  let R := fullPorts k Q
  let w := selected k z (modePorts k P)
  let D := w.screenedService k R.guarded rest fallback (route r)
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  exact (w.frame k R.guarded).assembleHistory D
    (w.sessionRoom k (reserveScreen (receiverPorts k Q) k))
    (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current (z.historyModeProof k P rest fallback r branches) pending.minimum pending.start

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
