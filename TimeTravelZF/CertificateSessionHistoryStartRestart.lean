import TimeTravelZF.CertificateSessionHistoryStartProposed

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
set_option maxHeartbeats 350000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

def candidateAt (s : Term 2) (choice : s = z.candidateScan k P rest fallback orig scan code)
    (r : Actions) (done : z.minimumAt k P rest fallback orig s r.minimum) :
    z.lateRemainder k (modePorts k (launchPorts k P s)) rest fallback orig r := by
  let a := modePorts k (launchPorts k P s)
  let Q := responsePorts k a
  let R := fullPorts k Q
  let ch := R.guarded
  let w := selected k z a
  let D := w.screenedService k ch rest fallback (route r)
  let u := (w.withJournal k ch).screenedJournal k ch
  let x := launchInput orig
  let B := Slot.shield D (.var 20) (.var 17) baseState.current x (.var 27)
  let σ := Layout.slotsFor k w.input
  let gt := w.guardedFrame k R
  let v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have ready := Slot.Launch.launchChecked D w (channels k (probePorts k P)) σ B x (.var 27)
    (requestState orig) scan code (RootCode.guardThree s) (congrArg RootCode.guardThree choice) gt v
    (w.sessionRoom k (reserveScreen (receiverPorts k Q) k)) (z.launchFits k P s)
    (raw := w.rawAt k ch) (admission := w.siteAtFrame k ch) rfl (z.channelCode k P s)
  exact (w.frame k ch).withLaunch D gt v (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current r.minimum done ready

def candidateLaunch (r : Actions)
    (done : z.candidateMinimum k P rest fallback orig scan code r.minimum) :
    z.lateRemainder k (modePorts k (z.candidatePorts k P rest fallback orig scan code))
      rest fallback orig r :=
  z.candidateAt k P rest fallback orig scan code _ rfl r done

def candidateRestart (r : Actions)
    (branches :
      let a := modePorts k (z.candidatePorts k P rest fallback orig scan code)
      let w := selected k z a
      let ch := channels k a
      let D := w.screenedService k ch rest fallback (route r)
      FixedBranches (w.frame k ch) D r (.var (n := 33) 2) (.var 1) (.var 0))
    (done : z.candidateMinimum k P rest fallback orig scan code r.minimum) :
    let a := modePorts k (z.candidatePorts k P rest fallback orig scan code)
    let w := selected k z a
    let ch := channels k a
    let u := (w.withJournal k ch).screenedJournal k ch
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  z.lateRestart k (z.candidatePorts k P rest fallback orig scan code) rest fallback orig r branches
    (z.candidateLaunch k P rest fallback orig scan code r done)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
