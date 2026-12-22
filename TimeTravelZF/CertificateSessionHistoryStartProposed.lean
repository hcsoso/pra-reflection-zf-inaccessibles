import TimeTravelZF.CertificateSessionHistoryStartCandidate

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

/-- A command and a scanner *code* are unnecessary when forming the
    register formulas. Their only scanner occurrence is the marker at
    the fixed frame width. -/
def probePorts (k : Nat) (P : Ports) := modePorts k (launchPorts k P .zero)

def launchInput (orig : Term 29) :=
  Restart.payload (.var 20) baseState.current (.var 17) (TreeScan.Travel.pair baseState.log (requestData orig))

def sample :=
  let a := probePorts k P
  let w := selected k z a
  let ch := channels k a
  let D := w.screenedService k ch rest fallback (.zero 2)
  let x := launchInput orig
  let B := Slot.shield D (.var 20) (.var 17) baseState.current x (.var 27)
  Slot.Launch.proposal D w ch (Layout.slotsFor k w.input) B x (.var 27) (requestState orig) scan code

def candidateScan :=
  ((symbols scan).select (combined 29) (z.sample k P rest fallback orig scan code).test).scan

def candidatePorts := launchPorts k P (z.candidateScan k P rest fallback orig scan code)

def channelCode (s : Term 2) :
    let a := modePorts k (launchPorts k P s)
    let w := selected k z a
    let ch := channels k a
    Proof hypotheses (.eq ((w.frame k ch).code (w.scanAt k ch)) (RootCode.guardThree s)) := by
  let a := modePorts k (launchPorts k P s)
  let w := selected k z a
  let ch := channels k a
  change Proof hypotheses (.eq (((w.bind k ch).slots k (frameWidth k)).code
    ((w.bind k ch).scanner k (frameWidth k))) (RootCode.guardThree s))
  rw [Ports.scanCode]
  exact .refl _

def minimumAt (s : Term 2) (cmd : Program 2) :=
  let a := modePorts k (launchPorts k P s)
  let w := selected k z a
  let ch := channels k a
  let D := w.screenedService k ch rest fallback (.zero 2)
  let S := w.frame k ch
  let Q := fullPorts k (responsePorts k a)
  let G := ((w.withJournal k ch).screenedJournal k ch).opened k
  let x := launchInput orig
  let B := Slot.shield D (.var 20) (.var 17) baseState.current x (.var 27)
  let H := S.trialScope D (w.guardedFrame k Q) (Template.Root.fields k width w.symbol) G
    B x (.var 27) (requestState orig)
  HistoryRow (language k) hypotheses (.unary .succ (inner width)) (H.tail 0)
    (S.form (extend (Layout.slotsFor k w.input)) (minimumLaw D cmd 30))

def candidateMinimum (cmd : Program 2) :=
  z.minimumAt k P rest fallback orig (z.candidateScan k P rest fallback orig scan code) cmd

theorem exactCandidate {ρ : Fin 2 → Nat} {q : Program 3}
    (exactCode : Pattern.eval ρ scan = program q)
    (correct : let h := z.sample k P rest fallback orig scan code
               Pattern.eval ρ h.observed = Pattern.eval ρ h.expected) :
    Pattern.eval ρ (z.candidatePorts k P rest fallback orig scan code).scan = program q := by
  let h := z.sample k P rest fallback orig scan code
  change Pattern.eval ρ (((symbols scan).select (combined 29) h.test).scan) = _
  simp only [Slot.Launch.Symbols.select,Slot.Launch.Symbols.head,Slot.replaceMarker]
  exact (RootCode.guarded ρ _ _ (h.accepted correct)).trans (RootCode.guardThreeEval ρ exactCode)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
