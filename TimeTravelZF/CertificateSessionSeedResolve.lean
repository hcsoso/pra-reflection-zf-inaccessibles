import TimeTravelZF.CertificateSessionSeedArgs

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

def seedDeparture
    (v : Admissible hypotheses σ width)
    (branches :
      let D := z.seedRun k P rest fallback T.scan (route r)
      FixedBranches (z.seedFrame k P T) D r (.var (n := 33) 2) (.var 1) (.var 0))
    (row : z.seedScanner k P rest fallback T a σ)
    (entry : z.seedEntry k P rest fallback T a σ)
    (minRow : z.seedMinimum k P rest fallback T a σ v r.minimum) :
    z.seedResult k P rest fallback T a σ := by
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  let ch := channels k Q
  let S := z.seedFrame k P T
  let D := z.seedRun k P rest fallback T.scan (route r)
  let u := z.seedFields k P T
  let t := w.bind k ch
  let ok := w.guardedFrame k R
  let G := u.launching k
  let H := S.seedScope D ok v G (a.guard D) a.input
  have pop : Template.Standard.Populated G := Template.Standard.populated _ _
  have room := w.sessionRoom k (reserveScreen (receiverPorts k (responsePorts k Q)) k)
  have start := Slot.Launch.seedChecked D w (channels k (probePorts k P)) σ (a.guard D)
    a.input a.table (RootCode.guardThree T.scan) T ok v room (z.launchFits k P T.scan)
    (raw := w.rawAt k ch) (admission := w.siteAtFrame k ch) rfl (z.channelCode k P T.scan) row
  have fixed := z.historyModeProof k (launchPorts k P T.scan) rest fallback r branches
  have step := S.historyStep D ok v.up H fixed minRow
  exact S.departSeed D (t.returns k (frameWidth k) (frameController k))
    room (t.fits k (frameWidth k)) ok v pop a.p a.labels a.base a.aux a.table a.word a.src
    entry step start

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
