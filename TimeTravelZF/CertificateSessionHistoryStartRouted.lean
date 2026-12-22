import TimeTravelZF.CertificateSessionHistoryStartUniform

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 250000
set_option pp.maxSteps 180

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open ScanTable.Bridge (NodeFits LaunchFits sameNot threeEq)

open ScanTable.Bridge (source DirectFits sourceEq)
open ScanTable.FixedLookup (noSets directSets)
open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth)
open ScanTable.FixedBook (full)

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

open ScanTable.FixedLookup (numbersLaw finalSites remainingLaw reduceNumbers)

open ScanTable.FixedLookup (keysOf)
open ScanTable.FixedLookup.NumberGate (replyLaw fromReply)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)

open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth sitesWidth Handler removeSites resolved)

open ScanTable.FixedLookup renaming result → remainderHit
open Inaccessible.Induction.Transfer
open ScanTable.FixedLookup (outerMiss)
open ScanTable.FixedLookup.NumberGate (off)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt)

open Session.CommandProof (minimumLaw)
structure LaunchWork (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) (cmd : Program 2)
    (t : Slot 2) (r b : Program 3) (key : Program 2) (rows : List Key) where
  minimum :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
        (slot.form (extend σ) (minimumLaw D cmd (m+1)))
  cases :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let U := slot.stalledScope D ok v G (shield D p labels src x y) x y z
      VariableCases t r b key rows (Inaccessible.Induction.language D.k) Δ
        (.unary .succ (.unary .succ w)) (U.tail 0) (extend (extend σ)) (.var 0)

def LaunchWork.complete
    {ok : slot.Good Δ} {v : Admissible Δ σ w} {G : Ambient Δ w}
    {p labels base aux y z : Term m} {src : History.Row m} {cmd : Program 2}
    {t : Slot 2} {r b : Program 3} {key : Program 2} {rows : List Key}
    (done : LaunchWork slot D ok v G p labels base aux y z src cmd t r b key rows)
    (room : Session.SessionRoom D.k slot) (cap : StallRoom D.k m slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (good : t.Good Δ) (fit : VariableRoom m t)
    (e : Proof Δ (.eq (slot.code D.scanner) (t.code (full r b))))
    (sub : keysOf finalSites ⊆ rows) (paths : Handler key) :
    LateRemainder slot D ok v G p labels base aux y z src cmd := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := shield D p labels src x y
  exact slot.withLaunch D ok v G p labels base aux y z src cmd done.minimum
    (slot.startVariable D room cap gate ok v G B x y z t good fit r b e key rows sub paths done.cases)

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
set_option maxHeartbeats 350000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

open ScanTable (Codes)
open ScanTable.FixedLookup (reader tailRule top finalSites keysOf)
open ScanTable.FixedLookup.NumberGate (Handler)
open Slot (formulaPeak)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)
open Pattern (extend)

variable (c : Codes) (d : Nat)

def routedPorts (k : Nat) (P : Ports) (c : Codes) (d : Nat) :=
  launchPorts k P (ScanTable.FixedLookup.scan c (launchWidth d))

def launchWork (r : Actions) (key : Program 2) (rows : List Key) :=
  let a := modePorts k (routedPorts k P c d)
  let Q := responsePorts k a
  let R := fullPorts k Q
  let w := selected k z a
  let D := w.screenedService k R.guarded rest fallback (route r)
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  Slot.LaunchWork (w.frame k R.guarded) D (w.guardedFrame k R)
    (Template.Root.fields k width w.symbol) (u.opened k)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27) (requestState orig)
    baseState.current r.minimum (reader c (launchWidth d))
    (tailRule c (launchWidth d)) (top c (launchWidth d)) key rows

def routedLaunch (r : Actions) (key : Program 2) (rows : List Key)
    (sub : keysOf finalSites ⊆ rows) (paths : Handler key)
    (done : z.launchWork k P rest fallback orig c d r key rows) :
    z.lateRemainder k (modePorts k (routedPorts k P c d)) rest fallback orig r := by
  let a := modePorts k (routedPorts k P c d)
  let Q := responsePorts k a
  let R := fullPorts k Q
  let w := selected k z a
  let D := w.screenedService k R.guarded rest fallback (route r)
  let code := ScanTable.FixedLookup.scan c (launchWidth d)
  exact Slot.LaunchWork.complete (w.frame k R.guarded) D done
    (w.sessionRoom k (reserveScreen (receiverPorts k Q) k)) (z.launchFits k P code)
    (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (ScanTable.FixedLookup.valid c (launchWidth d)) (variableFits c d)
    (z.launchScanner k P code (ScanTable.FixedLookup.checked c (launchWidth d))) sub paths

def routedRestart (r : Actions) (key : Program 2) (rows : List Key)
    (sub : keysOf finalSites ⊆ rows) (paths : Handler key)
    (branches :
      let Q := modePorts k (routedPorts k P c d)
      let s := selected k z Q
      let ch := channels k Q
      let D := s.screenedService k ch rest fallback (route r)
      FixedBranches (s.frame k ch) D r (.var (n := 33) 2) (.var 1) (.var 0))
    (done : z.launchWork k P rest fallback orig c d r key rows) :
    let Q := modePorts k (routedPorts k P c d)
    let w := selected k z Q
    let ch := channels k Q
    let u := (w.withJournal k ch).screenedJournal k ch
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  z.lateRestart k (routedPorts k P c d) rest fallback orig r branches
    (z.routedLaunch k P rest fallback orig c d r key rows sub paths done)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
