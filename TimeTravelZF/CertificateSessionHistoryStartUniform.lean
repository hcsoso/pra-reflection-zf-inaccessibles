import TimeTravelZF.CertificateSessionHistoryStartVariable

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
def withLaunch (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m) (cmd : Program 2)
    (minimum :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w) (H.tail 0)
        (slot.form (extend σ) (minimumLaw D cmd (m+1))))
    (launch :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ))
          (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    LateRemainder slot D ok v G p labels base aux y z src cmd := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  let B := shield D p labels src x y
  let A := trialReady D p labels src
  let I := lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)
  have law : Procedure slot (lastContext D B x y z)
      (.imp I.neg (.imp (restartData D A x y) I.neg)) :=
    .impIntro (.impIntro (.logical (.premise (.succ .zero))))
  exact ⟨minimum,HistoryRow.apply (slot.underLast D ok v G B x y z law) launch⟩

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
set_option maxHeartbeats 250000
set_option pp.maxSteps 180

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

open ScanTable (Codes)
open ScanTable.FixedLookup (reader tailRule top finalSites keysOf)
open ScanTable.FixedLookup.NumberGate (Handler)
open Slot (formulaPeak)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)
open Pattern (extend)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit

def launchWidth (d : Nat) := max d (Slot.variableCapacity 29).width

def launchPorts (k : Nat) (P : Ports) (a : Term 2) :=
  { P with
    scan := a
    minimumArity := max P.minimumArity (Slot.stallCapacity k 29).width }

variable (c : Codes) (d : Nat)

theorem launchFits (a : Term 2) :
    let Q := modePorts k (launchPorts k P a)
    Slot.StallRoom k 29 ((selected k z Q).frame k (channels k Q)) := by
  have i := Nat.le_max_right P.minimumArity (Slot.stallCapacity k 29).width
  have q := Nat.le_trans i (Nat.le_max_left _ (formulaPeak (FifthMode.law k Term.var) + 1))
  have a := Nat.le_trans q (Nat.le_max_left _ (responseCapacity k).width)
  have b := Nat.le_trans a (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have e := Nat.le_trans b (Nat.le_max_left _ (screenCapacity k).width)
  have h := Nat.le_trans e (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact (Slot.stallCapacity k 29).fits _ (Nat.le_trans h
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

theorem variableFits : Slot.VariableRoom 29 (reader c (launchWidth d)) :=
  (Slot.variableCapacity 29).fits (reader c (launchWidth d))
    (Nat.le_trans (Nat.le_max_right d (Slot.variableCapacity 29).width)
      (Nat.le_max_right ScanTable.FixedLookup.required.width (launchWidth d)))

def launchScanner (a : Term 2) (h : Proof hypotheses (.eq (RootCode.guardThree a) a)) :
    let p := modePorts k (launchPorts k P a)
    let Q := responsePorts k p
    let R := fullPorts k Q
    let w := selected k z p
    Proof hypotheses (.eq ((w.frame k R.guarded).code (w.scanAt k R.guarded)) a) := by
  let p := modePorts k (launchPorts k P a)
  let Q := responsePorts k p
  let R := fullPorts k Q
  let w := selected k z p
  change Proof hypotheses (.eq (((w.bind k R.guarded).slots k (frameWidth k)).code
    ((w.bind k R.guarded).scanner k (frameWidth k))) a)
  rw [Ports.scanCode,z.preserveScan k p]
  exact h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
