import TimeTravelZF.CertificateSessionHistoryStartTail

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150

/-- The first initial regular call is a reset. Its reply is tagged 17
    and causes a roof draw. Every other raw branch uses the lower tables. -/
def send (r : Program 3) :=
  selectTag 17 roofTicket (selectTag 4 (Regular.Initial.choose Regular.Initial.reset r) r)

def answer (k : Nat) (r : Program 3) :=
  selectTag 17 (Regular.Initial.Resume.program k) (selectTag 4 (Regular.Initial.choose Regular.Initial.hold r) r)

def route (D : Session) (selector rest back : Program 3) : Prop :=
  D.send = controllerSend D.k selector (send rest) ∧
    D.reply = controllerReply D.k selector (answer D.k back)

variable {selector rest back : Program 3}

def observed (D : Session) (a j q : Term n) (p r : Program 3) :=
  let g := packed D.fuel D.k a
  let y := reg D.k D.policy g
  Formula.conj (.eq (instruction D.k D.policy g j) (.ternary p j (Travel.pair (y j) q) g))
    (.eq (D.qAt a (.unary .succ j))
      (.ternary r (Travel.pair j (y j)) (Travel.pair (y (.unary .succ j)) q) g))

def run (room : LoadRoom D.k slot) (tag : d = 3 ∨ d = 16) (h : route D selector rest back)
    (x : Term n) (queue : Procedure slot Δ (.eq (D.qAt a j) (taggedWord d x))) :
    Procedure slot Δ (observed D a j (taggedWord d x) (send rest) (answer D.k back)) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let y := reg D.k D.policy g
  let s := Term.unary .succ j
  let z := Travel.pair j (y j)
  have r := OutputRun.output (k := D.k) (init := D.init) (emit := tickets D.k (runAt D.k D.send))
    (decide := updatesAt (replyAt D.k D.reply)) (g := g) (i := j) (x := taggedWord d x)
    gt room.fields queue
  refine join gt (.chainEq gt r.conjLeft ?_) (.chainEq gt r.conjRight ?_)
  · have law := sendTail (Δ := Δ) gt tag D.k selector (send rest) j (y j) g x
    rw [← h.1] at law
    exact law
  · have law := replyTail (Δ := Δ) gt tag D.k selector (answer D.k back) z (y s) g x
    rw [← h.2] at law
    exact law

def raw (room : LoadRoom D.k slot) (h : route D selector rest back)
    (x : Term n) (queue : Procedure slot Δ (.eq (D.qAt a j) (taggedWord 3 x))) :
    Procedure slot Δ (observed D a j (taggedWord 3 x)
      (Regular.Initial.choose Regular.Initial.reset rest)
      (Regular.Initial.choose Regular.Initial.hold back)) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let y := reg D.k D.policy g
  let s := Term.unary .succ j
  let z := Travel.pair j (y j)
  have r := run (D := D) (a := a) (j := j) room (Or.inl rfl) h x queue
  refine join gt (.chainEq gt r.conjLeft ?_) (.chainEq gt r.conjRight ?_)
  · refine .chainEq gt (passTag (d := 3) (a := 17) gt (by decide) (by decide) _ _ j (y j) g x) ?_
    exact TagChoice.applySwitch (j := 3) (a := 4) gt (by decide) _ _ j (y j) g x
  · refine .chainEq gt (passTag (d := 3) (a := 17) gt (by decide) (by decide) _ _ z (y s) g x) ?_
    exact TagChoice.applySwitch (j := 3) (a := 4) gt (by decide) _ _ z (y s) g x

def refill (room : LoadRoom D.k slot) (h : route D selector rest back)
    (x : Term n) (queue : Procedure slot Δ (.eq (D.qAt a j) (taggedWord 16 x))) :
    Procedure slot Δ (observed D a j (taggedWord 16 x) roofTicket (Regular.Initial.Resume.program D.k)) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let y := reg D.k D.policy g
  let s := Term.unary .succ j
  let z := Travel.pair j (y j)
  have r := run (D := D) (a := a) (j := j) room (Or.inr rfl) h x queue
  exact join gt (.chainEq gt r.conjLeft (TagChoice.applySwitch (j := 16) (a := 17) gt (by decide) _ _ j (y j) g x))
    (.chainEq gt r.conjRight (TagChoice.applySwitch (j := 16) (a := 17) gt (by decide) _ _ z (y s) g x))

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
