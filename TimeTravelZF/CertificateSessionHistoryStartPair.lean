import TimeTravelZF.CertificateSessionHistoryStartRoof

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


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)
variable {tags : List Nat}

variable {f reply minF minR : Program 3}

def drawnAt (D : Session) (a table u : Term n) (reply : Program 3) :=
  let t := snd (snd u)
  Formula.conj (carried D a (fst u) table (fst (Replay.books t)) (fst t) (fst (snd u))
    (fst (Replay.data t)) (snd (Replay.books t)) (Read.context u)
    (snd (Replay.inputs t)) (fst (Replay.evidence t)))
    (.eq (D.qAt a (.unary .succ (fst u))) (current D a u reply).answer)

def pairAt (room : LoadRoom D.k slot) (hold : CarryRoom D.k slot) (cap : DrawRoom d tags slot)
    (h : 8 ≤ d) (ne : d ≠ 18) (nc : d ≠ 19) (nr : d ≠ 20) (nl : d ≠ 26) (hit : d ∈ tags)
    (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape d u sz b l r))
    (laws : Procedure slot Δ (routed D a u rest back
      (Forward.choose 26 minF (GraphLeaf.install f tags)) (Forward.choose 26 minR reply))) :
    Procedure slot Δ (drawnAt D a table u reply) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := fst u
  let y := reg D.k D.policy g
  have both := afterMinimum room cap.toArmRoom h ne nc nr nl mode old cell laws
  have offer := selectRoof gt cap.select hit both.conjLeft f i (y i) g
  have draw := drawAt (Δ := Δ) cap.draw i (y i) g (Menu.originAt u)
  have ticket : Procedure slot Δ (pairTicket D a i) :=
    .chainEq gt (.chainEq gt both.conjRight.conjLeft offer) draw
  exact join gt (carry hold old ticket) both.conjRight.conjRight

def numericAt (room : LoadRoom D.k slot) (hold : CarryRoom D.k slot) (cap : DrawRoom d [8,9] slot)
    (test : d = 8 ∨ d = 9) (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape d u sz b l r))
    (laws : Procedure slot Δ (routed D a u rest back
      (Forward.choose 26 minF (Forward.tickets f)) (Forward.choose 26 minR reply))) :
    Procedure slot Δ (drawnAt D a table u reply) :=
  pairAt (f := f) room hold cap (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa using test) mode old cell laws

def stockAt (room : LoadRoom D.k slot) (hold : CarryRoom D.k slot)
    (cap : DrawRoom d [8,9,27,29] slot)
    (test : d = 27 ∨ d = 29) (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape d u sz b l r))
    (laws : Procedure slot Δ (routed D a u rest back
      (Forward.choose 26 minF (Forward.tickets (ArithmeticLeaf.extra f))) (Forward.choose 26 minR reply))) :
    Procedure slot Δ (drawnAt D a table u reply) :=
  pairAt (f := f) room hold cap (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rcases test with rfl | rfl <;> decide) mode old cell laws


end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
