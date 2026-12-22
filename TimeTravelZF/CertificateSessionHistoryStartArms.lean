import TimeTravelZF.CertificateSessionHistoryStartOpcode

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

structure ArmRoom (d : Nat) (slot : Slot 2) : Prop where
  queue : Slot.formulaPeak (rawSchema d) < slot.arity
  op20 : Slot.formulaPeak (opSchema d 20) < slot.arity
  op26 : Slot.formulaPeak (opSchema d 26) < slot.arity

def armCapacity (d : Nat) : Capacity (ArmRoom d) := by derive_capacity

def resetOutputs (room : LoadRoom D.k slot) (cap : ArmRoom 20 slot)
    (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape 20 u sz b l r)) :
    Procedure slot Δ (observed D a (fst u) (Menu.originAt u) Regular.Initial.reset Regular.Initial.hold) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := fst u
  let y := reg D.k D.policy g
  have got := registeredRaw room cap.queue (by decide) (by decide) (by decide) mode old cell
  have yes := takeOpcode gt cap.op20 got.conjLeft
  exact join gt (.chainEq gt got.conjRight.conjLeft (yes _ _ i (y i) g))
    (.chainEq gt got.conjRight.conjRight (yes _ _ (Travel.pair i (y i)) (y (.unary .succ i)) g))

def routed (D : Session) (a u : Term n) (rest back f reply : Program 3) :=
  let c := current D a u back
  Formula.conj (.eq (c.order rest) (c.order f)) (c.returns reply)

variable {f reply minF minR : Program 3}

def afterRegular (room : LoadRoom D.k slot) (cap : ArmRoom d slot)
    (h : 8 ≤ d) (ne : d ≠ 18) (nc : d ≠ 19) (nr : d ≠ 20) (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape d u sz b l r))
    (laws : Procedure slot Δ (routed D a u rest back f reply)) :
    Procedure slot Δ (.conj (WidthScan.atom d (Read.subject u))
      (observed D a (fst u) (Menu.originAt u) f reply)) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := fst u
  let y := reg D.k D.policy g
  have got := registeredRaw room cap.queue h ne nc mode old cell
  have skip := skipOpcode gt cap.op20 nr got.conjLeft
  refine join gt got.conjLeft (join gt (.chainEq gt got.conjRight.conjLeft ?_)
    (.chainEq gt got.conjRight.conjRight ?_))
  · exact .chainEq gt (skip _ _ i (y i) g) laws.conjLeft
  · exact .chainEq gt (skip _ _ (Travel.pair i (y i)) (y (.unary .succ i)) g) laws.conjRight

def atMinimum (room : LoadRoom D.k slot) (cap : ArmRoom 26 slot) (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape 26 u sz b l r))
    (laws : Procedure slot Δ (routed D a u rest back (Forward.choose 26 minF f) (Forward.choose 26 minR reply))) :
    Procedure slot Δ (observed D a (fst u) (Menu.originAt u) minF minR) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := fst u
  let y := reg D.k D.policy g
  have got := afterRegular room cap (by decide) (by decide) (by decide) (by decide) mode old cell laws
  have yes := takeOpcode gt cap.op26 got.conjLeft
  exact join gt (.chainEq gt got.conjRight.conjLeft (yes _ _ i (y i) g))
    (.chainEq gt got.conjRight.conjRight (yes _ _ (Travel.pair i (y i)) (y (.unary .succ i)) g))

def afterMinimum (room : LoadRoom D.k slot) (cap : ArmRoom d slot)
    (h : 8 ≤ d) (ne : d ≠ 18) (nc : d ≠ 19) (nr : d ≠ 20) (nl : d ≠ 26)
    (mode : route D selector rest back)
    (old : Procedure slot Δ (D.registeredAt a table u)) (cell : Procedure slot Δ (shape d u sz b l r))
    (laws : Procedure slot Δ (routed D a u rest back (Forward.choose 26 minF f) (Forward.choose 26 minR reply))) :
    Procedure slot Δ (.conj (WidthScan.atom d (Read.subject u))
      (observed D a (fst u) (Menu.originAt u) f reply)) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := fst u
  let y := reg D.k D.policy g
  have got := afterRegular room cap h ne nc nr mode old cell laws
  have skip := skipOpcode gt cap.op26 nl got.conjLeft
  exact join gt got.conjLeft (join gt (.chainEq gt got.conjRight.conjLeft (skip _ _ i (y i) g))
    (.chainEq gt got.conjRight.conjRight (skip _ _ (Travel.pair i (y i)) (y (.unary .succ i)) g)))


end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
