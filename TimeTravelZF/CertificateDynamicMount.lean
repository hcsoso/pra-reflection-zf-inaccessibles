import TimeTravelZF.CertificateDynamicCargo

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan
variable {M : Model} {p data : Term n}

variable {src : Row n} {labels extra u : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → packedSite
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → sourceSite
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.baseCode)
open Frozen (contents)
variable {tab pc x w₀ ctx shelf tape aux : Term n} {scanner : Program 3}
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming records → activeRecords
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open Frozen (rowSpec subRowSpec running mounted loaded stored)
variable {N log vs cs : Term n} {init : Program 1} {emit decide rest back : Program 3}

namespace Dynamic
open Arithmetic.Certificate.Symbolic (file journal)
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {f : Program 1}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing renaming stored → fixedStore
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.FamilyCode (left right)
variable {site : Program 1}

def records (f site : Program 1) (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i table log shelf labels : Term n) :=
  let g := packed f k a
  let pol := runningPolicy k init emit decide
  let src := Restart.now k pol g i
  Formula.conj (.conj (Inputs.passes (checks k pol) i g)
    (.conj (.eq (tagTape k init emit decide g i) labels)
      (.conj (.eq (size labels) (size src.log))
        (.conj (oldSites site log)
          (left (filtered k (History.header g).budget src.log src.board labels log))))))
    (.conj (journal (packedCost f) scanner a log)
      (left (fixedStore k (History.header g).budget table src.log labels log shelf)))

def runningAt (f site : Program 1) (scanner : Program 3) (a log : Term n) :=
  Formula.conj (Entries.Variable.block f scanner a log) (oldSites site log)

def mountedAt (f site : Program 1) (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (p : Term n) (src : Row n) (labels base aux tab shelf : Term n) :=
  let a := Travel.pair p (contents src labels base aux)
  Formula.conj (records f site k init emit decide scanner a .zero tab base shelf labels)
    (Frozen.filteredAt (Frozen.original a) base)

def freshRows (room : LoadRoom k slot) (pol : Program 3) (aux : Term n)
    (ready : Procedure slot Δ (available k (History.header (startInput f k p)) src labels))
    (files : Procedure slot Δ (cargoAt f scanner p k (History.header (startInput f k p)).budget
      tab src.log src.board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k (History.header (startInput f k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs)) :
    let h := packed f k (Travel.pair p (contents src labels log aux))
    let dst := now k pol h .zero
    Procedure slot Δ (rows f scanner k (Frozen.rowArgs (History.header h).budget dst.log dst.board
      p tab labels tape log shelf w₀ ctx vs cs)) := by
  have boot := recover room f pol (Travel.pair log aux) ready
  have same := boot.conjLeft.conjLeft
  have budget := Procedure.unary room.wide .leftCode
    (.unary room.wide .leftCode boot.conjRight)
  exact relocate room.wide budget same.conjLeft same.conjRight.conjLeft files items

def mount (room : LoadRoom k slot) (init : Program 1) (emit decide : Program 3)
    (ready : Procedure slot Δ (available k (History.header (startInput f k p)) src labels))
    (files : Procedure slot Δ (cargoAt f scanner p k (History.header (startInput f k p)).budget
      tab src.log src.board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k (History.header (startInput f k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs))
    (block : Procedure slot Δ (runningAt f site scanner (Travel.pair p (contents src labels log aux)) log)) :
    Procedure slot Δ (mountedAt f site k init emit decide scanner p src labels log aux tab shelf) := by
  let pol := runningPolicy k init emit decide
  let h := packed f k (Travel.pair p (contents src labels log aux))
  have boot := recover room f pol (Travel.pair log aux) ready
  have fresh := (freshRows room pol aux ready files items).conjLeft
  have gt := room.wide
  have start : ArithmeticRow Δ (.eq (tagTape k init emit decide h .zero) (initial k pol h)) :=
    ⟨Restart.startTape k init emit decide h,fun _ _ => trivial⟩
  have tags := Procedure.chainEq gt (.small gt start) boot.conjLeft.conjRight
  have align := files.conjRight.conjRight.conjLeft
  have pages := boot.conjLeft.conjLeft.conjLeft
  exact join gt (join gt
    (join gt (.small gt (emptyPass _ _)) (join gt tags
      (join gt (.chainEq gt align (.symm gt (.unary gt Lists.size pages)))
      (join gt block.conjRight fresh.conjRight.conjLeft.conjLeft))))
    (join gt block.conjLeft.conjLeft fresh.conjLeft.conjLeft.conjLeft))
    block.conjLeft.conjRight

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
