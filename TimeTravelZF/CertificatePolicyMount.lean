import TimeTravelZF.CertificatePolicySnapshot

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

def emptyPass (q : Program 2) (x : Term n) : ArithmeticRow Δ (Inputs.passes q .zero x) :=
  ⟨nilBase x (Inputs.step q),fun d _ => (Slot.safeTrans d _ _).mpr ⟨trivial,trivial⟩⟩

def freshRows (room : LoadRoom k slot) (pol : Program 3) (aux : Term n)
    (ready : Procedure slot Δ (available k (History.header (M.input k p)) src labels))
    (files : Procedure slot Δ (cargo M scanner p k (History.header (M.input k p)).budget
      tab src.log src.board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k (History.header (M.input k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs)) :
    let h := Packed.input M k (Travel.pair p (contents src labels log aux))
    let dst := now k pol h .zero
    Procedure slot Δ (rowSpec M scanner k (Frozen.rowArgs (History.header h).budget dst.log dst.board
      p tab labels tape log shelf w₀ ctx vs cs)) := by
  have boot := recoverRows room M pol (Travel.pair log aux) ready
  have same := boot.conjLeft.conjLeft
  have budget := Procedure.unary room.wide .leftCode
    (.unary room.wide .leftCode boot.conjRight.conjRight)
  exact moveRows room.wide budget same.conjLeft same.conjRight.conjLeft files items

def mount (room : LoadRoom k slot) (init : Program 1) (emit decide : Program 3)
    (ready : Procedure slot Δ (available k (History.header (M.input k p)) src labels))
    (files : Procedure slot Δ (cargo M scanner p k (History.header (M.input k p)).budget
      tab src.log src.board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k (History.header (M.input k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs))
    (block : Procedure slot Δ (running M k scanner (Travel.pair p (contents src labels log aux)) log)) :
    Procedure slot Δ (mounted M k init emit decide scanner p src labels log aux tab shelf) := by
  let pol := runningPolicy k init emit decide
  let h := Packed.input M k (Travel.pair p (contents src labels log aux))
  have boot := recoverRows room M pol (Travel.pair log aux) ready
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

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
