import TimeTravelZF.CertificatePolicyMount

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
open Frozen (rowSpec rowArgs subRowSpec running mounted loaded stored)
variable {N log vs cs : Term n} {init : Program 1} {emit decide rest back : Program 3}

def loadRows (room : LoadRoom k slot) (init : Program 1) (rest back : Program 3) (aux : Term n)
    (ready : Procedure slot Δ (available k (History.header (M.input k p)) src labels))
    (files₀ : Procedure slot Δ (cargo M scanner p k (History.header (M.input k p)).budget
      tab src.log src.board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k (History.header (M.input k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs))
    (block : Procedure slot Δ (running M k scanner (Travel.pair p (contents src labels log aux)) log))
    (journal : Procedure slot Δ (Frozen.holds M k scanner (Travel.pair p (contents src labels log aux)) log)) :
    Procedure slot Δ (loaded M k init rest back scanner (Travel.pair p (contents src labels log aux))
      tab log labels tape w₀ shelf ctx vs cs) := by
  let pol := runningPolicy k init (tickets k rest) (updatesAt back)
  have fresh := freshRows room pol aux ready files₀ items
  have logOK := mount room init (tickets k rest) (updatesAt back) ready files₀ items block
  have gt := room.wide
  have records := Procedure.conjLeft logOK
  have files := Procedure.conjLeft (Procedure.conjLeft fresh)
  have rowsOK := Procedure.conjRight fresh
  have book := Procedure.conjRight (Procedure.conjLeft files)
  have scan := Procedure.conjRight (Procedure.conjRight files)
  have tail := Procedure.conjRight rowsOK
  have funds := Procedure.conjRight (Procedure.conjRight (Procedure.conjRight (Procedure.conjLeft fresh)))
  have reserve := Procedure.conjLeft funds
  exact join gt (join gt
    (join gt (join gt (.conjLeft records)
      (join gt journal (.conjRight (.conjRight records))))
      (join gt (.conjLeft rowsOK) (join gt (.conjLeft book)
        (join gt (.conjLeft tail) (join gt (.conjRight book) (.conjLeft (.conjRight tail)))))))
    (join gt (.conjRight scan) (join gt (.conjLeft reserve)
      (join gt (.conjLeft (.conjRight reserve)) (join gt (.conjRight (.conjRight reserve))
        (join gt (.conjLeft (.conjRight funds)) (join gt (.conjRight (.conjRight funds))
          (join gt (.conjLeft scan) (.conjRight (.conjRight tail))))))))))
    (.conjLeft (.conjRight (.conjLeft fresh)))


end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
