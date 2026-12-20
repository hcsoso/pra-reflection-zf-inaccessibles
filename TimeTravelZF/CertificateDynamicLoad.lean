import TimeTravelZF.CertificateDynamicMount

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
open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
variable {site : Program 1}

def loadedAt (f site : Program 1) (k : Nat) (init : Program 1) (rest back scanner : Program 3)
    (a i tab log labels tape w₀ shelf ctx vs cs : Term n) :=
  let emit := tickets k rest
  let decide := updatesAt back
  let pol := runningPolicy k init emit decide
  let h := packed f k a
  let dst := now k pol h i
  let fresh := rows f scanner k (Frozen.rowArgs (History.header h).budget dst.log dst.board
    (fst a) tab labels tape log shelf w₀ ctx vs cs)
  let records := Formula.conj (Inputs.passes (checks k pol) i h)
    (.conj (.eq (tagTape k init emit decide h i) labels)
      (.conj (.eq (size labels) (size dst.log))
        (.conj (oldSites site log) (takeL (takeL (takeR (takeL fresh)))))))
  let journal := Entries.Variable.checked f scanner a log
  let files := takeL (takeL fresh)
  let rowsOK := takeR fresh
  let book := takeR (takeL files)
  let scan := takeR (takeR files)
  let tail := takeR rowsOK
  let funds := takeR (takeR (takeR (takeL fresh)))
  let reserve := takeL funds
  Formula.conj (Formula.conj
    (Formula.conj (Formula.conj records
      (Formula.conj journal (takeL (takeL files))))
      (Formula.conj (takeL rowsOK) (Formula.conj (takeL book)
        (Formula.conj (takeL tail) (Formula.conj (takeR book) (takeL (takeR tail)))))))
    (Formula.conj (takeR scan) (Formula.conj (takeL reserve)
      (Formula.conj (takeL (takeR reserve)) (Formula.conj (takeR (takeR reserve))
        (Formula.conj (takeL (takeR funds)) (Formula.conj (takeR (takeR funds))
          (Formula.conj (takeL scan) (takeR (takeR tail))))))))))
    (takeL (takeR (takeL fresh)))


def loadRows (room : LoadRoom k slot) (init : Program 1) (rest back : Program 3) (aux : Term n)
    (ready : Procedure slot Δ (available k (History.header (startInput f k p)) src labels))
    (files₀ : Procedure slot Δ (cargoAt f scanner p k (History.header (startInput f k p)).budget
      tab src.log src.board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k (History.header (startInput f k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs))
    (block : Procedure slot Δ (runningAt f site scanner (Travel.pair p (contents src labels log aux)) log))
    (journal : Procedure slot Δ (Entries.Variable.checked f scanner (Travel.pair p (contents src labels log aux)) log)) :
    Procedure slot Δ (loadedAt f site k init rest back scanner (Travel.pair p (contents src labels log aux))
      .zero tab log labels tape w₀ shelf ctx vs cs) := by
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


end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
