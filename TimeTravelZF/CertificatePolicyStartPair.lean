import TimeTravelZF.CertificatePolicyPack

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
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy, run → queueRun
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block renaming queued → queueAt
open Frozen (launchQueue selector commandAt contents)
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
variable {run back : Program 3}

def startPair (k : Nat) (run back : Program 3) (g : Term n) :
    let send := tickets k run
    let recv := updatesAt back
    let pol := runningPolicy k (launchQueue k) send recv
    ArithmeticRow Δ (.eq (queueRun k (launchQueue k) send recv g .zero)
      (Travel.pair (Restart.reg k pol g .zero)
        (.ternary router g (Restart.reg k pol g .zero) (.unary selector g)))) := by
  let send := tickets k run
  let recv := updatesAt back
  let pol := runningPolicy k (launchQueue k) send recv
  let f : Fin 1 → Term n := Fin.cases g Fin.elim0
  have h : ArithmeticRow Δ (.eq (Restart.reg k pol g .zero) (.unary (firstRow k) g)) :=
    ⟨recBase g (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩
  have r : ArithmeticRow Δ (.eq (queueRun k (launchQueue k) send recv g .zero)
      (.unary (pairCode.apply₂ (firstRow k) (launchQueue k)) g)) :=
    ⟨recBase g _ _,fun _ _ => trivial⟩
  have e : ArithmeticRow Δ (.eq (.unary (launchQueue k) g)
      (.ternary router g (Restart.reg k pol g .zero) (.unary selector g))) :=
    .ternaryApp router (.project f 0) h.symmEq (.refl (.app selector f))
  exact r.eqTrans (.binaryApp .pairCode h.symmEq e)

def queueFirst (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (run back : Program 3) (g : Term n) :
    let pol := runningPolicy k (launchQueue k) (tickets k run) (updatesAt back)
    Procedure slot Δ (.eq (queueAt k (launchQueue k) run back g .zero)
      (.ternary router g (Restart.reg k pol g .zero) (.unary selector g))) :=
  Procedure.second lt (.small gt (startPair k run back g))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
