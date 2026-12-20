import TimeTravelZF.CertificatePolicySelector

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

def queue (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (sel : Slot.formulaPeak (selectSchema k) < slot.arity)
    (M : Model) (run back : Program 3) (p : Term n) (src : Row n) (labels g aux : Term n) :
    let a := Travel.pair p (contents src labels g aux)
    let h := Packed.input M k a
    let pol := runningPolicy k (launchQueue k) (tickets k run) (updatesAt back)
    Procedure slot Δ (.eq (queueAt k (launchQueue k) run back h .zero)
      (.ternary router h (Restart.reg k pol h .zero) (.unary selectCode aux))) := by
  let a := Travel.pair p (contents src labels g aux)
  let h := Packed.input M k a
  let pol := runningPolicy k (launchQueue k) (tickets k run) (updatesAt back)
  let D : Formula (n+1) := .eq (rise (queueAt k (launchQueue k) run back h .zero))
    (.ternary router (rise h) (rise (Restart.reg k pol h .zero)) (.var 0))
  have e := selectInput (Δ := Δ) sel (.unary (Packed.fuel M k) a) p
    (Generate.encode src) labels g aux
  have r : Procedure slot Δ (D.instantiate (.unary selector h)) := by
    simp only [D,Formula.instantiate,Formula.subst,Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero]
    exact queueFirst gt lt k run back h
  have y := Procedure.changeAt gt D e r
  simp only [D,Formula.instantiate,Formula.subst,Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero] at y
  exact y

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
