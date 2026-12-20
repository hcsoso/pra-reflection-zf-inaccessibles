import TimeTravelZF.CertificatePolicyQueue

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → branchWord
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → packedSite
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (emitCode updateCode)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open Frozen (loaded startBranch initialWord stored)
variable {p t pc x log labels tape w₀ shelf ctx xs cs : Term n}
variable {src : Row n} {M : Model} {rest fallback scanner : Program 3}

def startingRows (M : Model) (k : Nat) (rest fallback scanner : Program 3)
    (p : Term n) (src : Row n) (t pc x log labels tape w₀ shelf ctx xs cs : Term n) :=
  let run := runAt k (emitCode M k rest)
  let back := replyAt k (updateCode M k fallback)
  let aux := branchWord pc x w₀ ctx xs cs log shelf
  let a := Travel.pair p (contents src labels log aux)
  let pol := runningPolicy k (launchQueue k) (tickets k run) (updatesAt back)
  Formula.conj (loaded M k (launchQueue k) run back scanner a t log labels tape w₀ shelf ctx xs cs)
    (packedSite M k scanner a t pc x w₀ ctx (Restart.now k pol (Packed.input M k a) .zero))

structure SeedRoom (k : Nat) (slot : Slot 2) : Prop extends Room k slot where
  fields : Slot.formulaPeak Procedure.fieldSchema < slot.arity
  selector : Slot.formulaPeak (selectSchema k) < slot.arity

def install (room : SeedRoom k slot)
    (h : Procedure slot Δ (startingRows M k rest fallback scanner p src t pc x log
      labels tape w₀ shelf ctx xs cs)) :
    Procedure slot Δ (startBranch M k rest fallback scanner p src t pc x log
      labels tape w₀ shelf ctx xs cs) := by
  let run := runAt k (emitCode M k rest)
  let back := replyAt k (updateCode M k fallback)
  let aux := branchWord pc x w₀ ctx xs cs log shelf
  have e := queue (Δ := Δ) room.wide room.fields room.selector M run back p src labels log aux
  have start := h.conjLeft
  exact join room.wide start.conjLeft (join room.wide start.conjRight.conjRight
    (join room.wide h.conjRight e))

def package (room : SeedRoom k slot)
    (ready : Procedure slot Δ (Restart.available k (History.header (M.input k p)) src labels))
    (saved : Procedure slot Δ (stored M k scanner p log))
    (h : Procedure slot Δ (startingRows M k rest fallback scanner p src t pc x log
      labels tape w₀ shelf ctx xs cs)) :
    Procedure slot Δ (Frozen.opened M k rest fallback scanner p src labels log
      (branchWord pc x w₀ ctx xs cs log shelf) t
      (initialWord pc x log labels tape w₀ shelf ctx xs cs)) := by
  have branch := install room h
  exact join room.wide ready (join room.wide saved
    (Slot.put slot M (i := .zero) (pc := pc) (x := x) (log := log) (labels := labels)
      (tape := tape) (w₀ := w₀) (shelf := shelf) (ctx := ctx) (xs := xs) (cs := cs)
      room.wide room.fields (.small room.wide (.refl _)) branch))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
