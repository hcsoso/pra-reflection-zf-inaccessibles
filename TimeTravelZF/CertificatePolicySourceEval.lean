import TimeTravelZF.CertificatePolicyEvaluation

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Entries
open Inputs.Archive.Entries renaming valid → entryValid, step → entryStep, allAt → every
open Arithmetic.Certificate.Parameter.Gates (choose branchCheck tests)
variable {q r₀ t : Program 2} {x y i : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming free → packedFree, inst → packedInst, holds → packedHolds, rule → packedRule, schema → packedSchema, inspect → packedInspect
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming free → baseFree, inst → baseInst, holds → baseHolds, rule → baseRule, schema → baseSchema, inspect → baseInspect
open Frozen (sourceArgs)
variable {p : Term n}
def evaluate (P : Formula 6) (p z : Term n) :
    ArithmeticRow Δ (.eq (.binary (.comp (Inputs.Test.code P) (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.fields)) z p)
      (.app (Inputs.Test.code P) (sourceArgs p z))) := by
  let σ := TreeScan.Travel.Agreement.ProofTree.Path.binaryArgs z p
  have input : ArithmeticRow Δ (.eq (.app (.proj 0) σ) z) := .project σ 0
  have rest := ArithmeticRow.unaryApp .rightCode input
  have row := ArithmeticRow.unaryApp .rightCode rest
  have site := ArithmeticRow.unaryApp .leftCode row
  have body := ArithmeticRow.unaryApp .rightCode (ArithmeticRow.unaryApp .rightCode (ArithmeticRow.unaryApp .rightCode site))
  have ent := ArithmeticRow.unaryApp .leftCode (ArithmeticRow.unaryApp .rightCode row)
  let fs := TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.fields
  refine ArithmeticRow.arguments (by decide : 2 ≠ 3) σ fs ?_
  exact ArithmeticRow.consEq (.project σ 1) (ArithmeticRow.consEq (ArithmeticRow.unaryApp .leftCode site)
    (ArithmeticRow.consEq (ArithmeticRow.unaryApp .leftCode rest) (ArithmeticRow.consEq (ArithmeticRow.unaryApp .leftCode body) (ArithmeticRow.consEq (ArithmeticRow.unaryApp .rightCode body)
    (ArithmeticRow.consEq (ArithmeticRow.unaryApp .leftCode (ArithmeticRow.unaryApp .rightCode ent)) (fun j => Fin.elim0 j))))))


end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
