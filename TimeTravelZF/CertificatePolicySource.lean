import TimeTravelZF.CertificatePolicyRule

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

def baseLaw (gt : 3 < slot.arity) (M : Model) (k : Nat) (scanner : Program 3) (p z : Term n) :
    Procedure slot Δ (relates ((baseSchema M k scanner).subst (sourceArgs p z))
      (.app (Inputs.Test.code (baseSchema M k scanner)) (sourceArgs p z))) :=
  Arithmetic.Certificate.Parameter.Gates.testLaw (by decide : 6 ≠ 3) gt _ _
    (Inputs.Test.plainOf (baseFree M k scanner))

def packedLaw (gt : 3 < slot.arity) (M : Model) (k : Nat) (scanner : Program 3) (p z : Term n) :
    Procedure slot Δ (relates ((packedSchema M k scanner).subst (sourceArgs p z))
      (.app (Inputs.Test.code (packedSchema M k scanner)) (sourceArgs p z))) :=
  Arithmetic.Certificate.Parameter.Gates.testLaw (by decide : 6 ≠ 3) gt _ _
    (Inputs.Test.plainOf (packedFree M k scanner))

def packSourceRow (room : SeedRoom k slot) (p data : Term n)
    (h : Procedure slot Δ (entryValid (baseInspect M k scanner) p z)) :
    Procedure slot Δ (entryValid (packedInspect M k scanner) (Travel.pair p data) z) := by
  have gt := room.wide
  have old := Procedure.impElim (baseLaw gt M k scanner p z).conjRight
    (.chainEq gt (.small gt (evaluate _ _ _).symmEq) h)
  unfold sourceArgs at old
  rw [baseInst] at old
  refine .chainEq gt (.small gt (evaluate _ _ _))
    (.impElim (packedLaw gt M k scanner (Travel.pair p data) z).conjLeft ?_)
  unfold sourceArgs
  rw [packedInst]
  refine .impElim (.impElim (.small gt (.impIntro (.impIntro
    (shiftRule (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
    (recoverFuel room M p data)) old

def unpackSourceRow (room : SeedRoom k slot) (p data : Term n)
    (h : Procedure slot Δ (entryValid (packedInspect M k scanner) (Travel.pair p data) z)) :
    Procedure slot Δ (entryValid (baseInspect M k scanner) p z) := by
  have gt := room.wide
  have old := Procedure.impElim (packedLaw gt M k scanner (Travel.pair p data) z).conjRight
    (.chainEq gt (.small gt (evaluate _ _ _).symmEq) h)
  unfold sourceArgs at old
  rw [packedInst] at old
  refine .chainEq gt (.small gt (evaluate _ _ _))
    (.impElim (baseLaw gt M k scanner p z).conjLeft ?_)
  unfold sourceArgs
  rw [baseInst]
  refine .impElim (.impElim (.small gt (.impIntro (.impIntro
    (unshiftRule (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
    (recoverFuel room M p data)) old

end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
