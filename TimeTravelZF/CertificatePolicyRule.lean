import TimeTravelZF.CertificatePolicySourceEval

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

variable {f l : Term n}
def boundEq {x y a b : Term n} (eq : ArithmeticRow Δ (.eq x y)) (t : ArithmeticRow Δ (.eq a b))
    (h : ArithmeticRow Δ (Internal.lower x a)) : ArithmeticRow Δ (Internal.lower y b) :=
  (ArithmeticRow.binary .add t (.binary .sub eq t)).symmEq.eqTrans (h.eqTrans eq)

def shiftRule {h j₀ y₀ ctx : Term n}
    (eq : ArithmeticRow Δ (.eq (.unary (Inaccessible.Induction.Transfer.Funded.Packed.fuel M k) h) (.unary (M.fuel k) p)))
    (old : ArithmeticRow Δ (baseRule M k scanner p j₀ f l y₀ ctx)) :
    ArithmeticRow Δ (packedRule M k scanner h j₀ f l y₀ ctx) := by
  refine .impIntro ?_
  have a := ArithmeticRow.impElim (ArithmeticRow.under (nonzeroTerm l) old) (.logical (.premise .zero))
  have b := ArithmeticRow.conjRight a
  have c := ArithmeticRow.conjRight b
  exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft b)
    (.conjIntro (boundEq (ArithmeticRow.under _ eq.symmEq) (.refl _) (.conjLeft c)) (.conjRight c)))

def unshiftRule {h j₀ y₀ ctx : Term n}
    (eq : ArithmeticRow Δ (.eq (.unary (Inaccessible.Induction.Transfer.Funded.Packed.fuel M k) h) (.unary (M.fuel k) p)))
    (old : ArithmeticRow Δ (packedRule M k scanner h j₀ f l y₀ ctx)) :
    ArithmeticRow Δ (baseRule M k scanner p j₀ f l y₀ ctx) := by
  refine .impIntro ?_
  have a := ArithmeticRow.impElim (ArithmeticRow.under (nonzeroTerm l) old) (.logical (.premise .zero))
  have b := ArithmeticRow.conjRight a
  have c := ArithmeticRow.conjRight b
  exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft b)
    (.conjIntro (boundEq (ArithmeticRow.under _ eq) (.refl _) (.conjLeft c)) (.conjRight c)))


end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
