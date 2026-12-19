import TimeTravelZF.BoundaryTIDenial
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Denial
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
open Theory.Compile Theory.Compile.TowerReplay
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Thin
variable {k m n : Nat} {Δ : List (Formula n)} {a p : Term n}

open HistoryInduction (Family nonempty progressive)

def discharge {A B : Formula n} (h : HistoryInduction.Proof (language k) [A] B)
    (arg : Proof Δ A) : HistoryInduction.Proof (language k) Δ B :=
  .mp (HistoryInduction.Proof.embed (.impIntro h) (PRA.Specialize.empty Δ)) (.arithmetic arg)

/-- These are local statements in the arithmetic theory. They must
share the same budget and the same annotation predicate. -/
structure Progress (k m : Nat) (A : Signed.Formula) where
  family : Family (m+1)
  initial : HistoryInduction.Proof (language k) [root k m A] (nonempty (language k) family)
  step : HistoryInduction.Proof (language k) [root k m A] (progressive (language k) family)

def reflect {A : Signed.Formula} (ok : A.arity ≤ m) (run : Progress k m A) :
    HistoryInduction.Proof (language k) [] (Theory.reflection k m A) :=
  HistoryInduction.Proof.close (.allIntro
    (HistoryInduction.reflect (language k) run.family
      (discharge run.initial (start k m A ok)) (discharge run.step (start k m A ok))))

end TimeTravelZF.Inaccessible.Induction.Denial
