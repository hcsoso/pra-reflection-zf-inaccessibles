import TimeTravelZF.CertificateSessionOutputBranches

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

namespace TagChoice

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → chooseCommand, tagged → taggedWord, testTag → compareTag
open TreeScan.Travel.Agreement ProofTree
variable {i v x y : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand liftEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt roofTicket roofEq firstTicket firstEq target targetEq finish)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router untouched)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch (nextTag nextEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (waiting)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer renaming issue → serviceIssue

def sendEight (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 8 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary (liftCommand k (serviceIssue k)) i w g)) := by
  refine .chainEq gt (applySwitch (j := 8) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 5) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 6) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 3) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 8) (a := 9) gt (by decide) _ _ i v g x

def replyEight (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 8 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (nextTag 8) i w g)) := by
  refine .chainEq gt (applySwitch (j := 8) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 15) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 5) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 6) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 8) (a := 3) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 8) (a := 9) gt (by decide) _ _ i v g x


def carryEight (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 8 x)
    Procedure slot Δ (.eq (.ternary (nextTag 8) i w g) (taggedWord 9 (Travel.pair v x))) := by
  let w := Travel.pair v (taggedWord 8 x)
  let σ := triple i w g
  have e : ArithmeticRow Δ (.eq (.ternary (nextTag 8) i w g)
      (taggedWord 9 (Travel.pair (fst w) (snd (snd w))))) :=
    .binaryApp .pairCode (.numeral σ 10)
      (.binaryApp .pairCode (.unaryApp .leftCode (.project σ 1))
        (.unaryApp .rightCode (.unaryApp .rightCode (.project σ 1))))
  have z := Procedure.small (slot := slot) gt (ArithmeticRow.refl (Δ := Δ) w)
  exact .chainEq gt (.small gt e) (.binary gt .pairCode (.small gt (.refl _))
    (.binary gt .pairCode (.first lt z) (.second lt (.second lt z))))

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
