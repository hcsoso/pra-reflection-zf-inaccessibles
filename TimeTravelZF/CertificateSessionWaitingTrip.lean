import TimeTravelZF.CertificateSessionWaitingSwitch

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


def unpackEight (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (i v g x y : Term n) :
    Procedure slot Δ (.eq (.ternary (serviceIssue k) i (Travel.pair v (waiting x y)) g)
      (.ternary (Carrier.issue true k) i (Travel.pair v x) g)) := by
  let w := Travel.pair v (waiting x y)
  let σ := triple i w g
  have e : ArithmeticRow Δ (.eq (.ternary (serviceIssue k) i w g)
      (.ternary (Carrier.issue true k) i (Travel.pair (fst w) (fst (snd (snd w)))) g)) :=
    .ternaryApp (Carrier.issue true k) (.project σ 0)
      (.binaryApp .pairCode (.unaryApp .leftCode (.project σ 1))
        (.unaryApp .leftCode (.unaryApp .rightCode (.unaryApp .rightCode (.project σ 1)))))
      (.project σ 2)
  have z := Procedure.small (slot := slot) gt (ArithmeticRow.refl (Δ := Δ) w)
  exact .chainEq gt (.small gt e) (.mapThree gt _ (.small gt (.refl _))
    (.binary gt .pairCode (.first lt z) (.first lt (.second lt (.second lt z))))
    (.small gt (.refl _)))

def lifted (k : Nat) (r : Program 3) (i w g : Term n) :
    ArithmeticRow Δ (.eq (.ternary (liftCommand k r) i w g)
      (Batch.Mixed.original (.binary (Command.expandCode k) (fst w) (.ternary r i w g)))) := by
  let σ := triple i w g
  have z : ArithmeticRow Δ (.eq (.app (.zero 3) σ) .zero) :=
    ⟨.equation (.zero σ),fun _ _ => trivial⟩
  exact .binaryApp .pairCode z (.binaryApp .pairCode z
    (.binaryApp (Command.expandCode k) (.unaryApp .leftCode (.project σ 1)) (.refl _)))

/-- Both tags ask for the same trip. The waiting tag also records
    the caller for the reply, but that field has no effect on the trip. -/
def sameTravel (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (i v g x y : Term n) :
    Procedure slot Δ (.eq (.ternary (liftCommand k (serviceIssue k)) i (Travel.pair v (waiting x y)) g)
      (.ternary (liftCommand k (Carrier.issue true k)) i (Travel.pair v x) g)) := by
  refine .chainEq gt (.small gt (lifted k _ _ _ _))
    (.chainEq gt ?_ (.symm gt (.small gt (lifted k _ _ _ _))))
  have reg : Procedure slot Δ (.eq (fst (Travel.pair v (waiting x y))) (fst (Travel.pair v x))) :=
    .chainEq gt (.first lt (.small gt (.refl _))) (.symm gt (.first lt (.small gt (.refl _))))
  exact .binary gt .pairCode (.small gt (.refl _)) (.binary gt .pairCode (.small gt (.refl _))
    (.binary gt (Command.expandCode k) reg (unpackEight gt lt k i v g x y)))

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
