import TimeTravelZF.CertificateSessionChoose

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt

def skip {a : Nat} (gt : 3 < slot.arity) (ne : 3 ≠ a)
    (short : Slot.formulaPeak (schema 2 a) < 4)
    (yes no : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 2 x)
    Procedure slot Δ (.eq (.ternary (chooseCommand a yes no) i w g) (.ternary no i w g)) := by
  have h := applySwitch (Δ := Δ) gt short yes no i v g x
  change 2+1 ≠ a at ne
  simp only [ne, ↓reduceIte] at h
  exact h

def hit (gt : 3 < slot.arity) (yes no : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 2 x)
    Procedure slot Δ (.eq (.ternary (chooseCommand 3 yes no) i w g) (.ternary yes i w g)) := by
  exact applySwitch (j := 2) (a := 3) gt (by decide) yes no i v g x

def issue (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 2 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary (liftCommand k (Carrier.issue true k)) i w g)) := by
  refine .chainEq gt (skip (a := 11) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 12) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 13) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 14) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 8) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 5) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 6) gt (by decide) (by decide) _ _ i v g x) ?_
  exact hit gt _ _ i v g x

def receive (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 2 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (Returning.resumeCode k) i w g)) := by
  refine .chainEq gt (skip (a := 11) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 12) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 13) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 14) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 15) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 8) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 5) gt (by decide) (by decide) _ _ i v g x) ?_
  refine .chainEq gt (skip (a := 6) gt (by decide) (by decide) _ _ i v g x) ?_
  exact hit gt _ _ i v g x

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
