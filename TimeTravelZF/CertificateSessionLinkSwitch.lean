import TimeTravelZF.CertificateSessionRouteLink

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

def send10 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 10 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary firstTicket i w g)) := by
  exact applySwitch (j := 10) (a := 11) gt (by decide) _ _ i v g x

def reply10 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 10 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (nextTag 10) i w g)) := by
  exact applySwitch (j := 10) (a := 11) gt (by decide) _ _ i v g x

def send11 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 11 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary roofTicket i w g)) := by
  refine .chainEq gt (applySwitch (j := 11) (a := 11) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 11) (a := 12) gt (by decide) _ _ i v g x

def reply11 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 11 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (nextTag 11) i w g)) := by
  refine .chainEq gt (applySwitch (j := 11) (a := 11) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 11) (a := 12) gt (by decide) _ _ i v g x

def send12 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 12 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary roofTicket i w g)) := by
  refine .chainEq gt (applySwitch (j := 12) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 12) (a := 12) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 12) (a := 13) gt (by decide) _ _ i v g x

def reply12 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 12 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (nextTag 12) i w g)) := by
  refine .chainEq gt (applySwitch (j := 12) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 12) (a := 12) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 12) (a := 13) gt (by decide) _ _ i v g x

def send13 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 13 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary (liftCommand k target) i w g)) := by
  refine .chainEq gt (applySwitch (j := 13) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 13) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 13) (a := 13) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 13) (a := 14) gt (by decide) _ _ i v g x

def reply13 (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 13 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (finish (replyAt k rest)) i w g)) := by
  refine .chainEq gt (applySwitch (j := 13) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 13) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 13) (a := 13) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 13) (a := 14) gt (by decide) _ _ i v g x

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded