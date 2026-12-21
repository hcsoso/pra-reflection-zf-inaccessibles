import TimeTravelZF.CertificateSessionSetExit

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

open Cross.Vault.Outer.SetBirth.Loaded.Permit.SetExit renaming feed → exitFeed, code → exitWord, law → exitLaw, applyAt → instantiateSetExit, route → exitRoute
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Shared renaming callback → setCallback, flag → setFlag

def callbackAt (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (exitLaw k Term.var) < slot.arity)
    (rest : Program 3) (i v g x : Term n) :
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i
      (Travel.pair v (taggedWord 13 x)) g) (exitRoute k v g (exitWord v x) (setFlag (exitWord v x)))) := by
  let σ := triple i (Travel.pair v (taggedWord 13 x)) g
  let args : Fin 4 → Term n := Fin.cases i (triple v g x)
  have h := instantiateSetExit (Δ := Δ) bound args
  have app : ArithmeticRow Δ (.eq (.ternary (finish (replyAt k rest)) i
      (Travel.pair v (taggedWord 13 x)) g)
      (.ternary (replyAt k rest) i (.app exitFeed σ) g)) :=
    .ternaryApp (replyAt k rest) (.project σ 0) (.refl _) (.project σ 2)
  have eq := Procedure.chainEq gt (reply13 (Δ := Δ) gt k rest i v g x)
    (.chainEq gt (.small gt app)
      (.mapThree gt (replyAt k rest) (.small gt (.refl _)) h.conjLeft (.small gt (.refl _))))
  exact .chainEq gt eq (.chainEq gt
    (applySwitch (j := 14) (a := 15) gt (by decide) (setCallback k) _ i v g (Travel.pair v x))
    h.conjRight)

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded