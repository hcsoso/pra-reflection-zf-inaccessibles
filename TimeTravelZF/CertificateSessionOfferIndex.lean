import TimeTravelZF.CertificateSessionOfferSwitch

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


/-- Read a bounded table of programs. Only the index is decremented.
    The selected action receives the original three arguments. -/
def lookup : Nat → (Nat → Program 3) → Program 3 → Program 3
  | 0, f, _ => f 0
  | m+1, f, index => Program.ifZero.apply₃ index (f 0)
      (lookup m (fun d => f (d+1)) (Program.pred.apply₁ index))

def lookupEq (gt : 3 < slot.arity) (σ : Fin 3 → Term n)
    (m d : Nat) (f : Nat → Program 3) (index : Program 3)
    (le : d ≤ m) (h : Procedure slot Δ (.eq (.app index σ) (.numeral d))) :
    Procedure slot Δ (.eq (.app (lookup m f index) σ) (.app (f d) σ)) := by
  induction m generalizing f d index with
  | zero =>
    have e := Nat.eq_zero_of_le_zero le
    subst d
    exact .small gt (.refl _)
  | succ m ih =>
    let next := Program.pred.apply₁ index
    let tail := lookup m (fun j => f (j+1)) next
    let p := Term.app index σ
    let y := Term.app (f 0) σ
    let z := Term.app tail σ
    have eq : ArithmeticRow Δ (.eq (.app (lookup (m+1) f index) σ) (.ternary .ifZero p y z)) :=
      .ternaryApp .ifZero (.refl p) (.refl y) (.refl z)
    refine .chainEq gt (.small gt eq)
      (.chainEq gt (.mapThree gt .ifZero h (.small gt (.refl _)) (.small gt (.refl _))) ?_)
    cases d with
    | zero =>
      exact .small gt ⟨zeroBranch _ _,fun b _ => (Slot.safeTrans b _ _).mpr ⟨trivial,trivial⟩⟩
    | succ j =>
      have e : ArithmeticRow Δ (.eq (.app next σ) (.unary .pred p)) :=
        .unaryApp .pred (.refl p)
      have pred : Procedure slot Δ (.eq (.app next σ) (.numeral j)) :=
        .chainEq gt (.small gt e) (.chainEq gt (.unary gt .pred h)
          (.small gt ⟨predSucc _,fun b _ => (Slot.safeTrans b _ _).mpr ⟨trivial,trivial⟩⟩))
      have cut : ArithmeticRow Δ (.eq (.ternary .ifZero (.numeral (j+1)) y z) z) :=
        ⟨succBranch _ _ _,fun b _ => (Slot.safeTrans b _ _).mpr ⟨trivial,trivial⟩⟩
      exact .chainEq gt (.small gt cut)
        (ih j (fun i => f (i+1)) next (Nat.le_of_succ_le_succ le) pred)

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
