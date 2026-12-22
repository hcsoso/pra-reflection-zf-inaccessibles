import TimeTravelZF.CertificateSessionHistoryStartService

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option pp.maxSteps 120

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

/-- The raw branch word carries field 4. The second half of a regular
    startup carries field 17. These are separate from an offer at field 10. -/
def passTag {a : Nat} (gt : 3 < slot.arity) (ne : d+1 ≠ a)
    (short : Slot.formulaPeak (TagChoice.schema d a) < 4)
    (yes no : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord d x)
    Procedure slot Δ (.eq (.ternary (selectTag a yes no) i w g) (.ternary no i w g)) := by
  have h := TagChoice.applySwitch (Δ := Δ) gt short yes no i v g x
  simp only [ne, ↓reduceIte] at h
  exact h

def sendTail (gt : 3 < slot.arity) (tag : d = 3 ∨ d = 16)
    (k : Nat) (P r : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord d x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k (controllerSend k P r))) i w g) (.ternary r i w g)) := by
  refine .chainEq gt (passTag (d := d) (a := 11) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 12) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 13) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 14) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 8) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 5) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 6) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 3) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 9) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 10) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 20) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 19) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  exact passTag (d := d) (a := 16) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x

def replyTail (gt : 3 < slot.arity) (tag : d = 3 ∨ d = 16)
    (k : Nat) (P r : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord d x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k (controllerReply k P r))) i w g) (.ternary r i w g)) := by
  refine .chainEq gt (passTag (d := d) (a := 11) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 12) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 13) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 14) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 15) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 8) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 5) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 6) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 3) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 9) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 10) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 20) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  refine .chainEq gt (passTag (d := d) (a := 19) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x) ?_
  exact passTag (d := d) (a := 16) gt (by omega) (by rcases tag with rfl|rfl <;> decide) _ _ i v g x


end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
