import TimeTravelZF.CertificateMoveArchive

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
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}


open Inputs Inputs.Archive Inputs.Archive.Links
open TreeScan.Travel.Agreement ProofTree.Depth
open Track.Batch (noteAt refAt)
open Mode.Screen
open Frozen (late signs)
open Script.Scan
open Answers
open History (numberSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable {p base prev z : Term n} {raw adm : Program 1}

open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {k : Nat} {g : Term n}

theorem searchSmall : Slot.formulaPeak searchSchema < 4 := by decide

def pullResult (room : SeedRoom D.k slot)
    (site : D.site = Mode.Screen.site D.k raw adm) (p base a table t prev : Term n)
    (h : Procedure slot Δ (D.certified p base a table t prev)) :
    Procedure slot Δ (returnsTo (Mode.Screen.ordinary D.k raw) base (fst (papers t))) := by
  have restored := h.conjLeft.conjLeft.conjLeft.conjRight.conjRight.conjLeft.conjRight
  have sites := restored.conjRight
  rw [site] at sites
  exact ((pullLog room (Nat.lt_of_lt_of_le searchSmall room.wide) raw adm base
    (fst (papers t))).impElim restored.conjLeft).impElim sites

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded