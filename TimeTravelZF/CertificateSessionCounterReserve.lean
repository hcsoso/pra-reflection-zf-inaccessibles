import TimeTravelZF.CertificateSessionCallbackRecord
import TimeTravelZF.CertificateSessionPriceFloorPaid

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Travel.Agreement
open Replay Replay.SetReply Replay.SetReply.Ticket

/-- The root adds three units to the packed cost, independently of the channel. -/
def counterBudget (gt : 3 < slot.arity) (D : Session) (a : Term n) :
    Procedure slot Δ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ .one)) := by
  let c := Term.unary (packedCost D.fuel) a
  let P : Formula 1 := Internal.lower (Launch.limit (.var 0)) (.unary .succ .one)
  let σ : Fin 1 → Term n := Fin.cases c Fin.elim0
  have small : Slot.formulaPeak P < 4 := by decide
  have pr : Proof [] P := incBound (incBound (withinOf (zeroAdd _)))
  have r : Procedure slot Δ (P.subst σ) := .fixed σ pr (Nat.lt_of_lt_of_le small gt)
  simp only [P,Internal.lower,Launch.limit,Launch.amount,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst] at r
  exact .bound gt (.symm gt (PriceFloor.readBudget gt D.k c a)) (.small gt (.refl _)) r

def counterReserve (room : CallbackCapacity D.k slot)
    (h : Procedure slot Δ (D.counterRecord a table t))
    (tag : Procedure slot Δ (modeAt 9 t)) :
    let N := (History.header (packed D.fuel D.k a)).budget
    let w := ProofTree.Context.resume (note (callKey t))
    Procedure slot Δ (.conj (Collect.reserve D.k N (D.branchRow a t).board w)
      (Internal.lower N (.unary .succ .one))) := by
  have rule := callbackLevels (D := D) (a := a) (table := table) (t := t) room h.conjLeft tag
  exact join room.wide (rule.conjRight.impElim tag.conjRight).conjLeft
    (counterBudget room.wide D a)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
