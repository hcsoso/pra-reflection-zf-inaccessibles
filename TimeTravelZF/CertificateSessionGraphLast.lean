import TimeTravelZF.CertificateSessionCollectionReturnAt
import TimeTravelZF.CertificateSessionGraphStep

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


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
variable {p labels extra : Term n} {src : Row n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.Symbolic (journal)
variable {base aux : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (supplied)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Redirect renaming outputs → redirectOutputs
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (queued)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming reg → mixedReg, action → mixedAction
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming saved → savedAt, run → runControl
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Control (callState)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (waiting)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → readMode, modeCode → modeProgram, modeEq → modeRead
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
variable {d : Nat}


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket roofEq)
open Travel.Agreement
open Travel.Agreement.ProofTree.Depth.Ledger.Facts (pt)
open Replay Replay.SetReply Replay.SetReply.Ticket

open Inputs Inputs.Archive Inputs.Archive.Links
open Travel.Agreement.Track.Batch (refAt)
variable {raw admission : Program 1}

open Script.Scan Launch.BankSeed.Numerals

def fuelAfterOne (gt : 3 < slot.arity) {x y : Term n}
    (spent : Procedure slot Δ (.eq x (.unary .succ y)))
    (fuel : Procedure slot Δ (Internal.lower x (.numeral 3))) :
    Procedure slot Δ (nonzeroTerm y) := by
  let P : Formula 2 := .imp (.eq (.var 0) (.unary .succ (.var 1)))
    (.imp (Internal.lower (.var 0) (.numeral 3)) (nonzeroTerm (.var 1)))
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have small : Slot.formulaPeak P < 4 := by decide
  have pr : Proof [] P := .impIntro (.impIntro (positiveOf (withinPrev
    (Ordinary.spend (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
  have r : Procedure slot Δ (P.subst σ) := .fixed σ pr (Nat.lt_of_lt_of_le small gt)
  simp only [P,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,
    nonzeroTerm,Formula.neg,Term.subst_zero,numberSubst,Term.subst] at r
  exact (r.impElim spent).impElim fuel

def graphFinal (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (.unary .succ (clock t))
  let i := Term.unary .succ j
  let v := reg D.k D.policy g
  Formula.conj (Inputs.passes (checks D.k D.policy) i g)
    (.conj (secure D.k g (v i))
      (.conj (Internal.lower (Restart.now D.k D.policy g i).grade .one)
        (IndexedPair.result D.k g (v j) (v i) .zero)))

def graphLast (room : GraphRoom D.k slot) (h : Procedure slot Δ (D.graphRecord a table t))
    (tag : Procedure slot Δ (modeAt 8 t)) (order : Procedure slot Δ (D.graphStep a t)) :
    Procedure slot Δ (D.graphFinal a t) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (.unary .succ (clock t))
  let i := Term.unary .succ j
  let v := reg D.k D.policy g
  let σ : Fin 4 → Term n := Fin.cases g (triple (v j) (v i) .zero)
  have mid := h.conjRight.conjRight.conjRight.conjLeft
  have out := mid.conjRight.conjRight.conjRight
  have spent := out.conjRight.conjRight.conjRight.conjRight.conjLeft
  have levels := callbackLevels (D := D) (a := a) (table := table) (t := t)
    room.toCallbackCapacity h.conjLeft tag
  have dom := (levels.conjLeft.impElim tag.conjRight).conjLeft
  have live := fuelAfterOne gt spent dom.conjLeft
  have ready := join gt live (initialLevel gt (.numeral D.k))
  have law := (IndexedPair.instanceAt (Δ := Δ) room.pair σ).impElim ready
  have act := order.conjLeft
  have ok := issueGuard gt (guardRewrite gt act law.conjLeft)
  have passed := Entries.append gt mid.conjLeft ok
  have inv := inductionSafe (Δ := Δ) room.toRoom D.policy (.unary (packedCost D.fuel) a) a i
  have next := inv.impElim passed
  have step := Procedure.chainEq gt (.small gt (stepRegister D.k D.policy g j))
    (.mapThree gt (Batch.Mixed.machine D.k) (.small gt (.refl _)) (.small gt (.refl _)) act)
  have dst := ((law.conjRight.impElim mid.conjRight.conjLeft).impElim next).impElim step
  have grade := Procedure.bound gt (.symm gt dst.conjRight.conjRight.conjLeft)
    (.small gt (.refl _)) mid.conjRight.conjRight.conjLeft
  exact join gt passed (join gt next (join gt grade dst))
end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
