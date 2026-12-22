import TimeTravelZF.CertificateSessionRegularStep
import TimeTravelZF.CertificateSessionRegularCargoItems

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


open Launch.BankSeed.Numerals



open TagChoice (pairOrder)




open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry

structure RegularRunRoom (k : Nat) (slot : Slot 2) : Prop extends RegularResetRoom k slot where
  issue : Slot.formulaPeak (regularSchema k) < slot.arity
  output : Slot.formulaPeak (refillSchema k) < slot.arity
  pair : Slot.formulaPeak (IndexedPair.law k Term.var) < slot.arity
  tags : Slot.formulaPeak (TagRun.originalLaw k Term.var) < slot.arity
  labelsPair : Slot.formulaPeak (TagRun.indexedDouble k Term.var) < slot.arity

def regularMove (D : Session) (a table t : Term n) :=
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g
  D.moved a t (RegularMatch.refreshed D.k g (v i) (v (.unary .succ i)) table t)

/-- Both the graph and regular returns finish by drawing a pair at zero.
    For regularity, the reset supplies the fuel for this pair. -/
def regularLast (room : RegularRunRoom D.k slot)
    (mid : Procedure slot Δ (D.regularMove a table t))
    (order : Procedure slot Δ (D.regularStep a t)) :
    Procedure slot Δ (D.graphFinal a t) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (.unary .succ (clock t))
  let i := Term.unary .succ j
  let v := reg D.k D.policy g
  let σ : Fin 4 → Term n := Fin.cases g (triple (v j) (v i) .zero)
  have ready := mid.conjRight.conjRight.conjRight.conjRight.conjLeft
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

def regularLabels (room : RegularRunRoom D.k slot)
    (state : Procedure slot Δ (D.waitingState a table t))
    (act : Procedure slot Δ (D.offerInstruction a t (regularOrder D.k (packed D.fuel D.k a) t)))
    (mid : Procedure slot Δ (D.regularMove a table t))
    (cmd : Procedure slot Δ (D.regularStep a t))
    (last : Procedure slot Δ (D.graphFinal a t)) :
    Procedure slot Δ (D.paddedAt a (.unary .succ (.unary .succ (clock t))) (snd (papers t))) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let i := Term.unary .succ j
  let labels := snd (papers t)
  let emit := tickets D.k (runAt D.k D.send)
  let decide := updatesAt (replyAt D.k D.reply)
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let z := instruction D.k D.policy g i
  let l := tagTape D.k D.init emit decide g i
  let pick := TagRun.picked D.k D.init emit decide g i
  let σ : Fin 8 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases z (Fin.cases l (triple pick labels .zero)))))
  have page := mid.conjRight.conjRight.conjRight.conjLeft.conjLeft
  have sync := state.conjRight.conjLeft
  unfold offerInstruction regularOrder IndexedReset.order at act
  have same := TagRun.stayOriginal (init := D.init) (emit := emit) (decide := decide)
    (g := g) (idx := j) gt room.tags act page
  have labelsEq := Procedure.chainEq gt same sync.conjLeft
  have sizeEq := Procedure.chainEq gt sync.conjRight (.symm gt (.unary gt Lists.size page))
  have rule := (TagRun.indexedDoubleAt (Δ := Δ) room.labelsPair σ).impElim cmd.conjLeft
  have step := last.conjRight.conjRight.conjRight
  have result := ((rule.impElim step.conjLeft).impElim labelsEq).impElim sizeEq
  exact join gt (.chainEq gt (.small gt (TagRun.advanceTags D.k D.init emit decide g i))
    result.conjLeft) result.conjRight
end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
