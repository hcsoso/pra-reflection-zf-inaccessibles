import TimeTravelZF.CertificateSessionGraphReserveLaw
import TimeTravelZF.CertificateSessionGraphReservePayment
import TimeTravelZF.CertificateSessionPermitChallengeRead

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open Script.Scan
variable {r : Term n}
open Travel.Agreement.Track.Batch (refAt)

set_option pp.maxSteps 340
structure GraphReserveRoom (k : Nat) (slot : Slot 2) extends CallbackCapacity k slot where
  geo : Geometry.Fits k slot
  payment : Slot.formulaPeak (GraphPayment.law k Term.var) < slot.arity
  witness : Slot.formulaPeak (GraphWitness.law k Term.var) < slot.arity
  first : Slot.formulaPeak (GraphReserve.firstLaw k Term.var) < slot.arity
  finish : Slot.formulaPeak (GraphReserve.finalLaw k Term.var) < slot.arity

def graphPaymentAt (room : GraphReserveRoom D.k slot)
    (h : Procedure slot Δ (D.waitingState a table t))
    (tag : Procedure slot Δ (modeAt 8 t)) :
    let g := packed D.fuel D.k a
    let s := reg D.k D.policy g (.unary .succ (clock t))
    Procedure slot Δ (GraphPayment.report D.k g s (callKey t)) := by
  let g := packed D.fuel D.k a
  let i := clock t
  let v := reg D.k D.policy g
  let σ : Fin 5 → Term n := Fin.cases g (Fin.cases (v i)
    (triple (v (.unary .succ i)) table t))
  have inst : Procedure slot Δ ((GraphPayment.law D.k Term.var).subst σ) :=
    .fixed σ (GraphPayment.proof D.k) room.payment
  rw [GraphPayment.lawSub] at inst
  have active := h.conjLeft.conjLeft
  have old := collectBefore (D := D) (a := a) (table := table) (t := t) room.toSeedRoom active
  have audit := old.conjLeft.conjRight.conjLeft.conjRight
  have deny := active.conjRight.conjRight.conjRight.conjLeft
  have step := h.conjLeft.conjRight.conjLeft.conjRight
  exact ((((inst.impElim old.conjRight).impElim audit).impElim deny).impElim step).impElim tag.conjLeft


private def allocatedAndPin (room : GraphReserveRoom D.k slot)
    (h : Procedure slot Δ (D.graphRecord a table t))
    (tag : Procedure slot Δ (modeAt 8 t)) :
    let g := packed D.fuel D.k a
    let N := (History.header g).budget
    let i := Term.unary .succ (clock t)
    let j := Term.unary .succ i
    let v := reg D.k D.policy g
    let w := ProofTree.Context.resume (note (callKey t))
    let x := TreeScan.lhs (valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t))
    Procedure slot Δ (.conj (GraphReserve.allocated D.k N (v i) (v j) w x)
      (.eq (History.Generate.Command.pointer (Restart.now D.k D.policy g j).board) .zero)) := by
  let g := packed D.fuel D.k a
  let N := (History.header g).budget
  let i := Term.unary .succ (clock t)
  let j := Term.unary .succ i
  let v := reg D.k D.policy g
  let w := ProofTree.Context.resume (note (callKey t))
  let x := TreeScan.lhs (valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t))
  let cost := Term.unary (packedCost D.fuel) a
  have state := h.conjLeft
  have approval := h.conjRight.conjLeft
  have move := h.conjRight.conjRight.conjRight.conjLeft
  have step := move.conjRight.conjRight.conjRight
  have levels := callbackLevels (D := D) (a := a) (table := table) (t := t)
    room.toCallbackCapacity state tag
  have dom := (levels.conjLeft.impElim tag.conjRight).conjLeft
  have paid := (graphPaymentAt (D := D) (a := a) (table := table) (t := t)
    room state tag).impElim tag.conjRight
  have saved := reloadedItems (D := D) (a := a) (table := table) (t := t)
    room.wide state.conjRight.conjRight
  let τ : Fin 4 → Term n := Fin.cases g (triple (v i) table t)
  have read : Procedure slot Δ ((GraphWitness.law D.k Term.var).subst τ) :=
    .fixed τ (GraphWitness.proof D.k) room.witness
  rw [GraphWitness.lawSub] at read
  have live := ((read.impElim saved).impElim approval.conjRight.conjRight).impElim paid.conjRight
  have old := (Geometry.inductionGeometry (Δ := Δ) room.geo D.policy cost a i).impElim
    state.conjLeft.conjRight.conjLeft.conjLeft
  have mid := (Geometry.inductionGeometry (Δ := Δ) room.geo D.policy cost a j).impElim move.conjLeft
  let σ : Fin 5 → Term n := Fin.cases g (Fin.cases (v i) (triple (v j) w x))
  have fixed : Procedure slot Δ ((GraphReserve.firstLaw D.k Term.var).subst σ) :=
    .fixed σ (GraphReserve.firstProof D.k) room.first
  rw [GraphReserve.firstSub] at fixed
  have beginStep := ((fixed.impElim dom).impElim live).impElim step
  have pin := step.conjRight.conjRight.conjRight.conjRight.conjRight
  exact join room.wide ((beginStep.impElim old).impElim mid)
    (.chainEq room.wide pin paid.conjLeft)

/-- The first indexed pair places the witness and its edge on the middle board. -/
def graphAllocated (room : GraphReserveRoom D.k slot)
    (h : Procedure slot Δ (D.graphRecord a table t))
    (tag : Procedure slot Δ (modeAt 8 t)) :
    let g := packed D.fuel D.k a
    let N := (History.header g).budget
    let i := Term.unary .succ (clock t)
    let j := Term.unary .succ i
    let v := reg D.k D.policy g
    let w := ProofTree.Context.resume (note (callKey t))
    let x := TreeScan.lhs (valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t))
    Procedure slot Δ (GraphReserve.allocated D.k N (v i) (v j) w x) :=
  (allocatedAndPin (D := D) (a := a) (table := table) (t := t) room h tag).conjLeft

/-- The second indexed pair preserves the reserve needed for the counter request. -/
def graphFactsAt (room : GraphReserveRoom D.k slot)
    (h : Procedure slot Δ (D.graphRecord a table t))
    (last : Procedure slot Δ (D.graphFinal a t))
    (tag : Procedure slot Δ (modeAt 8 t)) :
    Procedure slot Δ (D.graphFacts a table t) := by
  let g := packed D.fuel D.k a
  let N := (History.header g).budget
  let i := Term.unary .succ (clock t)
  let j := Term.unary .succ i
  let v := reg D.k D.policy g
  let w := ProofTree.Context.resume (note (callKey t))
  let x := TreeScan.lhs (valueAt D.k N (branchArgument t) (branchProofs t) (branchFormula t))
  let cost := Term.unary (packedCost D.fuel) a
  let l := Term.unary .succ j
  let σ : Fin 6 → Term n := Fin.cases g (Fin.cases (v i) (Fin.cases (v j) (triple (v l) w x)))
  have fixed : Procedure slot Δ ((GraphReserve.finalLaw D.k Term.var).subst σ) :=
    .fixed σ (GraphReserve.finalProof D.k) room.finish
  rw [GraphReserve.finalSub] at fixed
  have prev := allocatedAndPin (D := D) (a := a) (table := table) (t := t) room h tag
  have geo := (Geometry.inductionGeometry (Δ := Δ) room.geo D.policy cost a l).impElim last.conjLeft
  have link := (fixed.impElim last.conjRight.conjRight.conjRight).impElim geo
  exact (link.impElim prev.conjRight).impElim prev.conjLeft

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
