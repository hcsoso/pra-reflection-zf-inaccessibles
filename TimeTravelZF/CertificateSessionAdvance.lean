import TimeTravelZF.CertificateSessionCommandState
import TimeTravelZF.CertificateSessionLandLaw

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

open Launch.BankSeed.Numerals
variable {k : Nat} {pol : Program 3} {g idx z : Term n}

def issueGuard (gt : 3 < slot.arity)
    (h : Procedure slot Δ (testAt k pol g idx)) :
    Procedure slot Δ (Inputs.ok (checks k pol) idx g) := by
  let F : Formula 2 := testAt k pol (.var 1) (.var 0)
  have free : QuantifierFree F := by
    repeat first | apply QuantifierFree.imp | apply QuantifierFree.conj |
      apply QuantifierFree.eq | apply QuantifierFree.falsum
  have p := (Arithmetic.Certificate.Parameter.Gates.reflect (Δ := Δ) gt
    (History.args idx g) F (Inputs.Test.plainOf free)).conjLeft
  simp only [F,testAt,guardSub,instruction,reg,fst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst] at p
  exact p.impElim h

def guardRewrite (gt : 3 < slot.arity)
    (act : Procedure slot Δ (.eq (instruction k pol g idx) z))
    (ok : Procedure slot Δ (Batch.Mixed.guard k (fst g) (reg k pol g idx) z)) :
    Procedure slot Δ (testAt k pol g idx) := by
  let P := Batch.Mixed.guard k (rise (fst g)) (rise (reg k pol g idx)) (.var 0)
  have h : Procedure slot Δ (P.instantiate z) := by
    simp only [P,Formula.instantiate,guardSub,dropRise,Term.subst,Fin.cases_zero]
    exact ok
  have w := Procedure.changeAt gt P (.symm gt act) h
  simp only [P,Formula.instantiate,guardSub,dropRise,Term.subst,Fin.cases_zero] at w
  exact w

def nextRow (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let i := clock t
  let s := reg D.k D.policy g (.unary .succ i)
  Formula.conj (Inputs.passes (checks D.k D.policy) (.unary .succ i) g)
    (.conj (secure D.k g s) (Landing.landedAt D.k g (reg D.k D.policy g i) s t))

def travelStep (room : Room D.k slot)
    (bound : Slot.formulaPeak (Landing.law D.k Term.var) < slot.arity)
    (h : Procedure slot Δ (D.commandState a table t)) :
    Procedure slot Δ (D.nextRow a t) := by
  let g := packed D.fuel D.k a
  let i := clock t
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let σ : Fin 5 → Term n := Fin.cases g (Fin.cases v (triple s table t))
  have gt := room.wide
  have src : Procedure slot Δ (Landing.source D.k g v table t) :=
    join gt h.conjLeft.conjLeft.conjLeft.conjRight.conjLeft
      (join gt h.conjLeft.conjRight.conjRight.conjRight.conjLeft h.conjLeft.conjRight.conjRight.conjLeft)
  have rule := (Landing.instanceAt (Δ := Δ) bound σ).impElim src
  have act := h.conjRight.conjLeft
  have ok := issueGuard gt (guardRewrite gt act rule.conjLeft)
  have passed := Entries.append gt h.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft ok
  have inv := inductionSafe (Δ := Δ) room D.policy (.unary (packedCost D.fuel) a) a (.unary .succ i)
  have step := Procedure.chainEq gt (.small gt (stepRegister D.k D.policy g i))
    (.mapThree gt (Batch.Mixed.machine D.k) (.small gt (.refl _)) (.small gt (.refl _)) act)
  exact join gt passed (join gt (inv.impElim passed) (rule.conjRight.impElim step))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
