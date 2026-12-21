import TimeTravelZF.CertificateSessionSetAnchor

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

namespace InsertStep
open Deduction Deduction.Permanent Deduction.Permanent.Merge
open History History.Generate History.Generate.Command Launch Launch.BankSeed Launch.BankSeed.Numerals
open Batch Batch.Mixed
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand liftEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open Nested.Shelf (selectedKey note levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open Travel.Inputs (Annotation.origin)
open Stopping Script.Scan TreeScan.Travel.Grid
variable {k : Nat} {g s q x y r : Term n}





def law (k : Nat) (σ : Fin 4 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let x := σ 3
  let cmd := Batch.Mixed.requestInsert x
  Formula.imp (History.Insertion.allowed k (Generate.decode v) x)
    (.conj (Batch.Mixed.guard k (fst g) v cmd)
      (.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) v cmd))
        (matchesRow (Generate.decode s) (History.Insertion.issue k (History.header g) (Generate.decode v) x))))

def proof (k : Nat) (σ : Fin 4 → Term n) : Proof [] (law k σ) :=
  .impIntro (.conjIntro (Batch.Mixed.insertionOK (.refl _) (.logical (.premise .zero)) (fst (σ 0)))
    (.impIntro (Generate.decodeEq (((Proof.logical (.premise .zero)).eqTrans
      (Batch.Mixed.machineEq k (fst (σ 0)) (σ 1) (Batch.Mixed.requestInsert (σ 3)))).eqTrans
      (Batch.Mixed.insertionEq (.refl _) k (fst (σ 0)) (σ 1))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 4 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,guardSub,Term.subst]
  (subst_formulas History.Insertion.allowed matchesRow)
  all_goals simp only [Batch.Mixed.requestInsert,History.Insertion.issue,Insertion.row,
    Insertion.log,Insertion.board,Insertion.firstLog,Insertion.secondLog,Insertion.firstRoof,
    Insertion.base,Insertion.batch,Permanent.roof,Permanent.insert,Permanent.level,Target.savedPage,
    afterBirth,enlarged,Permanent.glue,Permanent.arrows,insertLabel,roofLabel,Term.subst_one,History.header,Generate.decode,debit,
    charge,pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,addMove,Source.cell,
    Action.tag,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
    Term.subst,Fin.cases_zero,numberSubst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 4 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end InsertStep
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded