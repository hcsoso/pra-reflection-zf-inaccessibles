import TimeTravelZF.CertificateSessionDrawLaw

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

namespace DrawStep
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


open TagChoice (drawOrder)


def credit (σ : Fin 5 → Term n) :=
  let x := σ 0
  let ctx := σ 1
  let b := σ 2
  let B := σ 3
  let N := σ 4
  Formula.imp (.eq x (cutCell (argument x) ctx (TreeScan.lhs x) (TreeScan.rhs x)))
    (.imp (Ordinary.entry b (Travel.Funding.depth x))
      (.imp (Internal.lower N (Travel.Funding.demand x))
        (.imp (SourceBudget.spent b B)
          (Ordinary.entry B (Travel.Funding.depth (TreeScan.lhs x))))))

def pay {ctx b B N : Term n}
    (shape : Proof Δ (.eq x (cutCell (argument x) ctx (TreeScan.lhs x) (TreeScan.rhs x))))
    (entry : Proof Δ (Ordinary.entry b (Travel.Funding.depth x)))
    (fund : Proof Δ (Internal.lower N (Travel.Funding.demand x)))
    (cost : Proof Δ (SourceBudget.spent b B)) :
    Proof Δ (Ordinary.entry B (Travel.Funding.depth (TreeScan.lhs x))) := by
  have children := SourceBudget.cutBounds shape fund
  have lt := Proof.conjLeft (Proof.conjLeft (Proof.conjRight children))
  exact Ordinary.childOne entry lt (.conjLeft cost) (.conjRight cost)

def creditProof : Proof [] (credit Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (pay
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

set_option linter.unusedSimpArgs false in
theorem creditSub (σ : Fin 5 → Term n) : (credit Term.var).subst σ = credit σ := by
  simp only [credit,Formula.subst,Term.subst]
  (subst_formulas Ordinary.entry Travel.Funding.depth Travel.Funding.demand SourceBudget.spent Internal.lower)
  all_goals simp only [cutCell,TreeScan.lhs,TreeScan.rhs,argument,Stock.cellTerm,tl,instr,TreeScan.fields,
    hd,tagTerm,TreeScan.push,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,numberSubst]
  all_goals rfl

def creditAt (bound : Slot.formulaPeak (credit Term.var) < slot.arity)
    (σ : Fin 5 → Term n) : Procedure slot Δ (credit σ) := by
  rw [← creditSub]
  exact .fixed σ creditProof bound

end DrawStep
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
