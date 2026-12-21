import TimeTravelZF.CertificateSessionLivePair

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

namespace LinkFuel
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






def enough (s : Term n) := Internal.lower (Frame.fuel (Generate.decode s).board) (.unary .succ .one)

def afterInsert (g : Term n)
    (entry : Proof Δ (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x)))
    (ok : Proof Δ (History.Insertion.allowed k (Generate.decode v) y))
    (same : Proof Δ (matchesRow (Generate.decode s)
      (History.Insertion.issue k (History.header g) (Generate.decode v) y))) :
    Proof Δ (.conj (nonzeroTerm (Frame.fuel (Generate.decode s).board)) (enough s)) := by
  have board := Proof.conjLeft (Proof.conjRight same)
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  have paid := Insertion.spent (History.header g) ok
  have two : Proof Δ (enough s) := replaceBound (mapOne .leftCode ctl).symmEq (.refl _)
    (Ordinary.spend (.conjLeft paid) (Pages.priced entry))
  exact .conjIntro (positiveOf (extendBound two (incBound (fitOfGap (zeroAdd .one))))) two

def afterPair (two : Proof Δ (enough s))
    (spent : Proof Δ (SourceBudget.spent (Generate.decode s).board (Generate.decode q).board)) :
    Proof Δ (nonzeroTerm (Frame.fuel (Generate.decode q).board)) :=
  positiveOf (Ordinary.spend (.conjLeft spent) two)

def law (k : Nat) (σ : Fin 6 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let x := σ 3
  let y := σ 4
  let q := σ 5
  Formula.conj
    (.imp (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x))
      (.imp (History.Insertion.allowed k (Generate.decode v) y)
      (.imp (matchesRow (Generate.decode s)
        (History.Insertion.issue k (History.header g) (Generate.decode v) y))
        (.conj (nonzeroTerm (Frame.fuel (Generate.decode s).board)) (enough s)))))
    (.imp (enough s) (.imp (SourceBudget.spent (Generate.decode s).board (Generate.decode q).board)
      (nonzeroTerm (Frame.fuel (Generate.decode q).board))))

def proof (k : Nat) (σ : Fin 6 → Term n) : Proof [] (law k σ) :=
  .conjIntro (.impIntro (.impIntro (.impIntro (afterInsert (σ 0)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))))
    (.impIntro (.impIntro (afterPair (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 6 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,enough,Formula.subst,Term.subst]
  (subst_formulas History.Insertion.allowed matchesRow Ordinary.entry Travel.Funding.depth SourceBudget.spent nonzeroTerm Frame.fuel)
  all_goals simp only [Frame.fuel,History.Insertion.issue,Insertion.row,
    Insertion.log,Insertion.board,Insertion.firstLog,Insertion.secondLog,Insertion.firstRoof,
    Insertion.base,Insertion.batch,Permanent.roof,Permanent.insert,Permanent.level,Target.savedPage,
    afterBirth,enlarged,Permanent.glue,Permanent.arrows,insertLabel,roofLabel,Term.subst_one,History.header,Generate.decode,debit,
    charge,pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,addMove,Source.cell,
    Action.tag,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
    Term.subst,Fin.cases_zero,numberSubst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 6 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end LinkFuel
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded