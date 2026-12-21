import TimeTravelZF.CertificateSessionLinkRoofs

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

namespace LinkCarry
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







variable {z l A B c C E o : Term n}

def holds (k : Nat) (g v x z u j l A B c C E : Term n) :=
  let src := Generate.decode v
  Formula.conj (Internal.lower src.grade .one)
    (ChoiceBatch.linked k (History.header g).budget src.log src.board x z u j l A B c C E)

def insert (old : Proof Δ (holds k g v x z u j l A B c C E))
    (same : Proof Δ (matchesRow (Generate.decode s)
      (History.Insertion.issue k (History.header g) (Generate.decode v) o))) :
    Proof Δ (holds k g s x z u j l A B c C E) := by
  have kept := Insertion.preserve (src := Generate.decode v) (History.header g) o (Proof.conjRight old)
  have board := Proof.conjLeft (Proof.conjRight same)
  have first := Proof.conjRight (Proof.conjRight (Proof.conjRight same))
  have second := Proof.conjRight (Proof.conjRight (Proof.conjRight first))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight second)))
  exact .conjIntro (replaceBound grade.symmEq (.refl _) (.conjLeft old))
    ((ChoiceBatch.unpack kept).change (.conjLeft same) board).give

def roof (old : Proof Δ (holds k g v x z u j l A B c C E))
    (eq : Proof Δ (PairStep.result k g v s)) :
    Proof Δ (holds k g s x z u j l A B c C E) := by
  have board := Proof.conjRight eq
  have link := (ChoiceBatch.unpack (Proof.conjRight old)).pay.series .zero 2
  exact .conjIntro (replaceBound (Proof.conjLeft (Proof.conjRight board)).symmEq (.refl _) (.conjLeft old))
    (link.change (.conjLeft eq) (.conjLeft board)).give

def law (k : Nat) (σ : Fin 14 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let o := σ 3
  let x := σ 4
  let z := σ 5
  let u := σ 6
  let j := σ 7
  let l := σ 8
  let A := σ 9
  let B := σ 10
  let c := σ 11
  let C := σ 12
  let E := σ 13
  let dst := holds k g s x z u j l A B c C E
  Formula.imp (holds k g v x z u j l A B c C E)
    (.conj (.imp (matchesRow (Generate.decode s)
      (History.Insertion.issue k (History.header g) (Generate.decode v) o)) dst)
      (.imp (PairStep.result k g v s) dst))

def proof (k : Nat) (σ : Fin 14 → Term n) : Proof [] (law k σ) :=
  .impIntro (.conjIntro
    (.impIntro (insert (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    (.impIntro (roof (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 14 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,holds,Formula.subst,Term.subst]
  (subst_formulas matchesRow PairStep.result SourceBudget.spent ChoiceBatch.linked)
  all_goals simp only [Insertion.roofs,History.pairRow,History.seriesSubst,Series.tapeAt,Series.batchAt,Target.board,Permanent.tag,
    firstTape,Travel.fields,Merge.cap,Merge.output,Merge.image,remaining,Merge.translated,Merge.count,Travel.size,
    Frame.fuel,History.Insertion.issue,Insertion.row,
    Insertion.log,Insertion.board,Insertion.firstLog,Insertion.secondLog,Insertion.firstRoof,
    Insertion.base,Insertion.batch,Permanent.roof,Permanent.insert,Permanent.level,Target.savedPage,
    afterBirth,enlarged,Permanent.glue,Permanent.arrows,insertLabel,roofLabel,Term.subst_one,History.header,Generate.decode,debit,
    charge,pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,addMove,Source.cell,
    Action.tag,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
    Term.subst,Fin.cases_zero,numberSubst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 14 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end LinkCarry
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded