import TimeTravelZF.CertificateSessionBookRead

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
set_option maxHeartbeats 520000
set_option pp.maxSteps 300

namespace Session
variable {D : Session}



open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt restriction)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TreeScan.Separate
variable {raw admission : Program 1}

open Script.Scan TreeScan.Travel.Inputs.Archive
namespace BookRead
variable {q : Program 3} {x g h l f : Term n}

open UnaryRead (readAt gateResult gatePass)

def keepSchema (σ : Fin 4 → Term n) :=
  let x := σ 0
  let g := σ 1
  let a := TreeScan.argument x
  Formula.imp (readAt (TreeScan.Keep.rule 2) x g (σ 2) (σ 3))
    (.conj (.eq x (unaryCell 1 a g (TreeScan.lhs x)))
      (.conj (Travel.sub a g) (.eq (gateResult (TreeScan.lhs x) a (σ 2)) .one)))

def keepProof (σ : Fin 4 → Term n) : Proof [] (keepSchema σ) := by
  let x := σ 0
  let g := σ 1
  let A := readAt (TreeScan.Keep.rule 2) x g (σ 2) (σ 3)
  have p : Proof [A] A := .logical (.premise .zero)
  have s := (TreeScan.Keep.test 2 x (TreeScan.argument x) g (TreeScan.lhs x) (σ 2) (σ 3)
    (.refl _) (.conjLeft p) (.refl _)).elim (.conjRight p)
  have r := Proof.conjRight s
  have v := Proof.conjRight r
  exact .impIntro (.conjIntro (.conjLeft s) (.conjIntro (Links.subsetBridge 2 (.conjRight v))
    (gatePass (.conjLeft r) (.conjLeft v))))

set_option linter.unusedSimpArgs false in
theorem keepSub (σ : Fin 4 → Term n) :
    (keepSchema Term.var).subst σ = keepSchema σ := by
  simp only [keepSchema,UnaryRead.readAt,gateResult,Travel.sub,Formula.subst,TreeScan.ctx,TreeScan.lhs,
    TreeScan.argument,unaryCell,Stock.cellTerm,tl,instr,TreeScan.fields,hd,tagTerm,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Term.subst,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]
  all_goals rfl

def keep (gt : 3 < slot.arity) (bound : Slot.formulaPeak (keepSchema Term.var) < slot.arity)
    (hit : Procedure slot Δ (TreeScan.enabled (TreeScan.Keep.rule 2) q x g)) :
    Procedure slot Δ (restriction q x g) := by
  let σ : Fin 4 → Term n := Fin.cases x (input g (.unary (TreeScan.scan q) (TreeScan.lhs x))
    (.unary (TreeScan.scan q) (TreeScan.rhs x)))
  have lawAt : Procedure slot Δ (keepSchema σ) := by
    rw [← keepSub]
    exact .fixed _ (keepProof _) bound
  have r := lawAt.impElim hit
  exact join gt r.conjLeft (join gt r.conjRight.conjLeft
    (Procedure.chainEq gt (.small gt (UnaryRead.evaluate q (TreeScan.lhs x) (TreeScan.argument x)))
      r.conjRight.conjRight))

def selected (q : Program 3) (x g f l : Term n) :=
  let h := TreeScan.push f .zero
  Formula.conj (.eq x (unaryCell 1 h g l))
    (.conj (TreeScan.present g f) (TreeScan.provesAt q l h))

def singleton (gt : 3 < slot.arity) (bound : Slot.formulaPeak (law Term.var) < slot.arity)
    (hit : Procedure slot Δ (selected q x g f l)) : Procedure slot Δ (restriction q x g) :=
  accept gt bound hit.conjLeft
    ((applyLaw (Δ := Δ) bound x g f l).conjRight.impElim hit.conjRight.conjLeft)
    hit.conjRight.conjRight

end BookRead
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
