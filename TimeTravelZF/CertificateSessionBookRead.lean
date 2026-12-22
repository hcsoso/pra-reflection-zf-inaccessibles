import TimeTravelZF.CertificateSessionDisabled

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

/-- Only the arithmetic of the cell and the singleton is fixed. The scanner
is left out of the schema so that it can be a parameter of the interpreter. -/
def facts (x g h l : Term n) :=
  Formula.conj (.eq x (unaryCell 1 (TreeScan.argument x) g (TreeScan.lhs x)))
    (.conj (.eq (TreeScan.argument x) h) (.eq (TreeScan.lhs x) l))

def law (σ : Fin 4 → Term n) :=
  let x := σ 0
  let g := σ 1
  let h := σ 2
  let l := σ 3
  Formula.conj (.imp (.eq x (unaryCell 1 h g l)) (facts x g h l))
    (.imp (TreeScan.present g h) (Travel.sub (TreeScan.push h .zero) g))

def projections (cell : Proof Δ (.eq x (unaryCell 1 h g l))) :
    Proof Δ (facts x g h l) := by
  have eq : Proof Δ (.eq (TreeScan.argument x) h) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  have body : Proof Δ (.eq (TreeScan.lhs x) l) :=
    (mapOne .leftCode (mapOne .rightCode (mapOne .pred cell))).eqTrans (cellLeft _ _ _ _ _)
  exact .conjIntro (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (mapTwo .pairCode body.symmEq (.refl _)))) (.conjIntro eq body)

def proof (σ : Fin 4 → Term n) : Proof [] (law σ) :=
  .conjIntro (.impIntro (projections (.logical (.premise .zero))))
    (.impIntro (Travel.subCons (Links.memberBridge (.logical (.premise .zero))) (Travel.subNil _)))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 4 → Term n) : (law Term.var).subst σ = law σ := by
  simp only [law,facts,Formula.subst,Travel.sub,TreeScan.present,TreeScan.push,
    TreeScan.lhs,TreeScan.argument,unaryCell,Stock.cellTerm,tl,instr,TreeScan.fields,
    hd,tagTerm,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Term.subst,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]
  all_goals rfl

def applyLaw (bound : Slot.formulaPeak (law Term.var) < slot.arity)
    (x g h l : Term n) :
    Procedure slot Δ (law (Fin.cases x (Fin.cases g (Fin.cases h (Fin.cases l Fin.elim0))))) := by
  rw [← lawSub]
  exact .fixed _ (proof _) bound

def accept (gt : 3 < slot.arity) (bound : Slot.formulaPeak (law Term.var) < slot.arity)
    (cell : Procedure slot Δ (.eq x (unaryCell 1 h g l)))
    (sub : Procedure slot Δ (Travel.sub h g))
    (child : Procedure slot Δ (TreeScan.provesAt q l h)) :
    Procedure slot Δ (restriction q x g) := by
  have p := (applyLaw (Δ := Δ) bound x g h l).conjLeft.impElim cell
  have arg := p.conjRight.conjLeft
  have left := p.conjRight.conjRight
  exact join gt p.conjLeft (join gt
    ((Procedure.binary gt Lists.included arg (.small gt (.refl g))).chainEq gt sub)
    ((Procedure.binary gt (TreeScan.checkAt q) left arg).chainEq gt child))

end BookRead
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
