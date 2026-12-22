import TimeTravelZF.CertificateSessionBookExclude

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

open Script.Scan
namespace Prune
variable {q left right : Program 3} {x g h l f : Term n}

def branch (left right q : Program 3) (x : Term n) :
    ArithmeticRow Δ (.eq (branchValue (eitherP left right) q x)
      (TreeScan.choose (branchValue left q x) (branchValue right q x))) := by
  let σ := input x (.unary (TreeScan.scan q) (TreeScan.lhs x)) (.unary (TreeScan.scan q) (TreeScan.rhs x))
  have z : ArithmeticRow Δ (.eq (.app (.zero 3) σ) .zero) := ⟨.equation (.zero σ),fun _ _ => trivial⟩
  have o := ArithmeticRow.unaryApp .succ z
  have a := ArithmeticRow.refl (Δ := Δ) (.app left σ)
  have b := ArithmeticRow.refl (Δ := Δ) (.app right σ)
  exact .ternaryApp .ifZero
    (.ternaryApp .ifZero (.binaryApp .sub a o)
      (.ternaryApp .ifZero (.binaryApp .sub o a) o z) z) b o

def choiceLaw (x y : Term n) :=
  Formula.imp (.eq (TreeScan.choose x y) .one) (.imp (Formula.eq x .one).neg (.eq y .one))

def choiceProof (x y : Term n) : Proof [] (choiceLaw x y) := by
  refine .impIntro (.impIntro (TreeScan.chooseCases (x := x) (y := y)
    (.logical (.premise (.succ .zero))) ?_ (.impIntro (.logical (.premise .zero)))))
  exact .impIntro (.absurd (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def pick (gt : 3 < slot.arity) (x y : Term n) : Procedure slot Δ (choiceLaw x y) := by
  let A : Formula 2 := choiceLaw (.var 0) (.var 1)
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have b : Slot.formulaPeak A < 4 := by decide
  have r : Procedure slot Δ (A.subst σ) := .fixed σ (choiceProof _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,choiceLaw,TreeScan.choose,requireOne,Formula.neg,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst] at r
  exact r

def negative {A B : Formula n} (gt : 3 < slot.arity)
    (off : Procedure slot Δ (Formula.conj A B).neg) (a : Procedure slot Δ A) :
    Procedure slot Δ B.neg := by
  refine .impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) off) a
  exact .impElim (.logical (.premise (.succ (.succ .zero))))
    (join gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

/-- Removing one disabled choice never changes the scanner on either child. -/
def peel (gt : 3 < slot.arity)
    (off : Procedure slot Δ (TreeScan.enabled left q x g).neg)
    (hit : Procedure slot Δ (TreeScan.enabled (eitherP left right) q x g)) :
    Procedure slot Δ (TreeScan.enabled right q x g) := by
  have eq := Procedure.chainEq gt (Procedure.symm gt (.small gt (branch left right q x))) hit.conjRight
  exact join gt hit.conjLeft (((pick gt _ _).impElim eq).impElim (negative gt off hit.conjLeft))

end Prune
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
