import TimeTravelZF.CertificateScreenExcludeComponents

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}


namespace Destination
open Inaccessible.Induction
open ClaimCode.Operand.Closure.Archive.Descent.Redirect (combined)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (body bodyAt)
open SourceProgram.Checked (Head.property)
variable {k : Nat} {u : Fin 29 → Term n}

/-- Destination slots for the physical reply and the archived receiver.
The old log at position 11 is unused by the combined formula. -/
def index : Fin 14 → Fin 29 :=
  Fin.cases 21 (Fin.cases 27 (Fin.cases 0 (Fin.cases 1 (Fin.cases 17 (Fin.cases 18 (Fin.cases 10 (Fin.cases 11 (Fin.cases 12 (Fin.cases 15 (Fin.cases 16 (Fin.cases 10 (Fin.cases 13 (Fin.cases 14 (Fin.elim0))))))))))))))

def image (i : Fin 14) := Term.var (index i)
def output (i : Fin 11) := image ⟨i.val,by omega⟩
def headAt (_ : Fin 1) := Term.var (n := 29) 12

def law (k : Nat) : Formula 29 :=
  .imp (SourceProgram.Checked.Head.property.subst headAt)
    (.imp ((combined k).subst image) (.imp ((body k).subst output)
      (.conj (FamilyCode.moving k) (FamilyCode.checks k))))

def prove (k : Nat) : Proof [] (law k) := by
  unfold law
  refine .impIntro (.impIntro (.impIntro ?_))
  let ctx : List (Formula 29) :=
    [(body k).subst output,(combined k).subst image,SourceProgram.Checked.Head.property.subst headAt]
  have head : Proof ctx (SourceProgram.Checked.Head.property.subst headAt) := .logical (.premise (.succ (.succ .zero)))
  have move : Proof ctx ((combined k).subst image) := .logical (.premise (.succ .zero))
  have out : Proof ctx ((body k).subst output) := .logical (.premise .zero)
  unfold combined at move
  rw [Provenance.subMoving] at move
  rw [bodyAt] at out
  have ne : Proof ctx (Formula.eq (.unary .leftCode (.unary .pred (.var 12))) (.numeral 10)).neg := by
    change Proof ctx ((Formula.eq (.unary .leftCode (.unary .pred (.var (n := 1) 0))) (.numeral 10)).neg.subst headAt) at head
    simp only [Formula.neg,Formula.subst,Term.subst_unary,Pattern.substNum] at head
    exact head
  exact .conjIntro (.conjIntro move out.conjLeft.conjRight.conjRight)
    (.conjIntro ne (.conjIntro move.conjRight
      (.conjIntro out.conjLeft.conjRight out.conjRight)))

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle