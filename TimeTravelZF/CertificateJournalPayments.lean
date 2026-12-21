import TimeTravelZF.CertificateJournalInputs

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked renaming Room → ReplyRoom, paid → pagePaid, ceiling → budgetPaid
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked (stockAt live freeAt respond world)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked renaming request → replyRequest, result → replyResult
open Parameter (Slot)
open Template (Row)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (source)
open SourceProgram.Checked.NumeralOrder (bound)
open SourceProgram.Checked.RankRead (grade)
open SourceProgram (value)
open Ceiling (due)
namespace Journal
variable {k : Nat} {S : Slot 2} {w g : Term 2} {Δ : List (Formula 2)}
variable {σ : Pattern.Slots 2 17} {test fuel : Program 1} {scanner : Program 3}
set_option maxHeartbeats 900000

open AnswerCode.Route.Service.Site.Trip.Issued (Account)
open ClaimCode.Operand.Closure.Archive.Descent (Positive)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked (physicalLaw debitLaw item)
variable {v : Fin 8 → Term 2} {a d i y input : Term 2} {t : Fin 7 → Term 2}

theorem lowerLeft {A B : Formula 17} (h : Slot.formulaPeak (.imp A B) < S.arity) :
    Slot.formulaPeak A < S.arity := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h

theorem lowerRight {A B : Formula 17} (h : Slot.formulaPeak (.imp A B) < S.arity) :
    Slot.formulaPeak B < S.arity := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h

def charge (cap : ReplyRoom k S) (p : Row Δ w g (bound (available (v 3))
    (successorCode (grade (value a))))) :
    Row Δ w g (S.form (direct (args v a d t)) pagePaid) := by
  have room : Slot.formulaPeak pagePaid < S.arity := lowerLeft cap.payment
  rw [← paymentEq v a d t] at p
  exact p.cast (S.staticForm _ _ room)

def budget (cap : ReplyRoom k S) (p : Row Δ w g (bound (v 0) (due a))) :
    Row Δ w g (S.form (direct (args v a d t)) budgetPaid) := by
  have room : Slot.formulaPeak budgetPaid < S.arity :=
    lowerLeft (lowerRight (lowerRight cap.physical))
  rw [← ceilingEq v a d t] at p
  exact p.cast (S.staticForm _ _ room)

def compare (cap : ReplyRoom k S)
    (p : Row Δ w g (cleanAt (screen k (t 1) (t 2)) (fill v a d) a)) :
    Row Δ w g (S.form (direct (args v a d t)) (freeAt k)) := by
  have room : Slot.formulaPeak (freeAt k) < S.arity :=
    lowerLeft (lowerRight (lowerRight (lowerRight cap.physical)))
  rw [← cleanEq] at p
  exact p.cast (S.staticForm _ _ room)

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
