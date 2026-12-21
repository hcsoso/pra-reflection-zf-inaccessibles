import TimeTravelZF.CertificateJournalSpace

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked (validAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked renaming next → nextLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (stock)
open Inaccessible.Induction.NumericBridge.Tower.Runtime (extendsLog)
open TreeScan.Travel (snoc)
open Parameter (Capacity)

def slots (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) :=
  direct (args v a d t)

structure Saved (S : Slot 2) (k : Nat) (test fuel : Program 1) (scanner : Program 3)
    (z : Uniform.Fields) (w g : Term 2) (v : Fin 8 → Term 2)
    (a d i y : Term 2) (t : Fin 7 → Term 2) where
  challenge : Challenge localInputs w g (v 7) y i a
  approved : Accepted z w g (entry k (fill v a d)) a d
  recordEq : Proof localInputs (.eq (entry k (fill v a d)) (S.expr (args v a d t) (item k)))
  logEq : Proof localInputs (.eq (S.expr (args v a d t) (nextLog k))
    (freshLog (v 6) (entry k (fill v a d))))
  growth : Row localInputs w g (S.form (slots v a d t) (extendsLog (.var 6) (nextLog k)))
  updated : Row localInputs w g (S.form (slots v a d t) (renewed k test fuel scanner))
  output : Row localInputs w g (S.form (slots v a d t) (validAt k))

def save (cap : Space k S) (ok : S.Good localInputs)
    (account : Account k w input v (t 1) (t 2)) (z : Uniform.Fields)
    (p : Positive localInputs w g (v 3) source d (v 7) y i (cons .one a))
    (ht : ∀ j, Proof localInputs (expression w (t j)))
    (old : Row localInputs w g (S.form (slots v a d t) (stockAt k test fuel scanner)))
    (data : Row localInputs w g (S.form (slots v a d t) (replyRequest.ready (world k))))
    (env : Row localInputs w g (S.form (slots v a d t) live)) :
    Saved S k test fuel scanner z w g v a d i y t := by
  let h := issueReply cap.reply ok account z p ht old data env
  let q := split ok (admissible account.valid a d ht) p.ctx h.2.2
  exact ⟨h.1,h.2.1,sameRecord cap.itemFits,sameLog cap,q.1,q.2.1,q.2.2⟩

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
