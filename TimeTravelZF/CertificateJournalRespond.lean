import TimeTravelZF.CertificateJournalPayments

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

/- The accepted record and the journal both use the very same ten slots. -/
set_option maxHeartbeats 150000 in
theorem recordEq (k : Nat) (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) :
    Pattern.expr (args v a d t) (item k) = entry k (fill v a d) := by rfl

def sameRecord (room : Slot.termPeak (item k) < S.arity) :
    Proof Δ (.eq (entry k (fill v a d)) (S.expr (args v a d t) (item k))) := by
  rw [← recordEq k v a d t]
  exact S.staticTerm _ _ room

def issueReply (cap : ReplyRoom k S) (ok : S.Good localInputs)
    (account : Account k w input v (t 1) (t 2)) (z : Uniform.Fields)
    (p : Positive localInputs w g (v 3) source d (v 7) y i (cons .one a))
    (ht : ∀ j, Proof localInputs (expression w (t j)))
    (old : Row localInputs w g (S.form (direct (args v a d t)) (stockAt k test fuel scanner)))
    (data : Row localInputs w g (S.form (direct (args v a d t)) (replyRequest.ready (world k))))
    (env : Row localInputs w g (S.form (direct (args v a d t)) live)) :
    Challenge localInputs w g (v 7) y i a ×
    Accepted z w g (entry k (fill v a d)) a d ×
    Row localInputs w g (S.form (direct (args v a d t)) (replyResult k test fuel scanner)) := by
  let pair := account.save z p
  let fields := pair.1.2
  let h := admissible account.valid a d ht
  exact ⟨pair.1.1,fields.1,run cap ok h p.ctx old data env
    (charge cap pair.2) (budget cap fields.2.2) (compare cap fields.2.1)⟩

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
