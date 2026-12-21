import TimeTravelZF.CertificateJournalRun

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

variable {v : Fin 8 → Term 2} {a d : Term 2}

def args (v : Fin 8 → Term 2) (a d : Term 2) (tail : Fin 7 → Term 2) (i : Fin 17) :=
  if h : i.val < 10 then fill v a d ⟨i.val,h⟩ else tail ⟨i.val-10,by omega⟩

def admissible (hv : ∀ i, Proof Δ (expression w (v i))) (a d : Term 2)
    {t : Fin 7 → Term 2} (ht : ∀ i, Proof Δ (expression w (t i))) :
    Admissible Δ (direct (args v a d t)) w := by
  apply directValid
  intro j
  unfold args
  split
  · exact fillOk hv a d _
  · exact ht _

variable {t : Fin 7 → Term 2}
set_option maxHeartbeats 120000 in
theorem paymentEq (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) :
    Pattern.form (direct (args v a d t)) pagePaid =
      bound (available (v 3)) (successorCode (grade (value a))) := by rfl

theorem ceilingEq (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) :
    Pattern.form (direct (args v a d t)) budgetPaid = bound (v 0) (due a) := by rfl

set_option maxHeartbeats 100000 in
theorem cleanEq (k : Nat) (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) :
    Pattern.form (direct (args v a d t)) (freeAt k) =
      cleanAt (screen k (t 1) (t 2)) (fill v a d) a := by rfl

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
