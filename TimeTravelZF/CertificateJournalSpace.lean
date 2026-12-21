import TimeTravelZF.CertificateJournalRespond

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

structure Space (k : Nat) (S : Slot 2) : Prop where
  reply : ReplyRoom k S
  itemFits : Slot.termPeak (item k) < S.arity
  logFits : Slot.termPeak (nextLog k) < S.arity
  header : Slot.termPeak (Ceiling.physical k) < S.arity

def capacity (k : Nat) : Capacity (Space k) := by derive_capacity

def freshLog (log row : Term 2) := Pattern.expr (Fin.cases log (Fin.cases row Fin.elim0))
  (snoc (.var 0) (.var 1))

theorem logEq (k : Nat) (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) :
    Pattern.expr (args v a d t) (nextLog k) = freshLog (v 6) (entry k (fill v a d)) := by
  rw [← recordEq k v a d t]
  rfl

def sameLog (cap : Space k S) :
    Proof Δ (.eq (S.expr (args v a d t) (nextLog k)) (freshLog (v 6) (entry k (fill v a d)))) := by
  rw [← logEq k v a d t]
  exact (S.staticTerm _ _ cap.logFits).symmEq

def renewed (k : Nat) (test fuel : Program 1) (scanner : Program 3) :=
  stock (world k) test fuel scanner (.var 16) (.var 13) (.var 14) (nextLog k)
    (snoc (.var 15) .zero)

def split (ok : S.Good Δ) (valid : Admissible Δ σ w) (ctx : Proof Δ (envOk w g))
    (p : Row Δ w g (S.form σ (replyResult k test fuel scanner))) :
    Row Δ w g (S.form σ (extendsLog (.var 6) (nextLog k))) ×
    Row Δ w g (S.form σ (renewed k test fuel scanner)) ×
    Row Δ w g (S.form σ (validAt k)) := by
  have l := S.formulaOk ok valid (extendsLog (.var 6) (nextLog k))
  have m := S.formulaOk ok valid (renewed k test fuel scanner)
  have r := S.formulaOk ok valid (validAt k)
  let last := p.right ctx (andOk m r)
  exact ⟨p.left ctx l,last.left ctx m,last.right ctx r⟩

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
