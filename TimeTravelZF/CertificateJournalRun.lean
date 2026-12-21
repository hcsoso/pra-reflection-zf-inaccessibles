import TimeTravelZF.CertificateJournalReply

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

def merge {A B : Formula 17} (ok : S.Good Δ) (v : Admissible Δ σ w)
    (ctx : Proof Δ (envOk w g)) (p : Row Δ w g (S.form σ A)) (q : Row Δ w g (S.form σ B)) :
    Row Δ w g (S.form σ (.conj A B)) :=
  ⟨_,pairRow ctx (S.formulaOk ok v A) (S.formulaOk ok v B) p.check q.check⟩

def run (cap : ReplyRoom k S) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (ctx : Proof Δ (envOk w g))
    (old : Row Δ w g (S.form σ (stockAt k test fuel scanner)))
    (data : Row Δ w g (S.form σ (replyRequest.ready (world k))))
    (env : Row Δ w g (S.form σ live))
    (payment : Row Δ w g (S.form σ pagePaid))
    (budget : Row Δ w g (S.form σ budgetPaid))
    (free : Row Δ w g (S.form σ (freeAt k))) :
    Row Δ w g (S.form σ (replyResult k test fuel scanner)) := by
  let rule := (respond cap test fuel scanner).run ok v (fromEnv ctx)
  let lhs := merge ok v ctx old (merge ok v ctx data
    (merge ok v ctx env (merge ok v ctx payment (merge ok v ctx budget free))))
  exact ⟨_,applyRow ctx (S.formulaOk ok v (replyResult k test fuel scanner)) rule.check lhs.check⟩

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
