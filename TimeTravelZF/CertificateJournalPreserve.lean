import TimeTravelZF.CertificateJournalAppendLaw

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked (identify sign updateSites)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming sites → oldSites
open Provenance.Restart.Cutoff.Guarded.Mode.Screen (site)
open AnswerCode.Route.Service (ρ)
open Template (pairMove)
variable {z : Uniform.Fields} {raw gate : Program 1}

open AnswerCode.Route.Plan (catalogue)
open AnswerCode (answers answerSafe)
open ClaimCode (generator)
open JournalExtension (book append appendHistory)
open Template (HistoryRow)
variable {p : Term 2} {L : HistoryInduction.Language}

def answerTable := Term.unary (answers generator) source

def locatedChild (d a : Term 2) :=
  AnswerCode.Route.Enumeration.position (catalogue source) d (cons .one a)

def Saved.preserve (h : Saved S k test fuel scanner z w g v a d i y t)
    (args : ∀ j, Proof localInputs (expression w (v j)))
    (pos : Proof localInputs (locatedChild d a))
    (hp : Proof localInputs (well (.unary .succ w) p))
    (old : Row localInputs w g (book (v 6) p answerTable)) :
    Row localInputs w g (book (freshLog (v 6) (entry k (fill v a d))) p answerTable) :=
  JournalExtension.append h.challenge.ctx (args 6) h.approved.expr hp
    (answerSafe ClaimCode.safe w source) old (h.lookup args pos)

def Saved.preserveHistory (h : Saved S k test fuel scanner z w g v a d i y t)
    (args : ∀ j, Proof localInputs (expression w (v j)))
    (pos : Proof localInputs (locatedChild d a))
    (hp : Proof localInputs (well (.unary .succ w) p))
    (old : HistoryRow L localInputs w g (book (v 6) p answerTable)) :
    HistoryRow L localInputs w g (book (freshLog (v 6) (entry k (fill v a d))) p answerTable) :=
  appendHistory h.challenge.ctx (args 6) h.approved.expr hp
    (answerSafe ClaimCode.safe w source) old ((h.lookup args pos).history L)


end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
