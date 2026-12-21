import TimeTravelZF.CertificateJournalSites

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
open PRLogic PRA
variable {Ξ₀ : List (Formula 2)}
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

structure SiteRoom (k : Nat) (S : Slot 2) : Prop where
  space : Space k S
  identify : Slot.formulaPeak (identify k) < S.arity

def siteCapacity (k : Nat) : Capacity (SiteRoom k) := by derive_capacity

def Saved.signed (h : Saved Ξ₀ S k test fuel scanner z w g v a d i y t)
    (room : SiteRoom k S) : Row Ξ₀ w g (S.form (slots v a d t) sign) := by
  have bound : Slot.formulaPeak sign < S.arity := lowerLeft room.identify
  have eq : Pattern.form (slots v a d t) sign = typed (fill v a d) := by rfl
  let p := certifiedSigns (σ := fill v a d) h.challenge.ctx rfl h.challenge.scope
  rw [← eq] at p
  exact p.cast (S.staticForm _ _ bound)

def Saved.admit (h : Saved Ξ₀ S k test fuel scanner z w g v a d i y t)
    (room : SiteRoom k S) (code : Slot.compiled S Ξ₀ (z.admission.subst ρ) gate) :
    Row Ξ₀ w g (S.form (slots v a d t) (.eq (.unary gate (item k)) .one)) := by
  have e : Proof Ξ₀ (.eq (SourceProgram.Checked.AllowanceRead.call
      (z.admission.subst ρ) (entry k (fill v a d))) (S.expr (args v a d t) (.unary gate (item k)))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode code (mapTwo .nodeCode h.recordEq (.refl _))))
  have small : Slot.termPeak (.one (n := 17)) < S.arity :=
    Nat.lt_of_lt_of_le (by decide : Slot.termPeak (.one (n := 17)) < 4) room.space.reply.seed.wide
  exact h.approved.accepted.cast (pairMove 1 e (S.staticTerm (args v a d t) _ small))

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
