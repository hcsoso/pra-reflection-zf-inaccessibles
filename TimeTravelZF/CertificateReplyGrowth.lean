import TimeTravelZF.CertificateReplyNegation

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

open ReplyAssembly (grow)
open Template.Alignment (specializePlain)
open Inaccessible.Induction.NumericBridge.Tower.Runtime (subExtension)

def logTerms (k : Nat) : Fin 2 → Term 17 := Scan.slots (.var 6) (nextLog k)

theorem logChange (k : Nat) :
    extendsLog (.var 6) (nextLog k) =
      (extendsLog (.var (n := 2) 0) (.var 1)).subst (logTerms k) := by
  rw [subExtension]
  rfl

theorem growthBound (cap : Space k S) :
    Slot.formulaPeak (extendsLog (.var 6) (nextLog k)) < S.arity := by
  have e := cap.reply.physical
  unfold physicalLaw at e
  have q := lowerRight (lowerRight (lowerRight (lowerRight e)))
  exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) q

theorem logSlots (v : Fin 8 → Term 2) (a d : Term 2) (t : Fin 7 → Term 2) (k : Nat) :
    (fun j => Pattern.expr (args v a d t) (logTerms k j)) =
      Scan.slots (v 6) (freshLog (v 6) (entry k (fill v a d))) := by
  rw [← logEq k v a d t]
  funext j
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)) j

def Saved.extendsAt (h : Saved Ξ₀ S k test fuel scanner z w g v a d i y t)
    (cap : Space k S) (u : Admissible Ξ₀ (slots v a d t) w) :
    Row Ξ₀ w g (grow (v 6) (freshLog (v 6) (entry k (fill v a d)))) := by
  let r := h.growth.cast (S.staticForm _ _ (growthBound cap)).symmEq
  rw [logChange] at r
  have eq := specializePlain u (logTerms k) (extendsLog (.var (n := 2) 0) (.var 1))
  change Proof Ξ₀ (.eq _ (Pattern.form
    (direct (fun j => Pattern.expr (args v a d t) (logTerms k j))) _)) at eq
  rw [logSlots] at eq
  exact r.cast eq

end Journal
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Issue
