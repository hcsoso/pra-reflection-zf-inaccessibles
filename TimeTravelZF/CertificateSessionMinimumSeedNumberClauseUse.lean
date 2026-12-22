import TimeTravelZF.CertificateSessionMinimumSeedNumberClause
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open TreeScan.Travel.Agreement.ProofTree TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Ledger Lowering Track.Batch
open Replay Replay.SetReply Replay.SetReply.Ticket Replay.SetReply.Ticket.MobilePair
open Library.Partial (Walk.code)
open Cert.Vault.Correspondence (agreement)
open Path.Retain
open ProofTree.Context (owner equalEnv)
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b s log bound w x c labels tape i y v f g a z : Term n}
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open SetBirth.Loaded renaming valid → rowVerified
open SetBirth.Loaded.ArithmeticSeed renaming rows → rowSet, insert → addRow
variable {ctx xs cs : Term n}

open TreeScan.Library.Partial
open Inputs.Archive.Links.Cert.Vault
open TimeTravelZF.Inaccessible.Induction.Transfer (Literal.read)
variable {t r l h u o : Term n}

open Cert (header pointer)
open ObjectLift
open Vault.Lower (castGuard)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected

open Cert.Vault.Special ObjectWalk
open Travel.Birth Travel.Anchor

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize (atomShape)
open Ledger.Physical (atFrame)
open Reindex Exit
variable {j : Nat}

open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
namespace Clause

set_option linter.unusedSimpArgs false in
theorem statementSub (k j : Nat) (σ : Fin 17 → Term n) :
    (statement k j Term.var).subst σ = statement k j σ := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _+11 =>
    simp only [statement,spineSub,Formula.subst,root,Cert.header,Cert.pointer,Cert.details,
      TreeScan.node,Env.extended,hd,tl,lhs,rhs,snd,tagTerm,joinCode,Travel.pair,
      Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    all_goals rfl

def cost (k : Nat) (j : Fin 12) := Slot.formulaPeak (statement k j.val Term.var)
def width (k : Nat) := Slot.maximum (cost k) + 1

def useClause {S : Slot 2} (room : width k ≤ S.arity) (j : Fin 12) (σ : Fin 17 → Term n) :
    Procedure S Δ (statement k j.val σ) := by
  have h : Slot.formulaPeak (statement k j.val Term.var) < S.arity :=
    Nat.lt_of_le_of_lt (Slot.below (cost k) j) room
  have u := Procedure.fixed (slot := S) (Γ := Δ) σ (proof k j.val Term.var) h
  rw [statementSub] at u
  exact u

end Clause
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
