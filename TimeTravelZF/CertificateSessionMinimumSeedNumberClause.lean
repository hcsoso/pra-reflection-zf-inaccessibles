import TimeTravelZF.CertificateSessionMinimumSeedNumberSpine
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


def statement (k j : Nat) (σ : Fin 17 → Term n) :=
  match j with
  | 0 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 0 (σ 11)) (tagTerm 0 (σ 11)) (root (σ 8) (tagTerm 0 (σ 11)) (σ 9) (σ 10) .zero .zero)
  | 1 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 1 (σ 11)) (tagTerm 1 (σ 11)) (root (σ 8) (tagTerm 1 (σ 11)) (σ 9) (σ 10) .zero .zero)
  | 2 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 2 (σ 11)) (tagTerm 2 (σ 11)) (root (σ 8) (tagTerm 2 (σ 11)) (σ 9) (σ 10) .zero .zero)
  | 3 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 3 (σ 11)) (tagTerm 3 (σ 11)) (root (σ 8) (tagTerm 3 (σ 11)) (σ 9) (σ 10) .zero .zero)
  | 4 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 4 (σ 11)) (tagTerm 4 (σ 11)) (root (σ 8) (tagTerm 4 (σ 11)) (σ 9) (σ 10) .zero .zero)
  | 5 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (joinCode 5 (σ 11) (σ 13)) (joinCode 5 (σ 12) (σ 13)) (root (σ 8) (joinCode 5 (σ 12) (σ 13)) (σ 9) (σ 10) .zero .zero)
  | 6 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 6 (σ 11)) (tagTerm 6 (σ 12)) (root (σ 8) (tagTerm 6 (σ 12)) (σ 9) (σ 10) .zero .zero)
  | 7 => spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 7 (σ 11)) (tagTerm 7 (σ 12)) (root (σ 8) (tagTerm 7 (σ 12)) (σ 9) (σ 10) .zero .zero)
  | 8 => Formula.imp (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (σ 11) (σ 12) (σ 13))
      (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 8 (σ 11)) (tagTerm 8 (σ 12)) (root (σ 8) (tagTerm 8 (σ 12)) (σ 9) (σ 10) .zero .zero))
  | 9 => Formula.imp (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (lhs (σ 9)) (lhs (σ 10))
      (σ 11) (σ 12) (σ 13))
      (.imp (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (rhs (σ 9)) (rhs (σ 10))
      (σ 14) (σ 15) (σ 16))
      (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (joinCode 9 (σ 11) (σ 14)) (joinCode 9 (σ 12) (σ 15)) (root (σ 8) (joinCode 9 (σ 12) (σ 15)) (σ 9) (σ 10) (σ 13) (σ 16))))
  | 10 => Formula.imp (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (Env.extended false (σ 7) (lhs (σ 9))) (Env.extended false (σ 8) (lhs (σ 9))) (rhs (σ 9)) (lhs (σ 10))
      (σ 11) (σ 12) (σ 13))
      (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 10 (σ 11)) (tagTerm 10 (σ 12)) (root (σ 8) (tagTerm 10 (σ 12)) (σ 9) (σ 10) (σ 13) .zero))
  | _+11 => Formula.imp (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (Env.extended true (σ 7) (lhs (σ 9))) (Env.extended true (σ 8) (lhs (σ 9))) (rhs (σ 9)) (lhs (σ 10))
      (σ 11) (σ 12) (σ 13))
      (spine k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10)
      (tagTerm 11 (σ 11)) (tagTerm 11 (σ 12)) (root (σ 8) (tagTerm 11 (σ 12)) (σ 9) (σ 10) (σ 13) .zero))

def proof (k j : Nat) (σ : Fin 17 → Term n) : Proof [] (statement k j σ) := by
  match j with
  | 0 => exact stableSpine (j := 0) (by decide) _
  | 1 => exact stableSpine (j := 1) (by decide) _
  | 2 => exact stableSpine (j := 2) (by decide) _
  | 3 => exact stableSpine (j := 3) (by decide) _
  | 4 => exact stableSpine (j := 4) (by decide) _
  | 5 => exact rowSpine _ _ _
  | 6 => exact arithmeticSpine (j := 6) (by decide) (by decide) _ _
  | 7 => exact arithmeticSpine (j := 7) (by decide) (by decide) _ _
  | 8 => exact .impIntro (deniedSpine (.logical (.premise .zero)))
  | 9 => exact .impIntro (.impIntro (pairSpine (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  | 10 => exact .impIntro (objectSpine (.logical (.premise .zero)))
  | _+11 => exact .impIntro (numberSpine (.logical (.premise .zero)))

set_option linter.unusedSimpArgs false in
theorem spineSub {m : Nat} (σ : Fin n → Term m) :
    (spine k N table p b log labels tape y v x c f g a).subst σ =
      spine k (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (log.subst σ)
        (labels.subst σ) (tape.subst σ) (y.subst σ) (v.subst σ) (x.subst σ) (c.subst σ)
        (f.subst σ) (g.subst σ) (a.subst σ) := by
  simp only [spine,bridge,base,Formula.subst,Safety.sub,Env.obj,Term.subst_unary]
  (subst_formulas Links.compatible rowVerified agreement)
  all_goals rfl

end Clause
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
