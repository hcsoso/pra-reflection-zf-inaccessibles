import TimeTravelZF.CertificateSessionMinimumSeedNumberStable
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


def numeric (lo : 5 < j) (lt : j < 9)
    (same : Proof Δ (Links.compatible (tagTerm j f) (tagTerm j g)))
    (test : Proof Δ (tests (snapshot k p b) y (tagTerm j f) (tagTerm j g) c))
    (old : Proof Δ (base k N table p b log labels tape y v (tagTerm j f) (tagTerm j g) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm j g) x
      (root v (tagTerm j g) x c .zero .zero)) :=
  terminalAt lt same test old (Ledger.Physical.other (by omega) (by omega) (by omega))
    (TreeCheck.other (by omega) (by omega) (by omega) (by omega) (by omega))
    (Vault.Lower.dynamicAtomic j (by omega) lt _ _)

def arithmetic (lo : 5 < j) (lt : j ≤ 7)
    (old : Proof Δ (base k N table p b log labels tape y v (tagTerm j f) (tagTerm j g) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm j g) x
      (root v (tagTerm j g) x c .zero .zero)) :=
  numeric lo (by omega) (atomShape j lt f g) (inactiveTest (by omega)) old

def rowAt
    (old : Proof Δ (base k N table p b log labels tape y v (joinCode 5 f i) (joinCode 5 g i) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (joinCode 5 g i) x
      (root v (joinCode 5 g i) x c .zero .zero)) := by
  have eq := Proof.conjLeft old
  have link := Proof.conjLeft (Proof.conjRight old)
  have src := Proof.conjRight (Proof.conjRight old)
  have tree := Proof.conjLeft src
  have guards := Proof.conjLeft (Proof.conjRight src)
  have prior := Proof.conjRight (Proof.conjRight
    (Proof.conjLeft (Unary.readTree tree (.conjRight (.conjLeft guards)))))
  have hit := Proof.impElim (Proof.conjRight (Proof.conjRight prior)) (headEq _ _)
  have pt := mapTwo getDefault eq (Proof.refl i)
  have moved := Subject.change ((mapTwo getDefault (.refl _) (ProofTree.rightField 5 _ _)).eqTrans pt)
    (.refl _) (tailEqOf (tailEqOf link)) hit
  refine terminalAt (j := 5) (by decide) (atomShape 5 (by decide) _ _) (inactiveTest (by decide))
    old (Ledger.Physical.other (by decide) (by decide) (by decide)) ?_
    (Vault.Lower.dynamicAtomic 5 (by decide) (by decide) _ _)
  exact .conjIntro (ProofTree.inactive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (.impIntro (PRA.under _
        (Subject.change (mapTwo getDefault (.refl _) (ProofTree.rightField 5 _ _).symmEq)
          (.refl _) (.refl _) moved))))))

def denied (same : Proof Δ (Links.compatible f g))
    (test : Proof Δ (.imp (checked (snapshot k p b) y (tagTerm 8 f) c)
      (checked (snapshot k p b) y (tagTerm 8 g) c)))
    (old : Proof Δ (base k N table p b log labels tape y v (tagTerm 8 f) (tagTerm 8 g) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm 8 g) x
      (root v (tagTerm 8 g) x c .zero .zero)) :=
  numeric (by decide) (by decide) (Signature.negate same) (.impIntro (PRA.under _ test)) old

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
