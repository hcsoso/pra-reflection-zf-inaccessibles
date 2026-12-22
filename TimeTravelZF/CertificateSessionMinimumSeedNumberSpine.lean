import TimeTravelZF.CertificateSessionMinimumSeedNumberSafetyCases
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



def spine (k : Nat) (N table p b log labels tape y v x c f g a : Term n) :=
  Formula.conj (Links.compatible f g) (.conj (Safety.safe f g)
    (bridge k N table p b log labels tape y v f g x c a))

def stableSpine (lt : j ≤ 4) (u : Term n) :
    Proof Δ (spine k N table p b log labels tape y v x c (tagTerm j u) (tagTerm j u)
      (root v (tagTerm j u) x c .zero .zero)) :=
  .conjIntro (atomShape j (by omega) _ _) (.conjIntro (Safety.simple (j := j) (by omega) _)
    (.impIntro (stable lt (.logical (.premise .zero)))))

def arithmeticSpine (lo : 5 < j) (hi : j ≤ 7) (u a : Term n) :
    Proof Δ (spine k N table p b log labels tape y v x c (tagTerm j u) (tagTerm j a)
      (root v (tagTerm j a) x c .zero .zero)) :=
  .conjIntro (atomShape j hi _ _) (.conjIntro (Safety.arithmeticAt lo (by omega) _ _)
    (.impIntro (arithmetic lo hi (.logical (.premise .zero)))))

def rowSpine (u a i : Term n) :
    Proof Δ (spine k N table p b log labels tape y v x c (joinCode 5 u i) (joinCode 5 a i)
      (root v (joinCode 5 a i) x c .zero .zero)) :=
  .conjIntro (atomShape 5 (by decide) _ _) (.conjIntro (Safety.row u a i)
    (.impIntro (rowAt (.logical (.premise .zero)))))

def deniedSpine
    (sub : Proof Δ (spine k N table p b log labels tape y v x c f g a)) :
    Proof Δ (spine k N table p b log labels tape y v x c (tagTerm 8 f) (tagTerm 8 g)
      (root v (tagTerm 8 g) x c .zero .zero)) := by
  have safe := Proof.conjLeft (Proof.conjRight sub)
  exact .conjIntro (Signature.negate (.conjLeft sub)) (.conjIntro (Safety.negate safe)
    (.impIntro (denied (PRA.under _ (.conjLeft sub))
      (Safety.checkAt (PRA.under _ safe)) (.logical (.premise .zero)))))

def pairSpine
    (left : Proof Δ (spine k N table p b log labels tape y v (lhs x) (lhs c) f l a))
    (right : Proof Δ (spine k N table p b log labels tape y v (rhs x) (rhs c) g r z)) :
    Proof Δ (spine k N table p b log labels tape y v x c (joinCode 9 f g) (joinCode 9 l r)
      (root v (joinCode 9 l r) x c a z)) := by
  have L := Proof.conjRight left
  have R := Proof.conjRight right
  exact .conjIntro (Signature.both (.conjLeft left) (.conjLeft right))
    (.conjIntro (Safety.both (.conjLeft L) (.conjLeft R))
      (.impIntro (pairAt (PRA.under _ (.conjRight L))
        (PRA.under _ (.conjRight R)) (.logical (.premise .zero)))))

def objectSpine
    (sub : Proof Δ (spine k N table p b log labels tape (Env.extended false y (lhs x))
      (Env.extended false v (lhs x)) (rhs x) (lhs c) f g a)) :
    Proof Δ (spine k N table p b log labels tape y v x c (tagTerm 10 f) (tagTerm 10 g)
      (root v (tagTerm 10 g) x c a .zero)) := by
  have same := Signature.bind (Raise.numeralLe 10 10 (by decide)) (Proof.conjLeft sub)
  have data := Proof.conjRight sub
  exact .conjIntro same (.conjIntro (Safety.object (.conjLeft data))
    (.impIntro (objectAt (PRA.under _ (.conjRight data)) (.logical (.premise .zero)))))

def numberSpine
    (sub : Proof Δ (spine k N table p b log labels tape (Env.extended true y (lhs x))
      (Env.extended true v (lhs x)) (rhs x) (lhs c) f g a)) :
    Proof Δ (spine k N table p b log labels tape y v x c (tagTerm 11 f) (tagTerm 11 g)
      (root v (tagTerm 11 g) x c a .zero)) := by
  have same := Signature.bind (Raise.numeralLe 10 11 (by decide)) (Proof.conjLeft sub)
  have data := Proof.conjRight sub
  exact .conjIntro same (.conjIntro (Safety.number (.conjLeft data))
    (.impIntro (numberAt (PRA.under _ same) (PRA.under _ (.conjRight data)) (.logical (.premise .zero)))))


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
