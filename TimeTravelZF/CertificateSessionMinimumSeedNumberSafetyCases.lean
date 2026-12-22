import TimeTravelZF.CertificateSessionMinimumSeedNumberSafety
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

open Arithmetic.Certificate.NumberBind
open Numerical (Preserves)
namespace Safety


open Numerical.Dynamic
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)


theorem tagUp (j : Nat) (x : Term n) : raised (tagTerm j x) = tagTerm j (raised x) := by
  unfold raised
  have e {k : Nat} (u : Term k) : rise (tagTerm j u) = tagTerm j (rise u) := by
    unfold rise tagTerm
    rw [Term.rename_binary]
    have p (t : Term k) : t.rename Fin.succ = t.subst (Term.var ∘ Fin.succ) := by
      rw [← Term.subst_var (t.rename Fin.succ),Term.subst_rename]
    rw [p (.numeral j),numberSubst]
  rw [e,e,e,e,e]

theorem pairUp (x y : Term n) : raised (Travel.pair x y) = Travel.pair (raised x) (raised y) := by
  simp only [raised,rise,Travel.pair,Term.rename_binary]

theorem joinUp (j : Nat) (x y : Term n) :
    raised (joinCode j x y) = joinCode j (raised x) (raised y) := by
  change raised (tagTerm j (Travel.pair x y)) = _
  rw [tagUp,pairUp]
  rfl

def inside (p : Proof Δ (safe f g)) (a b : Term (n+5)) :
    Preserves (layer a b (up5 Δ) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (raised f) (raised g) :=
  run (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (up p)))))

def simple (lt : j < 8) (p : Term n) : Proof Δ (safe (tagTerm j p) (tagTerm j p)) := by
  apply build
  rw [tagUp]
  exact unchanged j lt _

def arithmeticAt (lo : 5 < j) (hi : j < 8) (p q : Term n) :
    Proof Δ (safe (tagTerm j p) (tagTerm j q)) := by
  apply build
  rw [tagUp,tagUp]
  exact numericAtom j lo hi _ _

def row (p q b : Term n) : Proof Δ (safe (joinCode 5 p b) (joinCode 5 q b)) := by
  apply build
  rw [joinUp,joinUp]
  exact rowAtom _ _ _

def negate (p : Proof Δ (safe f g)) : Proof Δ (safe (tagTerm 8 f) (tagTerm 8 g)) := by
  apply build
  rw [tagUp,tagUp]
  exact underNeg (inside p _ _)

def object (p : Proof Δ (safe f g)) : Proof Δ (safe (tagTerm 10 f) (tagTerm 10 g)) := by
  apply build
  rw [tagUp,tagUp]
  exact underObject (inside p _ _)

def number (p : Proof Δ (safe f g)) : Proof Δ (safe (tagTerm 11 f) (tagTerm 11 g)) := by
  apply build
  rw [tagUp,tagUp]
  exact underNumber (inside p _ _)


def both (p : Proof Δ (safe f g)) (q : Proof Δ (safe a b)) :
    Proof Δ (safe (joinCode 9 f a) (joinCode 9 g b)) := by
  apply build
  rw [joinUp,joinUp]
  exact underPair (inside p _ _) (inside q _ _)

def checkAt (p : Proof Δ (safe f g)) :
    Proof Δ (.imp (checked s y (tagTerm 8 f) c) (checked s y (tagTerm 8 g) c)) := by
  refine .impIntro ?_
  let old := checked s y (tagTerm 8 f) c
  have src : Proof (old :: Δ) old := .logical (.premise .zero)
  have full := changeRight (tailEq _ _) src
  exact changeRight (tailEq _ _).symmEq (.conjIntro
    (run (PRA.under old p) (withinSelf _) (withinSelf _) (withinSelf _) (.conjLeft full))
    (run (PRA.under old p) (withinSelf _) (withinSelf _) (withinSelf _) (.conjRight full)))

end Safety
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
