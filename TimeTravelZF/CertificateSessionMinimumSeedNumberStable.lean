import TimeTravelZF.CertificateSessionMinimumSeedNumberTerminal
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

def inactiveTest (ne : j ≠ 8) : Proof Δ (tests s y f (tagTerm j g) c) :=
  .impIntro (.absurd (.impElim (ProofTree.inactive ne) assumeEq))

def terminalAt (lt : j < 9)
    (same : Proof Δ (Links.compatible f (tagTerm j g)))
    (test : Proof Δ (tests (snapshot k p b) y f (tagTerm j g) c))
    (old : Proof Δ (base k N table p b log labels tape y v f (tagTerm j g) x c))
    (ph : Proof Δ (atFrame (snapshot k p b) v (tagTerm j g)))
    (ledger : Proof Δ (Facts.entry labels (snapshot k p b) v (tagTerm j g) x))
    (mobile : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b)
      (root v (tagTerm j g) x c .zero .zero))) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm j g) x
      (root v (tagTerm j g) x c .zero .zero)) := by
  have eq := Proof.conjLeft old
  have link := Proof.conjLeft (Proof.conjRight old)
  have src := Proof.conjRight (Proof.conjRight old)
  have tree := Proof.conjLeft src
  have low := Proof.conjRight src
  have guards := Proof.conjLeft low
  have tests := Proof.conjRight (Proof.conjRight low)
  have stop := DynamicLift.terminal (Δ := Δ) j lt g
  have deep := LeastDeep.entry link same tree (.conjRight guards)
  exact .conjIntro (transfer same test eq link tree stop)
    (.conjIntro (.conjIntro (.conjIntro (Ledger.Physical.leaf lt ph) (TreeCheck.leaf lt ledger))
      (Deep.make _ _ (.conjIntro deep (.conjIntro (ProofTree.inactive (by omega))
        (.conjIntro (ProofTree.inactive (by omega)) (ProofTree.inactive (by omega)))))))
      (.conjIntro mobile (.conjIntro (guarded Left.ReserveCheck.packetGuard same (.conjLeft tests) stop)
        (guarded (Check.packetGuard k) same (.conjRight tests) stop))))

def ledgerMove (eq : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (num : Proof Δ (agreement y v f f))
    (h : Proof Δ (Facts.entry labels s y f x)) : Proof Δ (Facts.entry labels s v f x) := by
  have atR := mapTwo getDefault eq (Proof.refl (rhs f))
  have atL := mapTwo getDefault eq (Proof.refl (lhs f))
  have atT := mapTwo getDefault eq (Proof.refl (tl f))
  have prior := Proof.conjRight h
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have p := Proof.impElim (PRA.under P (Proof.conjLeft h)) assumeEq
    exact Facts.transportEq (reflex s (PRA.under P atL)) (reflex s (PRA.under P atR))
      (replaceBound (.refl _) (mapOne .succ (PRA.under P atL)) (.conjLeft p))
      (replaceBound (.refl _) (mapOne .succ (PRA.under P atR)) (.conjLeft (.conjRight p))) p
  · let P := Formula.eq (hd f) (.numeral 1)
    have top := Proof.impElim (PRA.under P (Proof.conjLeft prior)) assumeEq
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (PRA.under P atR)) (.conjLeft top))
      (Facts.changeMember (PRA.under P atL) (PRA.under P atR) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 3)
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior))) assumeEq
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (PRA.under P atT)) (.conjLeft top))
      ((Proof.conjLeft (reflex s (PRA.under P atT))).symmEq.eqTrans (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 4)
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior)))) assumeEq
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (PRA.under P atT)) (.conjLeft top))
      (moveTag (reflex s (PRA.under P atT)) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 5)
    exact Subject.change (PRA.under P atR) (.refl _) (PRA.under P (tailEqOf (tailEqOf num)))
      (.impElim (PRA.under P (.conjRight (.conjRight (.conjRight prior)))) assumeEq)


def stable (lt : j ≤ 4)
    (old : Proof Δ (base k N table p b log labels tape y v (tagTerm j f) (tagTerm j f) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm j f) x
      (root v (tagTerm j f) x c .zero .zero)) := by
  have eq := Proof.conjLeft old
  have link := Proof.conjLeft (Proof.conjRight old)
  have src := Proof.conjRight (Proof.conjRight old)
  have tree := Proof.conjLeft src
  have low := Proof.conjRight src
  have guards := Proof.conjLeft (Proof.conjLeft low)
  have ph := Proof.conjLeft (Head.read tree (.conjLeft guards))
  have mo := Proof.conjLeft (MobilePair.Tree.read tree (.conjLeft (.conjRight low)))
  have prior := Proof.conjLeft (Unary.readTree tree (.conjRight guards))
  refine terminalAt (by omega) (atomShape j (by omega) f f) (inactiveTest (by omega)) old
    (Ledger.Physical.reindex (mapTwo getDefault eq (.refl _))
      (mapTwo getDefault eq (.refl _)) ph) (ledgerMove eq link prior) ?_
  exact MobilePair.Tree.make _ _ (.conjIntro (Vault.Lower.sameEntry eq mo)
    (.conjIntro (ProofTree.inactive (by omega))
      (.conjIntro (ProofTree.inactive (by omega)) (ProofTree.inactive (by omega)))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
