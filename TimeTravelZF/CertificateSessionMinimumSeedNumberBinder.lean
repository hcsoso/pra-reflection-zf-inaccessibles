import TimeTravelZF.CertificateSessionMinimumSeedNumberPair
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


def objectAt
    (step : Proof Δ (bridge k N table p b log labels tape (Env.extended false y (lhs x))
      (Env.extended false v (lhs x)) f g (rhs x) (lhs c) a))
    (old : Proof Δ (base k N table p b log labels tape y v (tagTerm 10 f) (tagTerm 10 g) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm 10 g) x
      (root v (tagTerm 10 g) x c a .zero)) := by
  have eq := Proof.conjLeft old
  have link := Proof.conjLeft (Proof.conjRight old)
  have src := Proof.conjRight (Proof.conjRight old)
  have tree := Proof.conjLeft src
  have kid := Parametric.object tree
  have prior := Proof.conjLeft kid
  have guards := Proof.conjLeft (Proof.conjRight src)
  have more := Proof.conjRight (Proof.conjRight src)
  have mo := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight
    (MobilePair.Tree.read tree (.conjLeft more))))) (headEq _ _)
  have tests := Proof.conjRight more
  have l₀ := Parametric.object (Proof.conjLeft tests)
  have r₀ := Parametric.object (Proof.conjRight tests)
  have h := Proof.impElim step (.conjIntro (NumericLift.extendObjects false _ eq)
    (.conjIntro (arithmeticObject (lhs x) (lhs x) link)
      (.conjIntro (.conjRight (.conjRight kid))
        (.conjIntro (.conjIntro (.conjIntro
          (LeastEdges.unpackObject tree (.conjLeft (.conjLeft guards)))
          (LeastSlots.unpackObject tree (.conjRight (.conjLeft guards))))
          (LeastDeep.unpackObject tree (.conjRight guards)))
        (.conjIntro mo (.conjIntro (.conjRight (.conjRight l₀)) (.conjRight (.conjRight r₀))))))))
  have chk := Proof.conjLeft (Proof.conjRight h)
  have flags := Proof.conjRight (Proof.conjRight h)
  have new := Proof.conjRight flags
  refine .conjIntro (LeastLift.castHead (.refl _) prior
    (Nested.packObject (Cert.pointer c) .zero (.conjLeft (.conjRight kid)) (.conjLeft h)))
    (.conjIntro (.conjIntro (.conjIntro (Ledger.Physical.object (.conjLeft (.conjLeft chk)))
      (TreeCheck.object (.conjRight (.conjLeft chk)))) ?_) (.conjIntro ?_ ?_))
  · exact Deep.object (.conjRight chk)
  · exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 10) (j := 1) (by decide))
      (.conjIntro (ProofTree.inactive (by decide))
        (.conjIntro (.impIntro (PRA.under _ (.conjLeft flags))) (ProofTree.inactive (by decide)))))
  · exact .conjIntro (castGuard (G := Left.ReserveCheck.packetGuard) (.refl _) prior
      (TagReturn.packObject (k := Left.ReserveCheck.packetGuard) (Cert.pointer c) .zero (.conjLeft (.conjRight kid)) (.conjLeft new)))
      (castGuard (G := Check.packetGuard k) (.refl _) prior
      (TagReturn.packObject (k := Check.packetGuard k) (Cert.pointer c) .zero (.conjLeft (.conjRight kid)) (.conjRight new)))


def numberAt
    (same : Proof Δ (Links.compatible (tagTerm 11 f) (tagTerm 11 g)))
    (step : Proof Δ (bridge k N table p b log labels tape (Env.extended true y (lhs x))
      (Env.extended true v (lhs x)) f g (rhs x) (lhs c) a))
    (old : Proof Δ (base k N table p b log labels tape y v (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (tagTerm 11 g) x
      (root v (tagTerm 11 g) x c a .zero)) := by
  have eq := Proof.conjLeft old
  have link := Proof.conjLeft (Proof.conjRight old)
  have src := Proof.conjRight (Proof.conjRight old)
  have tree := Proof.conjLeft src
  have kid := Parametric.number tree
  have prior := Proof.conjLeft kid
  have guards := Proof.conjLeft (Proof.conjRight src)
  have more := Proof.conjRight (Proof.conjRight src)
  have mo := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (MobilePair.Tree.read tree (.conjLeft more))))) (headEq _ _)
  have tests := Proof.conjRight more
  have l₀ := Parametric.number (Proof.conjLeft tests)
  have r₀ := Parametric.number (Proof.conjRight tests)
  have h := Proof.impElim step (.conjIntro (NumericLift.extendObjects true _ eq)
    (.conjIntro (Fusion.Form.openBoth (lhs x) link)
      (.conjIntro (.conjRight kid)
        (.conjIntro (.conjIntro (.conjIntro
          (LeastEdges.unpackNumber tree (.conjLeft (.conjLeft guards)))
          (LeastSlots.unpackNumber tree (.conjRight (.conjLeft guards))))
          (LeastDeep.unpackNumber tree (.conjRight guards)))
        (.conjIntro mo (.conjIntro (.conjRight l₀) (.conjRight r₀)))))))
  have chk := Proof.conjLeft (Proof.conjRight h)
  have flags := Proof.conjRight (Proof.conjRight h)
  have new := Proof.conjRight flags
  refine .conjIntro (LeastLift.castHead (.refl _) prior
    (Nested.packNumber (Cert.pointer c) .zero (.conjLeft h)))
    (.conjIntro (.conjIntro (.conjIntro (Ledger.Physical.number (.conjLeft (.conjLeft chk)))
      (TreeCheck.number (.conjRight (.conjLeft chk)))) ?_) (.conjIntro ?_ ?_))
  · have fresh := LeastDeep.entry link same tree (.conjRight guards)
    exact Deep.make _ _ (.conjIntro fresh (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (.impIntro (PRA.under _ (.conjRight chk))))))
  · exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 11) (j := 1) (by decide))
      (.conjIntro (ProofTree.inactive (by decide))
        (.conjIntro (ProofTree.inactive (by decide)) (.impIntro (PRA.under _ (.conjLeft flags))))))
  · exact .conjIntro (castGuard (G := Left.ReserveCheck.packetGuard) (.refl _) prior
      (TagReturn.packNumber (k := Left.ReserveCheck.packetGuard) (Cert.pointer c) .zero (.conjLeft new)))
      (castGuard (G := Check.packetGuard k) (.refl _) prior
      (TagReturn.packNumber (k := Check.packetGuard k) (Cert.pointer c) .zero (.conjRight new)))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
