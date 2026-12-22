import TimeTravelZF.CertificateSessionMinimumSeedNumberBridge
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
def root (v f x c a b : Term n) := TreeScan.node (Cert.header f x v (Cert.pointer c)) a b


def splitRows (old : Proof Δ (rowVerified k N table p b log labels tape y (joinCode 9 f g) x c)) :
    Proof Δ (.conj (rowVerified k N table p b log labels tape y f (lhs x) (lhs c))
      (rowVerified k N table p b log labels tape y g (rhs x) (rhs c))) := by
  have tree := Proof.conjLeft old
  have rows := Proof.conjRight old
  have guards := Proof.conjLeft rows
  have rest := Proof.conjRight rows
  have tests := Proof.conjRight rest
  have kids := Proof.conjRight (Parametric.split tree)
  have ph := LeastEdges.split tree (.conjLeft (.conjLeft guards))
  have slots := LeastSlots.split tree (.conjRight (.conjLeft guards))
  have dep := LeastDeep.split tree (.conjRight guards)
  have mo := Proof.impElim (Proof.conjLeft (Proof.conjRight
    (MobilePair.Tree.read tree (.conjLeft rest)))) (headEq _ _)
  have a := Proof.conjRight (Parametric.split (Proof.conjLeft tests))
  have z := Proof.conjRight (Parametric.split (Proof.conjRight tests))
  exact .conjIntro
    (.conjIntro (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
      (.conjIntro (.conjIntro (.conjIntro (.conjLeft ph) (.conjLeft slots)) (.conjLeft dep))
      (.conjIntro (.conjLeft mo)
        (.conjIntro (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft a))
          (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft z))))))
    (.conjIntro (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))
      (.conjIntro (.conjIntro (.conjIntro (.conjRight ph) (.conjRight slots)) (.conjRight dep))
      (.conjIntro (.conjRight mo)
        (.conjIntro (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight a))
          (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight z))))))

def pairAt
    (lstep : Proof Δ (bridge k N table p b log labels tape y v f l (lhs x) (lhs c) a))
    (rstep : Proof Δ (bridge k N table p b log labels tape y v g r (rhs x) (rhs c) z))
    (old : Proof Δ (base k N table p b log labels tape y v (joinCode 9 f g) (joinCode 9 l r) x c)) :
    Proof Δ (rowVerified k N table p b log labels tape v (joinCode 9 l r) x
      (root v (joinCode 9 l r) x c a z)) := by
  have eq := Proof.conjLeft old
  have link := arithmeticPair (Proof.conjLeft (Proof.conjRight old))
  have src := Proof.conjRight (Proof.conjRight old)
  have prior := Proof.conjLeft (Parametric.split (Proof.conjLeft src))
  have kids := splitRows src
  have L := Proof.impElim lstep (.conjIntro eq (.conjIntro (.conjLeft link) (.conjLeft kids)))
  have R := Proof.impElim rstep (.conjIntro eq (.conjIntro (.conjRight link) (.conjRight kids)))
  have a₁ := Proof.conjRight L
  have a₂ := Proof.conjRight R
  have m₁ := Proof.conjRight a₁
  have m₂ := Proof.conjRight a₂
  have l₁ := Proof.conjRight m₁
  have l₂ := Proof.conjRight m₂
  refine .conjIntro (LeastLift.castHead (.refl _) prior
    (Nested.combine (Cert.pointer c) (.conjLeft L) (.conjLeft R)))
    (.conjIntro (Synthesis.combine (.conjLeft a₁) (.conjLeft a₂)) (.conjIntro ?_ ?_))
  · exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 9) (j := 1) (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro (.conjLeft m₁) (.conjLeft m₂))))
        (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))
  · exact .conjIntro (castGuard (G := Left.ReserveCheck.packetGuard) (.refl _) prior
      (TagReturn.combine (k := Left.ReserveCheck.packetGuard) (Cert.pointer c) (.conjLeft l₁) (.conjLeft l₂)))
      (castGuard (G := Check.packetGuard k) (.refl _) prior
      (TagReturn.combine (k := Check.packetGuard k) (Cert.pointer c) (.conjRight l₁) (.conjRight l₂)))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
