import TimeTravelZF.CertificateSessionMinimumSeedNumberBinder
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

def checked (s y f c : Term n) :=
  Joint.valid (sourceF (refAt (fst (Cert.pointer c)))) (tl f) s (images (fst (Cert.pointer c))) (Env.obj y)
def tests (s y f g c : Term n) :=
  Formula.imp (.eq (hd g) (.numeral 8)) (.imp (checked s y f c) (checked s y g c))

def transfer
    (same : Proof Δ (Links.compatible f g))
    (test : Proof Δ (tests s y f g c))
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v f g))
    (old : Proof Δ (Nested.tree k N table p b s log bound y f x c))
    (small : Proof Δ (Cert.terminalTag g)) :
    Proof Δ (Nested.tree k N table p b s log bound v g x (root v g x c .zero .zero)) := by
  let P : Formula n := Formula.eq (hd g) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have src := Nested.take (PRA.under P (Parametric.active old))
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (ByTable.take (Proof.conjLeft src)) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have moved := Proof.impElim (Proof.impElim (PRA.under P test) tag) body
  have row := ByTable.give (.impIntro
    (TableLift.changeBody (PRA.under P same) (PRA.under P link) tag prior moved))
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl table)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl v) e.symmEq))))
  exact LeastLift.leaf (Nested.give (.conjIntro ((mapTwo ByTable.testAt (.refl _) base).eqTrans row)
    (.impIntro (.impElim (.conjRight src) before)))) small

def guarded (G : TagReturn.Guard) (same : Proof Δ (Links.compatible f g))
    (old : Proof Δ (Parametric.valid G.op N p s log y f x c))
    (stop : Proof Δ (Cert.terminalTag g)) :
    Proof Δ (Parametric.valid G.op N p s log v g x (root v g x c .zero .zero)) := by
  have eq := Proof.conjLeft (Links.weak same)
  exact Parametric.make (.conjIntro (G.change eq (Parametric.active old))
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
