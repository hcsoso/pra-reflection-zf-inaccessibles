import TimeTravelZF.CertificateSessionMinimumSeedNumberShape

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


def witness (e : Proof Δ (.eq (lhs x) i))
    (h : Proof Δ (Truth.holds (Env.extended true w i) f)) :
    Proof Δ (Truth.entry w (tagTerm 11 f) x) := by
  have eq := Fusion.Form.strip (Δ := Δ) f w
  have body := (mapOne .rightCode (mapOne .pred eq)).eqTrans (tailEq _ _)
  have openEq : Proof Δ (.eq (Truth.body (Walk.code w (tagTerm 11 f)) x)
      (Walk.code (Env.extended true w i) f)) :=
    (mapTwo (Library.Partial.Walk.run false) body e).eqTrans ((Fusion.Form.start false _ _).eqTrans (Fusion.Form.openAt f w i))
  exact .conjIntro (Truth.change eq.symmEq (.conjIntro (ProofTree.inactive (by decide))
    (ProofTree.inactive (by decide)))) (.impIntro (PRA.under _ (Truth.change openEq.symmEq h)))

def deep (e : Proof Δ (.eq (lhs x) i))
    (body : Proof Δ (Nested.tree k N table p b s log bound (Env.extended true w i) f z a))
    (h : Proof Δ (Deep.ok a)) :
    Proof Δ (Deep.ok (TreeScan.node (Cert.header (tagTerm 11 f) x w .zero) a .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read body h))
  exact Deep.make _ _ (.conjIntro (witness e root) (.conjIntro (ProofTree.inactive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.impIntro (PRA.under _ h)))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
