import TimeTravelZF.CertificateSessionMinimumSeedNumberWitness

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

def harvest (old : Proof Δ (rowSet k N table p b log labels tape w ctx xs cs))
    (hit : Proof Δ (Travel.mem ctx f)) :
    let cert := Inputs.pick ctx cs f
    let val := Inputs.pick ctx xs f
    Proof Δ (.conj (equalEnv w (owner cert))
      (rowVerified k N table p b log labels tape (owner cert) f val cert)) := by
  have entry := Shelf.select (Proof.conjLeft old) hit
  have more := Proof.conjRight old
  have guards := Proof.conjLeft more
  have last := Proof.conjRight more
  have safe := Proof.conjRight last
  have tests := Proof.conjRight safe
  exact .conjIntro (.conjRight entry) (.conjIntro (.conjLeft entry)
    (.conjIntro (.conjIntro (.conjIntro (Ledger.Physical.select (.conjLeft guards) hit)
      (TreeCheck.select (.conjRight guards) hit)) (Deep.select (.conjLeft last) hit))
    (.conjIntro (Vault.select (.conjLeft safe) hit)
      (.conjIntro (.conjLeft (Parametric.Checked.take
        (.conjRight (.conjRight (Inputs.select (.conjLeft tests) hit)))))
        (.conjLeft (Parametric.Checked.take
          (.conjRight (.conjRight (Inputs.select (.conjRight tests) hit)))))))))

def wrap (old : Proof Δ (rowVerified k N table p b log labels tape (Env.extended true w i) f x c)) :
    Proof Δ (rowVerified k N table p b log labels tape w (tagTerm 11 f) (DynamicNumber.value x i)
      (TreeScan.node (Cert.header (tagTerm 11 f) (DynamicNumber.value x i) w .zero) c .zero)) := by
  have tree := Proof.conjLeft old
  have rest := Proof.conjRight old
  have guards := Proof.conjLeft rest
  have more := Proof.conjRight rest
  have tests := Proof.conjRight more
  refine .conjIntro (Nested.packNumber .zero .zero tree) (.conjIntro
    (.conjIntro (.conjIntro (Ledger.Physical.number (.conjLeft (.conjLeft guards)))
      (TreeCheck.number (.conjRight (.conjLeft guards))))
      (deep (ProofTree.leftField 4 _ _) tree (.conjRight guards))) (.conjIntro ?_ ?_))
  · exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 11) (j := 1) (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
        (.impIntro (PRA.under _ (.conjLeft more))))))
  · exact .conjIntro (TagReturn.packNumber (k := Left.ReserveCheck.packetGuard) .zero .zero
      (.conjLeft tests)) (TagReturn.packNumber (k := Check.packetGuard k) .zero .zero (.conjRight tests))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
