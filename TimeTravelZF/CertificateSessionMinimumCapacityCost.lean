import TimeTravelZF.CertificateSessionMinimumCapacityBase
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastOutput

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows.Size
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Annotation (counter)
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Slot.MinimumSize
open Service.Least Ledger.Minimum Lowering

theorem certCost (A B : Aux.F) (t x c xs cs : Term n) :
    cost (Service.Least.certificates A t x c xs cs) =
    cost (Service.Least.certificates B t x c xs cs) := by
  simp only [Service.Least.certificates, Service.Least.two, TreeScan.push, binary, offerTree, childCost,
    Cert.header, Travel.pair, Minimum.answer, rebuildCost, alignedTree, rhsCost, lhsCost,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack, rebuilt, Exit.neg,
    Minimum.question, Minimum.goal, joinCode, tagTerm, formCost]

theorem contextCost (A B : Aux.F) (i : Term n) :
    cost (Minimum.contextAt A i) = cost (Minimum.contextAt B i) := by
  simp only [Minimum.contextAt,Minimum.receiver,Minimum.parameters,
    Minimum.rest,Travel.mapped,TreeScan.push,Exit.neg,Travel.pair,binary,formCost]

theorem requestCost (args args' cs cs' f f' log shelf origin : Term n)
    (ha : cost args = cost args') (hc : cost cs = cost cs') (hf : cost f = cost f') :
    cost (Synthesis.request args cs f log shelf origin) =
    cost (Synthesis.request args' cs' f' log shelf origin) := by
  simp only [Synthesis.request,Path.pick,ternary,Annotation.left,note,Track.Batch.noteAt,selectedKey,
    pointerCost,Inputs.pick,Env.get,Exit.pos,Exit.neg,TreeScan.push,Control.callState,
    Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback.control,
    Schedule.waiting,Dispatch.tagged, Travel.pair,fst,snd,Slot.MinimumSize.unary,binary,ha,hc,hf]

theorem goalCost (A B : Aux.F) :
    cost (Minimum.goal (n := n) A) = cost (Minimum.goal (n := n) B) := by
  simp only [Minimum.goal,tagTerm,binary,formCost]

theorem listCost (A B : Aux.F) :
    cost (Service.Least.formulas (n := n) A) = cost (Service.Least.formulas (n := n) B) := by
  simp only [Service.Least.formulas, Service.Least.two, Exit.neg, TreeScan.push, binary, goalCost (n := n) A B]

theorem resumeCost (k : Nat) (A B : Aux.F) (g args cs f log shelf origin : Term n) :
    cost (Service.Least.Output.resume k A g args cs f log shelf origin) =
    cost (Service.Least.Output.resume k B g args cs f log shelf origin) :=
  requestCost _ _ _ _ _ _ _ _ _ (listCost A B) (certCost A B _ _ _ _ _) (goalCost A B)

theorem codeCost (k : Nat) (A B : Aux.F) :
    max 12 (Slot.peak (Service.Least.Output.program k A)) =
      max 12 (Slot.peak (Service.Least.Output.program k B)) := by
  have e : cost (Service.Least.Output.layout k A) = cost (Service.Least.Output.layout k B) :=
    resumeCost k A B _ _ _ _ _ _ _
  unfold cost at e
  rw [Service.Least.Output.program,Service.Least.Output.program,Slot.peak,Slot.peak]
  omega

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows.Size
