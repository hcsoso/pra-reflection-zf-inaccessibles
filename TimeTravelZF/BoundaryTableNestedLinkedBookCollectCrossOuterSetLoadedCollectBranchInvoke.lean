import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchArmInvoke
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1180000
set_option pp.maxSteps 34
set_option maxRecDepth 1800
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace Structural
open Path.Retain
set_option maxHeartbeats 600000
def split
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled splitRule scanner x ctx)) :
    Proof Δ (Shared.state k init rest fallback scanner a table
      (Invoke.splitStart i tape pc x log labels w shelf ctx xs cs)) := by
  have extra := Proof.conjRight (Proof.conjLeft old)
  have pre := Proof.conjLeft (Proof.conjLeft old)
  have rows := Proof.conjLeft (Proof.conjRight pre)
  have tail := Proof.conjRight (Proof.conjRight pre)
  have chk := Proof.conjLeft (Proof.conjRight tail)
  have deep := Proof.conjRight (Proof.conjRight tail)
  have result := Proof.impElim (Proof.impElim (Synthesis.splitProof _ table _ _ log (size log) w ctx xs cs labels x)
    (.conjIntro rows (.conjIntro chk (.conjRight deep)))) en
  have hits := Proof.conjRight (terminalElim en)
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight extra))))))
  exact launch (args := Join.context ctx (fst (TreeScan.argument x)) (snd (TreeScan.argument x)))
    (vals := Join.values ctx xs (fst (TreeScan.argument x)) (snd (TreeScan.argument x)))
    (certs := Join.trees w ctx xs cs (fst (TreeScan.argument x)) (snd (TreeScan.argument x)))
    (f := targetJoin (fst (TreeScan.argument x)) (snd (TreeScan.argument x)))
    (origin := Decode.branch pc x w ctx xs cs log shelf) old (.conjIntro (.conjLeft result) (.conjIntro (.conjLeft deep) (.conjRight result)))
    (Invoke.join rows checked (Links.memberBridge (.conjLeft hits)) (Links.memberBridge (.conjLeft (.conjRight hits))))
    (Join.command pc w xs cs log shelf en)


def inst
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled Inst.rule scanner x ctx)) :
    Proof Δ (Shared.state k init rest fallback scanner a table
      (Invoke.instStart i tape pc x log labels w shelf ctx xs cs)) := by
  have extra := Proof.conjRight (Proof.conjLeft old)
  have pre := Proof.conjLeft (Proof.conjLeft old)
  have rows := Proof.conjLeft (Proof.conjRight pre)
  have tail := Proof.conjRight (Proof.conjRight pre)
  have chk := Proof.conjLeft (Proof.conjRight tail)
  have deep := Proof.conjRight (Proof.conjRight tail)
  have diag := MixedDiagonal.reached (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft pre)))
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight extra))))))
  have info := Scan.instFacts en
  have slots := WidthScan.instanceAtPart (WidthScan.change (Proof.conjLeft info) (.refl _) (Proof.conjLeft (Proof.conjRight data)))
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have prem := Proof.conjRight (Proof.conjRight info)
  have hit := Proof.conjLeft prem
  have eq := Proof.conjRight prem
  have pos := Thin.Instance.pack rows (Proof.conjLeft data) diag inside hit eq
  have ok := Synthesis.atObject (.conjIntro rows (.conjIntro chk (.conjRight deep))) inside hit eq
  refine launch (args := Thin.Instance.context ctx (fst (TreeScan.argument x)))
    (vals := TreeScan.push (Thin.Instance.value w ctx xs (Exit.premise (lhs x)) (snd (TreeScan.argument x))) xs)
    (certs := Thin.Instance.trees x w ctx xs cs) (f := tagTerm 10 (fst (TreeScan.argument x)))
    (origin := Decode.branch pc x w ctx xs cs log shelf) old (.conjIntro (.conjIntro (Shelf.insert rows pos)
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft chk) (.conjLeft (.conjLeft ok)))
      (TreeCheck.add (.conjRight chk) (.conjRight (.conjLeft ok))))
      (Deep.add (.conjRight deep) (.conjRight ok))))
    (.conjIntro (.conjLeft deep) (.conjIntro (memTail _ (.conjLeft (.conjRight info))) (memHead _ _))))
    ?_ (Scan.command pc w xs cs log shelf en)
  have self := Depth.Color.Checked.read diag
    (Prefix.Check.live _ (Env.objectBound (Proof.conjLeft data) (snd (TreeScan.argument x))))
  have guards := Proof.conjRight checked
  refine Vault.includeHead checked (Invoke.restoreMobile rows (.conjLeft checked) inside hit eq)
    (TagReturn.packObject (k := Left.ReserveCheck.packetGuard) .zero .zero self
      (TagBinding.restoreValid (k := Left.ReserveCheck.packetGuard) inside eq
        (Invoke.align Left.ReserveCheck.packetGuard (.conjLeft guards) hit)))
    (TagReturn.packObject (k := Check.packetGuard k) .zero .zero self
      (TagBinding.restoreValid (k := Check.packetGuard k) inside eq
        (Invoke.align (Check.packetGuard k) (.conjRight guards) hit)))




end Structural

end Reentry
end Shared
end Collect
end Permit
end Loaded
end SetBirth
end Outer
end Vault
end Cross

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
