import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterWitnessMobile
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
set_option maxHeartbeats 1600000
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
open Thin.Raise (tailTrees)
open Path.Retain.Rows (arg)
open Cert.Retype (atPosition)
def row (G : Path.Retain.TagReturn.Guard) (a : Term n) (old : Proof Δ (Parametric.Checked.usable G.op N p s log w
    (Env.get ctx j) (Env.get xs j) (Env.get cs j))) :
    Proof Δ (Parametric.Checked.usable G.op N p s log (Env.extended false w a)
      (.unary Commute.targetLift (Env.get ctx j)) (Env.get xs j) (.binary Thin.Raise.program j (arg w a ctx xs cs))) :=
  attach (Path.Retain.PhysicalReturn.extendSame false a (.conjRight old))
    (Parametric.changeCert (Thin.Raise.equation _ _ _ _ _ _) (Path.Retain.TagBinding.liftValid (k := G) a (.conjLeft old)))

def liftContext (G : Path.Retain.TagReturn.Guard) (a : Term n) (old : Proof Δ (Parametric.Checked.checks G.op N p s log w ctx xs cs)) :
    Proof Δ (Parametric.Checked.checks G.op N p s log (Env.extended false w a)
      (imageOf Commute.targetLift ctx) xs (tailTrees w a ctx xs cs)) := by
  refine Inputs.build ((Proof.conjLeft old).eqTrans (Cert.Retype.length _ _).symmEq)
    (Depth.Ledger.DynamicRows.length _ _ _) (.impIntro ?_)
  let h := imageOf Commute.targetLift ctx
  let test := Parametric.Checked.test G.op
  let base := ProofTree.Context.base N p s log (Env.extended false w a)
  let pos := Inputs.witness (Inputs.inspect test) (size h) (Inputs.bundle base h xs (tailTrees w a ctx xs cs))
  let P := Inputs.inRange h pos
  have live := Cert.Retype.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
  have prior := Parametric.Checked.take (Inputs.atRow (PRA.under P old) live)
  exact Inputs.change (atPosition _ live).symmEq (.refl _)
    (Depth.Ledger.DynamicRows.read Thin.Raise.program (arg w a ctx xs cs) live).symmEq
    (Parametric.Checked.give (row G a prior))


def witnessRows (G : Path.Retain.TagReturn.Guard)
    (old : Proof Δ (Parametric.Checked.checks G.op N p s log w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Thin.Raise.witness ctx xs d
    let c := Thin.Raise.witness ctx cs d
    Proof Δ (Parametric.Checked.checks G.op N p s log (Env.extended false w (lhs x))
      (TreeScan.push d (imageOf Commute.targetLift ctx))
      (TreeScan.push (rhs x) xs) (TreeScan.push (lhs c) (tailTrees w (lhs x) ctx xs cs))) := by
  have e := Parametric.Checked.take (Proof.conjRight (Proof.conjRight (Inputs.select old hit)))
  have sub := Proof.conjRight (Parametric.object (Proof.conjLeft e))
  exact Inputs.extend (liftContext G _ old) (Parametric.Checked.give
    (attach (Path.Retain.PhysicalReturn.extendSame false _ (.conjRight e)) (.conjRight sub)))

def witnessChecks (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (ok : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Thin.Raise.witness ctx xs d
    let c := Thin.Raise.witness ctx cs d
    Proof Δ (Vault.checked k labels tape (snapshot k p b) (Env.extended false w (lhs x))
      (TreeScan.push d (imageOf Commute.targetLift ctx))
      (TreeScan.push (rhs x) xs) (TreeScan.push (lhs c) (tailTrees w (lhs x) ctx xs cs))) := by
  have tree := Proof.conjLeft (Shelf.select rows hit)
  have data := MobilePair.Tree.read tree (Vault.select (.conjLeft ok) hit)
  have tail := liftAll (lhs (Thin.Raise.witness ctx xs d)) rows (.conjLeft ok)
  exact .conjIntro (Vault.add tail (.impElim (.conjLeft (.conjRight (.conjRight data))) (headEq _ _)))
    (.conjIntro (witnessRows Left.ReserveCheck.packetGuard (.conjLeft (.conjRight ok)) hit)
      (witnessRows (Check.packetGuard k) (.conjRight (.conjRight ok)) hit))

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
