import TimeTravelZF.BoundaryTableNestedLinkedTrees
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

def objects (k : Nat) (v w z h c : Term n) (j : Nat) :
    Proof Δ (.eq (Env.obj (commonFrame k v w z))
      (Env.obj (Nested.Right.moved k v (triggerFrame j w z c h)))) := by
  have moved₀ := Nested.Right.projections (Δ := Δ) k v w
  have moved₁ := Nested.Right.projections (Δ := Δ) k v (triggerFrame j w z c h)
  have e := Env.extendEq (Δ := Δ) false (Nested.Right.moved k v w) (Merge.image k v z)
  have obj := (Proof.conjLeft moved₁).eqTrans (imageList _ _ _ _ _ _ _)
  exact (Proof.conjLeft e).eqTrans
    ((mapTwo .nodeCode (.refl _) (.conjLeft moved₀)).eqTrans obj.symmEq)

def rebind (old : Proof Δ (treeAt k N dst v q table L log f pc w src))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k dst.log dst.board)))
    (obj : Proof Δ (.eq (Env.obj y) (Env.obj (Nested.Right.moved k v w))))
    (num : Proof Δ (SetNumbers.constantAt f (pair (Env.nums (Nested.Right.moved k v w)) (Env.nums y)))) :
    Proof Δ (archived k N table dst.log dst.board L (size L) y (Exit.neg f)
      (valAt k N v pc w src) (retarget k N v q log f pc w y src)) := by
  have caller := Proof.conjLeft (Nested.denial old)
  have walk := Reverse.flipValid (Proof.conjRight (Proof.conjRight (Proof.conjRight caller)))
  have diag := Restore.compose closed walk walk
  have link := Restore.rebind (.refl _) obj diag
  refine Path.Retain.PhysicalReturn.rebuildValid (.conjIntro closed
    (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro ?_ ?_))) old
  · exact SetNumbers.agreement (SetNumbers.negative num)
  · exact .conjIntro (Pass.negate (.conjLeft link)) (Pass.negate (.conjRight link))

def closed (run : Proof Δ (Batch.Mixed.Linked.post k policy g i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z))) :
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (Ledger.Floyd.boardClosed (snapshot k dst.log dst.board)) := by
  let src := Batch.Mixed.now k policy g (Ordinary.bump 3 i)
  have ret := Proof.conjRight (Proof.conjRight run)
  have fields := Proof.conjRight (Proof.conjRight ret)
  exact Restore.closedAt (Paste.viewEq k (.conjLeft fields) (.conjLeft (.conjRight fields)))
    (.conjLeft (Paste.physical k (archive k src.log) (Shelf.saved z) src.board (trip (header g).budget z)))

def scope (pre : Proof Δ (start k init rest decide scanner a i x table log labels w y shelf ctx xs cs)) :
    Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) (bodyArg x)) := by
  have h₃ := Proof.conjRight (Proof.conjRight (Proof.conjRight pre))
  have h₅ := Proof.conjRight (Proof.conjRight h₃)
  exact .conjLeft (scan (.conjLeft (.conjRight h₅)) (.conjLeft h₅))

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
