import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReceive
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLanding
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCarryAll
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

namespace Returning
open Travel.Funding (required)
open Shelf (liveTree liveOwner returnedTree)
open Path.Retain

def ownerMatch (eq : Proof Δ (equalEnv w y))
    (old : Proof Δ (matchAt k w f z dst)) :
    Proof Δ (PhysicalReturn.matchAt (snapshot k dst.log dst.board)
      (Nested.Right.moved k (Shelf.saved z) y) (ProofTree.Context.resume (note z)) f (source z)) := by
  have left := projections (Δ := Δ) k (Shelf.saved z) y
  have right := projections (Δ := Δ) k (Shelf.saved z) w
  have obj := (Proof.conjLeft left).eqTrans
    ((mapTwo (Machine.Trip.slots k) (Proof.conjLeft eq).symmEq (.refl _)).eqTrans (Proof.conjLeft right).symmEq)
  have num := (Proof.conjRight left).eqTrans ((Proof.conjRight eq).symmEq.eqTrans (Proof.conjRight right).symmEq)
  have rel := Proof.conjRight old
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft rel)
    (.conjIntro ((Cert.Vault.Frozen.codeEq num (.refl f)).eqTrans (.conjLeft (.conjRight rel)))
      (Restore.rebind obj (.refl _) (.conjRight (.conjRight rel)))))

def shifted (pages : Proof Δ (.eq P p))
    (out : Proof Δ (.eq B (Merge.output k v b (Travel.fields a d pivot h z))))
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (fit : Proof Δ (Nested.Right.Carry.scope y f))
    (ok : Proof Δ (Head.guards labels (snapshot k p b) c))
    (paid : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot h z)) (required f))) :
    let q := Travel.fields a d pivot h z
    let t := Nested.Right.run k v q c
    Proof Δ (.conj (Nested.Right.ready k N table P B log bound v y f t)
      (Head.guards labels (snapshot k P B) t)) := by
  have tree := Nested.Right.copyTreeInPRA v a d pivot h z old paid
  have guards := Nested.Right.Carry.copy v a d pivot h z old fit ok
  have e := Paste.viewEq k pages out
  exact .conjIntro (Nested.change pages out tree)
    (.conjIntro ((mapTwo (paramCourse Ledger.Physical.step) (.refl _) e).eqTrans (.conjLeft guards))
      ((mapTwo (paramCourse TreeCheck.step) (.refl _) (mapTwo .pairCode (.refl labels) e)).eqTrans (.conjRight guards)))

def delivered (k : Nat) (N table log bound labels ctx cs f : Term n) (dst : Row n) :=
  let t := liveTree k N ctx cs f
  let r := returnedTree k N ctx cs f
  Formula.conj (archived k N table dst.log dst.board log bound (Shelf.target ctx cs f)
    (source (selectedKey ctx cs f)) (ProofTree.Move.proofAt t) r)
    (Head.guards labels (snapshot k dst.log dst.board) r)

def deliver (rows : Proof Δ (Shelf.valid k (header g).budget table (Batch.Mixed.now k policy g i).log
      (Batch.Mixed.now k policy g i).board log bound w ctx xs cs))
    (chk : let src := Batch.Mixed.now k policy g i
           Proof Δ (checks labels (snapshot k src.log src.board) ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (done : Proof Δ (Selected.linked k policy g i (selectedKey ctx cs f)))
    (matched : Proof Δ (matchAt k w f (selectedKey ctx cs f) (Batch.Mixed.now k policy g (.unary .succ i)))) :
    Proof Δ (delivered k (header g).budget table log bound labels ctx cs f
      (Batch.Mixed.now k policy g (.unary .succ i))) := by
  let z := selectedKey ctx cs f
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  have pos := Shelf.select rows hit
  have neg := Proof.conjRight (Shelf.fromContext rows deny)
  have rank := Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjLeft neg)))
  have paid := replaceBound (.refl _) (mapOne .succ rank)
    (Shelf.strictCap (header g).budget z (Nested.surplus (Proof.conjLeft (Shelf.select rows deny))))
  have fit := Nested.Right.Carry.changeScope (w := owner (Inputs.pick ctx cs f)) (g := f)
    (Proof.conjLeft (Proof.conjRight pos)) (.refl _) (Prepare.denyScope rows deny)
  have fields := Proof.conjRight (Proof.conjRight done)
  have pages := Proof.conjLeft fields
  have out := Proof.conjLeft (Proof.conjRight fields)
  have both := shifted pages out (Proof.conjLeft pos) fit
    (labels := labels) (.conjIntro (Ledger.Physical.select (.conjLeft chk) hit)
      (TreeCheck.select (.conjRight chk) hit)) paid
  have eq := Paste.viewEq k pages out
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode eq))
  have diag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))
  have phys := Ledger.Floyd.physicalAt (s := snapshot k dst.log dst.board)
    (len.eqTrans (Paste.sizeEq _ _ _ _ _)) (diag.eqTrans (Paste.diagramEq _ _ _ _ _))
  have id := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight done))))
  have color := Projection.coherent (Prefix.Check.dotsEq (archive k dst.log) k dst.board)
    (mapOne .leftCode (Prefix.Check.graphEq (archive k dst.log) k dst.board)) id
  have rel := ownerMatch (Proof.conjRight pos) matched
  exact .conjIntro (PhysicalReturn.rebuildValid rel (.conjLeft both))
    (transfer phys color rel (.conjLeft both) (.conjRight both))

end Returning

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
