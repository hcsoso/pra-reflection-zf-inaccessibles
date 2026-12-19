import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossVaultTransport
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
variable {Y X : Term n}
def thawAt (old : Proof Δ (Nested.recovered k (header g).budget table
      (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board log bound Y f X z))
    (done : Proof Δ (Selected.linked k policy g i z))
    (hit : Proof Δ (pointsTo L (size L) (source z) (note z) (refAt (fst z))))
    (tail : Proof Δ (Shelf.stored k (header g).budget table
      (Batch.Mixed.now k policy g (.unary .succ i)).log L shelf z))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy g (.unary .succ i)).log)))
    (pagesOk : Proof Δ (Identity.archive k (Batch.Mixed.now k policy g (.unary .succ i)).log))
    (guard : Proof Δ (storedChecks k (Batch.Mixed.now k policy g (.unary .succ i)).log L shelf labels z))
    (cells : Proof Δ (Scan.stored k labels tape (Batch.Mixed.now k policy g (.unary .succ i)).log L shelf z)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (checked k labels tape (snapshot k dst.log dst.board) (ProofTree.Context.resume (note z)) (savedCtx z) (savedXs z) (savedTrees shelf z)) := by
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  have result := Proof.conjRight (Proof.conjRight done)
  have pages := Proof.conjLeft result
  have out := Proof.conjLeft (Proof.conjRight result)
  have info := Proof.conjRight (Proof.conjRight old)
  have page := Proof.conjRight info
  have hold := Proof.conjLeft page
  have reg := Proof.conjLeft (Proof.conjRight page)
  have clock := Proof.conjLeft info
  have loc := locate (src := src) (dst := dst) hold reg clock hit pages
  have prev := (ChoiceBatch.unpack reg).past
  have slot := (mapTwo Lists.lookup pages (.refl _)).eqTrans prev
  have board := Identity.page pagesOk slot
  have pos : Proof Δ (Inputs.inRange dst.log .zero) :=
    extendBound (Grid.inside slot) (incBound (fitOfGap (zeroAdd _)))
  have sync := syncSaved len pos board
  have s := Shelf.rows tail (P := dst.log) (V := Shelf.saved z) (L := L) (H := address z)
    (fun h => Nested.change (.refl _) (PRA.under _ loc.symmEq) h)
  have a := Tail.change (Paste.viewEq k (Proof.refl dst.log) loc.symmEq) guard
  have c := Scan.retag (Paste.viewEq k (Proof.refl dst.log) loc.symmEq) (.refl _) (.refl _) (.refl _) (.refl _) cells
  exact Scan.retag (Paste.viewEq k (.refl dst.log) out) (.refl _) (.refl _) (.refl _) (.refl _)
    (thaw _ _ _ _ _ _ (ProofTree.Context.branchEnv _ _) sync s a c)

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
