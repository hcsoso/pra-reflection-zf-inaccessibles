import TimeTravelZF.BoundaryTableNestedLinkedState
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

def localSite (k : Nat) (scanner : Program 3) (a table pc x w ctx : Term n) (dst : Row n) :=
  Formula.conj (Placement.part table pc x)
    (.conj (Ordinary.entry dst.board (Travel.Funding.depth x))
    (.conj (covered k a x)
    (.conj (Env.live (width k dst.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w)))
    (.conj (Internal.lower dst.grade .one) (TreeScan.provesAt scanner x ctx))))))

def continuation (k : Nat) (scanner : Program 3) (a table z : Term n) (dst : Row n) :=
  let t := note z
  localSite k scanner a table (.unary .succ (counter t)) (Annotation.left t)
    (ProofTree.Context.resume t) (TreeScan.push (source z) (savedCtx z)) dst

def ordinary (old : Proof Δ (Nested.recovered k (header g).budget table
      (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board log bound Y f X z))
    (done : Proof Δ (linked k policy g i z))
    (fact : Proof Δ (SourceLog.rule k scanner a (Annotation.origin (note z)) (source z)
      (Annotation.left (note z)) (Annotation.frame (note z)) (savedCtx z)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note z)))) :
    Proof Δ (continuation k scanner a table z (Batch.Mixed.now k policy g (.unary .succ i))) := by
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let t := note z
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have hold := Proof.conjLeft info
  have reg := Proof.conjLeft (Proof.conjRight info)
  have pin := ordinaryPin (Proof.conjRight (Proof.conjRight info)) nz
  have link := ChoiceBatch.unpack reg
  have id := identifyPage (src := src) hold reg
  have ticket := Proof.conjRight (Proof.conjLeft hold)
  have record := Proof.impElim (Proof.conjLeft (Proof.conjRight ticket)) nz
  have part := Proof.conjRight (Proof.conjRight record)
  have room := Proof.conjRight (Proof.conjRight part)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight done))
  have board := Proof.conjLeft data
  have grade := Proof.conjLeft (Proof.conjRight data)
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  have fuel := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (Proof.conjLeft id)))).eqTrans
    ((pageFuel k (Shelf.saved z)).eqTrans (mapOne .leftCode ctl.symmEq))
  have ent : Proof Δ (Ordinary.entry dst.board (Travel.Funding.depth (Annotation.left t))) :=
    .conjIntro ((mapOne .rightCode ctl).eqTrans pin)
      (replaceBound fuel (reserveEq _) (.conjLeft room))
  have row := Proof.impElim fact nz
  have costs := Proof.conjRight (Proof.conjRight row)
  have live := Paste.boundOf (Merge.leftOrdinary src.board (trip (header g).budget z) link.pivot)
  have obj := Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter t) (Annotation.frame t))
  have env := replaceBound (mapOne (Machine.width k) board).symmEq
    (mapOne .succ (mapTwo (paramCourse Env.peakStep) obj.symmEq (.refl _)))
    (extendBound (withinPrev live) (Proof.conjRight costs))
  have fit := WidthScan.change (.refl _) (mapOne Lists.size obj.symmEq) (Proof.conjLeft (Proof.conjRight row))
  exact .conjIntro (.conjLeft part) (.conjIntro ent (.conjIntro (.conjLeft costs)
    (.conjIntro env (.conjIntro fit (.conjIntro (replaceBound grade.symmEq (.refl _) (withinSelf _))
      (.conjLeft row))))))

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
