import TimeTravelZF.CertificateSessionBranchFiles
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

def physicalReturn (k : Nat) (g z : Term n) (src dst : Row n) :=
  let ref := Insertion.callRow k (header g) src (keyDot (note z)) (markDot (note z))
    (Shelf.saved z) (Annotation.origin (note z)) (levelAt z) (Shelf.first z)
    (Shelf.second z) (amountAt z) (historyA z) (historyB z)
  Formula.conj (Batch.safe k (header g) dst)
    (.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade .one) (.eq dst.tape ref.tape))))


def arriveRows {beforeRow afterRow : Row n} (old : Proof Δ (Nested.recovered k (header g).budget table
      (beforeRow).log (beforeRow).board log bound Y f X z))
    (eq : Proof Δ (equalEnv w Y))
    (done : Proof Δ (Selected.physicalReturn k g z beforeRow afterRow))
    (hit : Proof Δ (pointsTo L (size L) (source z) (note z) (refAt (fst z))))
    (tail : Proof Δ (stored k (header g).budget table
      (afterRow).log L shelf z)) :
    let dst := afterRow
    Proof Δ (.conj (matchAt k w f z dst)
      (contextAt k (header g).budget table L shelf z dst)) := by
  let src := beforeRow
  let dst := afterRow
  have result := Proof.conjRight done
  have pages := Proof.conjLeft result
  have out := Proof.conjLeft (Proof.conjRight result)
  have info := Proof.conjRight (Proof.conjRight old)
  have page := Proof.conjRight info
  have hold := Proof.conjLeft page
  have reg := Proof.conjLeft (Proof.conjRight page)
  have clock := Proof.conjLeft info
  have loc := locate (src := src) (dst := dst) hold reg clock hit pages
  have rows := returnRows (src := src) (dst := dst) hold reg pages out
  have identity : Proof Δ (equalEnv w w) := .conjIntro (.refl _) (.refl _)
  have matched := Restore.matchOwners (Paste.viewEq k pages out) (.conjLeft old) eq identity rows
  have rel := Shelf.resumeFrame (counter (note z)) (Proof.conjRight matched)
  have enough := Shelf.increase (withinPrev (Proof.conjLeft hit)) tail
  have anchored := Shelf.rows enough (fun h => Nested.change (PRA.under _ pages.symmEq)
    (PRA.under _ loc.symmEq) h)
  refine .conjIntro (.conjIntro (.conjLeft matched) rel)
    (Shelf.reframe (ProofTree.Context.branchEnv _ _) ?_)
  exact Shelf.rows anchored (fun h => Nested.change (PRA.under _ pages) (PRA.under _ out)
    (Nested.restore _ _ _ _ _ _ h))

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
