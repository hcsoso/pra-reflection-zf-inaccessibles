import TimeTravelZF.BoundaryTableNestedLinkedBookAppend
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

def preserve (grow : Ledger.Extends (rise labels) (rise L))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p u)))
    (src : Proof Δ (Shelf.valid k N table p u log bound w ctx xs cs))
    (old : Proof Δ (checks labels (snapshot k p u) ctx xs cs)) :
    Proof Δ (checks L (snapshot k P u) ctx xs cs) := by
  let s := snapshot k p u
  let t := snapshot k P u
  have pre : Ledger.Stay.Prefix (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact fun h => (mapTwo Lists.lookup (Saved.sameDots _ _ _ _) (.refl _)).eqTrans h
  have move : Ledger.Seal.Geometry.Moves (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact Ledger.Seal.Geometry.Moves.board ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)
  have retain : Ledger.PacketPhysicalRows.Raised s t :=
    fun h => Ledger.Physical.liftEntry move.same move.edge h
  exact .conjIntro (Ledger.PacketPhysicalRows.rows retain src (.conjLeft old))
    (Ledger.PacketStay.rows pre grow src sync (.conjRight old))

def grow (extension : ∀ {A : Formula n} {j x : Term n},
      Proof (A :: Δ) (Travel.slot p j x) → Proof (A :: Δ) (Travel.slot P j x)) (growLabels : Ledger.Extends (rise labels) (rise L))
    (sizeEq : Proof Δ (.eq (size labels) (size p))) (pages : Proof Δ (Identity.archive k p))
    (store : Proof Δ (Store.holds k N table p log shelf))
    (old : Proof Δ (holds k labels p log shelf)) :
    Proof Δ (holds k L P log shelf) := by
  apply build
  intro A j lt
  have data := Store.read (PRA.under A store) lt
  have slot := Inputs.available (Proof.conjLeft data)
  have board := Identity.page (PRA.under A pages) slot
  have pos : Proof (A :: Δ) (Inputs.inRange p .zero) :=
    extendBound (Grid.inside slot) (incBound (fitOfGap (zeroAdd _)))
  have sync := syncSaved (PRA.under A sizeEq) pos board
  have next := preserve (P := P) growLabels sync (Proof.conjRight data) (read (PRA.under A old) lt)
  exact Tail.change (Paste.viewEq k (.refl P) (Inputs.value (extension slot))) next

def pushPage (b f : Term n)
    (sizeEq : Proof Δ (.eq (size labels) (size p))) (pages : Proof Δ (Identity.archive k p))
    (store : Proof Δ (Store.holds k N table p log shelf))
    (old : Proof Δ (holds k labels p log shelf)) :
    Proof Δ (holds k (savedPage labels f) (savedPage p b) log shelf) := by
  refine grow (fun {_ _ _} h => Travel.Birth.old (Source.cell b .zero) h) ?_ sizeEq pages store old
  rw [riseSaved]
  exact fun h => Travel.Birth.old (Source.cell (rise f) .zero) h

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
