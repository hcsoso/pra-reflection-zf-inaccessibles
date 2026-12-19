import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossIssue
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

def restoreRoofs (b d : Term n) (old : Proof Δ (roofs k N u x r q h)) :
    Proof Δ (roofs k N (Merge.output k u b d) x r q h) := by
  have tail := Proof.conjRight old
  have more := Proof.conjRight tail
  have rows := Proof.conjRight more
  have page := Merge.restoreEq (Δ := Δ) k b d (PairRange.allPairs (controls u)).symmEq
  have marks := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode page))
  have edge := unpackEdge (k := k) (p := Term.zero) (b := Merge.output k u b d)
    (x := x) (y := r) (Paste.keepEdge (archive k .zero) b d (.conjLeft old)
      (Paste.boundOf (.conjLeft tail)) (.conjRight rows))
  exact .conjIntro (.conjLeft edge)
    (.conjIntro (Pages.onBoard page (Merge.keepDot _ _ _ _ (.conjLeft tail)))
      (.conjIntro (Pages.onBoard page (Merge.keepDot _ _ _ _ (.conjLeft more)))
        (.conjIntro (changeMem marks (Merge.keepMark k _ _ _ _ (.conjLeft rows)))
          (.conjRight (.conjRight edge)))))

def restore (b q : Term n) (old : Proof Δ (saved k N u w)) :
    Proof Δ (saved k N (Merge.output k u b q) w) := by
  have ctl := Merge.controlEq (Merge.outputEq (Δ := Δ) k u b q)
  have tail := Proof.conjRight old
  exact .conjIntro (.conjLeft old)
    (.conjIntro (replaceBound (mapOne .leftCode ctl).symmEq (.refl _) (.conjLeft tail))
      (restoreRoofs b q (.conjRight tail)))

def reserved (k : Nat) (N z : Term n) :=
  saved k N (Shelf.saved z) (Annotation.frame (note z))

def land (link : Proof Δ (Selected.linked k policy g i z))
    (old : Proof Δ (reserved k (header g).budget z)) :
    Proof Δ (saved k (header g).budget (Batch.Mixed.now k policy g (.unary .succ i)).board
      (Annotation.frame (note z))) := by
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight link)))
  exact board eq (restore _ _ old)

def restoreLaw (k : Nat) (policy : Program 3) (g i z : Term n) :=
  Formula.imp (Selected.linked k policy g i z) (.imp (reserved k (header g).budget z)
    (saved k (header g).budget (Batch.Mixed.now k policy g (.unary .succ i)).board
      (Annotation.frame (note z))))

def restoreInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (restoreLaw k policy (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact land (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
