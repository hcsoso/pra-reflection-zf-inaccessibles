import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRowKeep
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
namespace RowBatch
open Unary (tracking)
open Path.Retain
open Service.Least.Drawing (moveTrack trackFree)
open Ledger.Seal


open Service.Regular.Refill
open Travel (snoc)

def track (l c i f e : Term n) (h : Proof Δ (tracking k N table p b log bound labels w ctx xs cs)) :
    Proof Δ (tracking k N table (savedPage p b) (afterBirth k N p b c (tag i f e))
      log bound (snoc labels l) w ctx xs cs) := by
  have rest := Proof.conjRight (Proof.conjRight h)
  have len := Refill.sizeStep l b (Proof.conjLeft rest)
  refine .conjIntro (Identity.append N c i f e (.conjLeft h)) (.conjIntro (Clocked.appended _ _)
    (.conjIntro len (.conjIntro
      (Shelf.rows (.conjLeft (.conjRight rest)) (fun hit => Nested.draw c i f e hit)) ?_)))
  refine Unary.transfer (t := Preserve.current k N p b c i f e) h ?_ ?_ ?_
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact fun hit => Preserve.dotSlot _ _ _ _ _ hit
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact ⟨fun hit => (Preserve.directed _ _ _ _ _ _ _ _).edge hit,fun hit => birthEdge _ _ _ _ _ hit⟩
  · exact Ticket.extendOne _ _

def protect (l c i f e : Term n)
    (h : Proof Δ (Unary.tracking k N table p b log bound labels w ctx xs cs))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs)) :
    Proof Δ (Vault.checked k (snoc labels l) (snoc tape .zero)
      (snapshot k (savedPage p b) (afterBirth k N p b c (tag i f e))) w ctx xs cs) := by
  refine Refill.step (t := Preserve.current k N p b c i f e) h ?_ ?_
    (Ticket.extendOne _ _) (Ticket.extendOne _ _) (Vault.longer _ _) old
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact fun hit => Preserve.dotSlot _ _ _ _ _ hit
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact Preserve.directed _ _ _ _ _ _ _ _


def charge (h : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table p (debit b) log labels tape w ctx xs cs) := by
  have bank := Proof.conjRight h
  have left := Proof.conjRight bank
  have right := Proof.conjRight left
  exact .conjIntro (Unary.charge (.conjLeft h)) (.conjIntro (.conjLeft bank)
    (.conjIntro (.conjLeft left) (.conjIntro (.conjLeft right)
      (Refill.charge (.conjLeft h) (.conjRight right)))))

def grow (l c i f e : Term n) (h : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table (savedPage p b) (afterBirth k N p b c (tag i f e)) log
      (snoc labels l) (snoc tape .zero) w ctx xs cs) := by
  have src := Proof.conjLeft h
  have state := Proof.conjLeft src
  have pos := Proof.conjLeft (Proof.conjRight src)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight src))
  have bank := Proof.conjLeft (Proof.conjRight h)
  have left := Proof.conjRight (Proof.conjRight h)
  have right := Proof.conjRight left
  have next := MobilePair.Bank.blank b l len pos (.conjRight state)
    (.conjLeft (.conjRight bank)) (.conjRight (.conjRight bank))
  exact .conjIntro (track l c i f e src)
    (.conjIntro (.conjIntro (Refill.sizeStep .zero b (.conjLeft bank)) next)
    (.conjIntro (Left.ReserveCheck.Tape.blank (.conjLeft left))
      (.conjIntro (Check.Cells.blank (.conjLeft right)) (protect l c i f e src (.conjRight right)))))

def put (c x j : Term n) (h : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table (savedPage p b) (Numerals.put k N p b c x) log
      (savedPage labels (Numerals.label j)) (snoc tape .zero) w ctx xs cs) :=
  moveLabels (extendEq _ _).symmEq (grow (Numerals.label j) c (level k b x)
    .zero (.binary (Machine.insertEdges k) b x) h)

end RowBatch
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
