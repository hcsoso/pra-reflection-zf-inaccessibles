import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularSwap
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

namespace Service
namespace Regular
namespace Refill
open Seal.Regular (question goal overlap)
open Reindex

def argument (y m x : Term n) := tagTerm 3 (pair y (evidencePair m x))

def witness (w y m x c : Term n) :=
  let v := Env.extended false w y
  let f := joinCode 1 .zero (plus .zero .one)
  let g := Exit.neg (Seal.Regular.overlap .zero)
  let body := TreeScan.node (Cert.header (joinCode 9 f g) (evidencePair m x) v .zero)
    (Depth.atom v f m) (swappedTree w y x c)
  TreeScan.node (Cert.header (Seal.Regular.target .zero) (argument y m x) w .zero) body .zero

def positive (k : Nat) (N table p b log bound labels w y m x c : Term n) :=
  let t := witness w y m x c
  Formula.conj (archived k N table p b log bound w goal (argument y m x) t)
    (.conj (Head.guards labels (snapshot k p b) t) (Deep.ok t))

def pack (slot : Proof Δ (Travel.slot (Env.obj w) .zero a))
    (old : Proof Δ (archived k N table p b log bound (Seal.Regular.frame a y) (Exit.neg question) x c))
    (self : Proof Δ (Travel.Agreement.agrees (snapshot k p b) y y))
    (mem : Proof Δ (membership labels (snapshot k p b) y a m)) :
    Proof Δ (positive k N table p b log bound labels w y m x c) := by
  let v := Env.extended false w y
  let f : Term n := joinCode 1 .zero (plus .zero .one)
  have reps := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have left := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  have succ := (addSucc (Δ := Δ) .zero .zero).eqTrans (mapOne .succ (addZero _))
  have right := ((mapTwo getDefault reps succ).eqTrans (Env.next _ _ _)).eqTrans (Inputs.value slot)
  have edge := TriggerDraw.shiftEdge left.symmEq right.symmEq (Proof.conjLeft mem)
  have fact := Ledger.Facts.changeMember left.symmEq right.symmEq (Proof.conjRight mem)
  have lit : Proof Δ (archived k N table p b log bound v f m (Depth.atom v f m)) :=
    Parametric.make (.conjIntro (Nested.positive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))
  have neg := swap slot old
  have guards := Cutting.guards (Δ := Δ) labels (snapshot k p b) v (Seal.Regular.overlap .zero) x (repack (Cert.pointer c))
  have body := Nested.combine .zero lit neg
  have tree := Nested.packObject (y := w) .zero .zero self body
  refine .conjIntro (Parametric.relabel (.refl _) (Seal.Regular.targetEq 0).symmEq (.refl _) tree)
    (.conjIntro (.conjIntro (Ledger.Physical.object (Ledger.Physical.combine ?_ (.conjLeft guards)))
      (TreeCheck.object (TreeCheck.combine ?_ (.conjRight guards))))
      (Deep.object (Deep.combine ?_ (Deep.leaf (by decide) (Truth.denial _ _ _)))))
  · exact Ledger.Physical.leaf (by decide) (Ledger.Physical.membership edge)
  · exact TreeCheck.leaf (by decide) (Ledger.memberEntry (.conjLeft (.conjRight edge)) fact)
  · exact Deep.graphLeaf (by decide)

end Refill
end Regular
end Service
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
