import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastAppend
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
namespace Least
namespace Initial
open Ledger.Minimum (entrySlot sizeContext)

def negativeGuards (labels : Term n)
    (tree : Proof Δ (archived k N table p b log bound y (Exit.neg f) x c)) :
    Proof Δ (Synthesis.guards labels (snapshot k p b) c) := by
  let s := snapshot k p b
  have e := Proof.conjLeft tree
  refine .conjIntro (.conjIntro
    ((mapTwo (paramCourse Ledger.Physical.step) e (.refl s)).eqTrans (Ledger.Physical.make _ _ ?_))
    ((mapTwo (paramCourse TreeCheck.step) e (.refl (pair labels s))).eqTrans (TreeCheck.make _ _ ?_)))
    ((mapTwo (paramCourse Deep.step) e (.refl .zero)).eqTrans (Deep.make _ _ ?_))
  · exact .conjIntro (Ledger.Physical.other (by decide) (by decide) (by decide))
      (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))
  · exact .conjIntro (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))
      (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))
  · exact .conjIntro (Truth.denial _ _ _)
      (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))

def atIndex (A : Aux.F) (labels : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w (Ledger.Minimum.contextAt A j) xs cs))
    (pos : Proof Δ (Inputs.inRange (Ledger.Minimum.contextAt A j) i)) :
    Proof Δ (Synthesis.guards labels (snapshot k p b) (Env.get cs i)) := by
  have tree := Proof.conjLeft (Parametric.Checked.take (Inputs.atRow rows pos))
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    have tag := (mapTwo getDefault (Proof.refl (Ledger.Minimum.contextAt A j)) e).eqTrans (Env.first _ _)
    exact negativeGuards labels (Parametric.relabel (.refl _) tag (.refl _) (PRA.under _ tree))
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    have limit := replaceBound (sizeContext A j) (mapOne .succ e) (PRA.under _ pos)
    have lt := replaceBound (predSucc j) (.refl _) (Travel.Birth.predLower limit)
    have tag := (mapTwo getDefault (Proof.refl (Ledger.Minimum.contextAt A j)) e).eqTrans (Inputs.value (entrySlot A lt))
    exact negativeGuards labels (Parametric.relabel (.refl _) tag (.refl _) (PRA.under _ tree))

def ready (A : Aux.F) (labels : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w (Ledger.Minimum.contextAt A j) xs cs)) :
    Proof Δ (Synthesis.ready k N table p b log bound w (Ledger.Minimum.contextAt A j) xs cs labels) := by
  have len := Proof.conjLeft rows
  have size := Proof.conjLeft (Proof.conjRight rows)
  refine .conjIntro rows (.conjIntro (.conjIntro
    (Inputs.build len size (.impIntro ?_)) (Inputs.build len size (.impIntro ?_)))
    (Inputs.build len size (.impIntro ?_)))
  · exact (Ledger.Physical.testEq _ _ _ _).eqTrans
      (.conjLeft (.conjLeft (atIndex A labels (PRA.under _ rows) assumeEq)))
  · exact (TreeCheck.testEq _ _ _ _ _).eqTrans
      (.conjRight (.conjLeft (atIndex A labels (PRA.under _ rows) assumeEq)))
  · exact (Deep.testEq _ _ _).eqTrans (.conjRight (atIndex A labels (PRA.under _ rows) assumeEq))

end Initial
end Least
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
