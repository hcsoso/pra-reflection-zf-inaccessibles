import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastOwner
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
open Ledger.Minimum (sizeContext entrySlot)
open Ledger.Minimum.NestedAnswer (liftReceiver lowerReceiver rebase)
open Inputs (inRange bundle)

def moveEntry (A : Aux.F) (u : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound (Ledger.Minimum.frame w j) (Ledger.Minimum.contextAt A l) xs cs))
    (pos : Proof Δ (inRange (Ledger.Minimum.contextAt A l) i)) :
    Proof Δ (Inputs.row (Parametric.Checked.test (Nested.test k)) (configAt k N table p b log bound (Ledger.Minimum.frame w u))
      (Env.get (Ledger.Minimum.contextAt A l) i) (Env.get xs i) (.binary replaceCode (Env.get cs i) (Ledger.Minimum.frame w u))) := by
  have old := Inputs.atRow rows pos
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    have tag := (mapTwo getDefault (Proof.refl (Ledger.Minimum.contextAt A l)) e).eqTrans (Env.first _ _)
    have h := Parametric.Checked.take (Inputs.change tag (.refl _) (.refl _) (PRA.under _ old))
    have data := readAttached h
    have call := liftReceiver A u (lowerReceiver A (Proof.conjLeft data))
    exact Inputs.change tag.symmEq (.refl _) (.refl _) (changeRow h (.conjIntro call (.conjRight data)))
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    have bound := replaceBound (sizeContext A l) (mapOne .succ e) (PRA.under _ pos)
    have lt := replaceBound (predSucc l) (.refl _) (Travel.Birth.predLower bound)
    have tag := (mapTwo getDefault (Proof.refl (Ledger.Minimum.contextAt A l)) e).eqTrans (Inputs.value (entrySlot A lt))
    have h := Parametric.Checked.take (Inputs.change tag (.refl _) (.refl _) (PRA.under _ old))
    have data := readAttached h
    have call := rebase A u (Ledger.Minimum.NestedAnswer.restore A (Proof.conjLeft data))
    exact Inputs.change tag.symmEq (.refl _) (.refl _) (changeRow h (.conjIntro call (.conjRight data)))

def retag (cs w u : Term n) := mapped replaceCode cs (Ledger.Minimum.frame w u)

/-- The same list of formulas and physical records works at the next
owner. Rebuild only the proof leaves, in one primitive recursive map. -/
def moveRows (A : Aux.F) (u : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound (Ledger.Minimum.frame w j) (Ledger.Minimum.contextAt A l) xs cs)) :
    Proof Δ (Shelf.valid k N table p b log bound (Ledger.Minimum.frame w u) (Ledger.Minimum.contextAt A l) xs (retag cs w u)) := by
  have len := Proof.conjLeft (Proof.conjRight rows)
  have sz := Proof.conjRight ((Anchor.sizeLaw replaceCode).prove (Δ := Δ) (Anchor.sizeRules _) cs .zero (Ledger.Minimum.frame w u))
  refine Inputs.build (.conjLeft rows) (sz.eqTrans len) (.impIntro ?_)
  let ctx := Ledger.Minimum.contextAt A l
  let i := Inputs.witness (Inputs.inspect (Parametric.Checked.test (Nested.test k))) (size ctx)
    (bundle (configAt k N table p b log bound (Ledger.Minimum.frame w u)) ctx xs (retag cs w u))
  have h : Proof (inRange ctx i :: Δ) (inRange ctx i) := assumeEq
  have slot := Inputs.available (replaceBound (PRA.under _ len.symmEq) (.refl _) h)
  have tree := Inputs.value (mappedSlot replaceCode (Ledger.Minimum.frame w u) slot)
  exact Inputs.change (.refl _) (.refl _) tree.symmEq (moveEntry A u (PRA.under _ rows) h)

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
