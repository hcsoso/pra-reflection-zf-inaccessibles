import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastPrepare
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
open Ledger.Minimum (lowerBody question savedFrame)
open Source.Quote (form)
open Reindex

def questionEq (A : Aux.F) :
    Proof Δ (.eq (Ledger.Minimum.goal A) (tagTerm 11 (joinCode 9 (val (form A)) (Exit.neg (question A))))) :=
  mapTwo .nodeCode (.refl _) (Library.Encode.tag 9 (Library.Encode.join
    (Library.Encode.ident _) (Library.Encode.tag 8 (Library.Encode.tag 11 (Library.Encode.ident _)))))

def budgetAt (A : Aux.F)
    (paid : Proof Δ (Internal.lower N (required (Ledger.Minimum.goal A)))) :
    Proof Δ (Internal.lower N (.unary .succ (required (question A)))) := by
  have root := replaceBound (.refl _) (mapOne gradeCode (questionEq (Δ := Δ) A))
    (withinSelf (.unary gradeCode (Ledger.Minimum.goal A)))
  have body := replaceBound (.refl _) (Denials.binderRank 1 _) root
  exact extendBound paid (incBound (Support.Check.Origin.openNeg (Support.Check.Origin.second body)))

def fits (A : Aux.F) (j : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg (Ledger.Minimum.goal A)))) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj (savedFrame j w))) (question A)) := by
  have opened := Relabel.recodeBoth (questionEq A).symmEq (Prepare.denyScope rows deny)
  have right := Proof.conjRight (Pass.underBoth (Pass.underNumber opened))
  have eq := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame j w)))
  have obj := mapTwo (Lists.transform (.proj 1)) eq (Proof.refl (.one : Term n))
  exact DiagonalRead.certify (Pass.bindings obj obj (Pass.underNeg right))

def gateAt (A : Aux.F) (j w log x z v l a d u xs : Term n) :
    let t := Annotation.encode x z v l a d u .zero .zero (savedFrame j w) xs
    let r := reference log (question A) (Ledger.Minimum.contextAt A j) .zero .zero
    Proof Δ (.conj (.eq (Annotation.left t) .zero)
      (Ledger.Minimum.Gate.matchesRow A (Links.sourceF r) (Annotation.frame t) (Links.context r))) := by
  let t := Annotation.encode x z v l a d u .zero .zero (savedFrame j w) xs
  let r := reference log (question A) (Ledger.Minimum.contextAt A j) .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have left := Annotation.tail (Annotation.tail pivot)
  have frameEq := Annotation.head (Annotation.tail left)
  have nums := (mapOne .rightCode (mapOne bindings frameEq)).eqTrans
    (Proof.conjRight (Env.unpack (Proof.refl (savedFrame j w))))
  have first := (mapOne .leftCode (mapOne .pred nums)).eqTrans (headEq _ _)
  have tail := (mapOne .rightCode (mapOne .pred nums)).eqTrans (tailEq _ _)
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact .conjIntro (Annotation.head left) (.conjIntro (sourceEq _ _ _ _ _)
    (.conjIntro ((mapOne .leftCode frameEq).eqTrans (pairFields.left _ _))
      (.conjIntro (nums.eqTrans (mapTwo .nodeCode first tail).symmEq)
        (ref.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo (Lists.transform Ledger.Minimum.entryCode)
          (mapOne Lists.indices first.symmEq) (.refl _)))))))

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
