import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRoofCommand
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
namespace Drawing
open Cert.Vault.Special.Mixed (item guarded)
open Ledger.Minimum (savedFrame question contextAt)
open Initial (memo newLog)

def notSet (tag : Proof Δ (.eq (fst (Annotation.frame t)) (.numeral 2))) :
    Proof Δ (SetLog.applies (Links.target t r)).neg := by
  let H := SetLog.applies (Links.target t r)
  have h := SetLog.shape (branchAssumption (Δ := Δ) H)
  have selector := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have base : Proof Δ (.eq (pair .zero .zero) .zero) :=
    (PairRange.low (withinSelf .zero)).eqTrans
      ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
  have e := (PairRange.diagonal (Δ := Δ) .zero).eqTrans (mapOne .succ base)
  have head := (mapOne .pred tag).eqTrans ((predSucc .one).eqTrans e.symmEq)
  have eq : Proof Δ (.eq (Support.Check.which (Annotation.frame t)) .zero) :=
    (mapOne .leftCode head).eqTrans (pairFields.left _ _)
  have no : ∀ b : Nat, 0 ≠ b →
      Proof (H :: Δ) (Formula.eq (Support.Check.which (Annotation.frame t)) (.numeral b)).neg := by
    intro b hb
    exact .impIntro (.impElim (Anchor.distinct 0 b hb) ((PRA.under _ (PRA.under _ eq.symmEq)).eqTrans assumeEq))
  exact .impIntro (.impElim (no 5 (by decide)) (.impElim (.impElim selector
    (no 3 (by decide))) (no 4 (by decide))))

def admit {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (row : Proof Δ (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)))
    (paid : Proof Δ (Internal.lower (Travel.credit (Annotation.pivot t)) (required (sourceF r)))) :
    Proof Δ (guarded Seal.Back.replayGate (Annotation.frame t) (Links.target t r)) := by
  have tag := Proof.conjLeft (Proof.conjRight row)
  have pass : Proof Δ (.eq (.unary (Minimum.Gate.code A) (Links.target t r)) .one) := by
    rw [← Minimum.Gate.subst] at row
    exact (Minimum.Gate.equation A _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((Test.correct _ (Minimum.Gate.free A)).give row)
  have all := Minimum.Gate.pass member (SetLog.choose Seal.Regular.Gate.code) pass
  have check := (fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (Links.notes r) (children r)).intro paid all
  exact .conjIntro (positiveOf (replaceBound tag.symmEq (.refl _) (withinNext (withinSelf .one)))) check

def appendSafe {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (x z u a d w j xs : Term n)
    (old : Proof Δ (Safe.valid k N p b labels log))
    (budget : Proof Δ (Internal.lower N (required (Minimum.goal A)))) :
    Proof Δ (Safe.valid k N p b labels
      (newLog k N x z u a d log (savedFrame j w) xs (question A) (Minimum.contextAt A j))) := by
  let t := memo k N x z u a d (savedFrame j w) xs
  let r := reference log (question A) (Minimum.contextAt A j) .zero .zero
  have gate := Initial.gateAt (Δ := Δ) A j w log x z x (Birth.roof a N (Grid.indices x))
    (Birth.roof d N (Grid.indices z)) (Prefix.Check.body k u) (Birth.roof a N (Grid.indices x)) xs
  have row := Proof.conjRight gate
  have pivot := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t)))))))
  have credit := leftField (rightField (rightField pivot))
  have pay := replaceBound credit.symmEq (mapOne .succ (mapOne gradeCode (Proof.conjLeft row).symmEq))
    (withinPrev (Initial.budgetAt A budget))
  exact Safe.service old (.conjLeft gate) (admit (t := t) (r := r) member row pay)
    (notSet (t := t) (r := r) (.conjLeft (.conjRight row)))

def appendRecords (k : Nat) (A : Aux.F) (N p b w i xs : Term n)
    (old : Proof Δ (SourceLog.holds k scanner a log)) :
    Proof Δ (SourceLog.holds k scanner a (Initial.nextLog k A N p b log w i xs)) :=
  SourceLog.service old (.conjLeft (Initial.gateAt A i w log _ _ _ _ _ _ _ xs))

end Drawing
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
