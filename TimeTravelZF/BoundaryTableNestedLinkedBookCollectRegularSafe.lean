import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularAdmit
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
open Seal.Regular (question depsCtx stash)
open Cert.Vault.Special.Mixed (item guarded)

def notSet (tag : Proof Δ (.eq (fst (Annotation.frame t)) .one)) :
    Proof Δ (SetLog.applies (Links.target t r)).neg := by
  let H := SetLog.applies (Links.target t r)
  have h := SetLog.shape (branchAssumption (Δ := Δ) H)
  have selector := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have eq : Proof Δ (.eq (Support.Check.which (Annotation.frame t)) .zero) :=
    (mapOne .leftCode ((mapOne .pred tag).eqTrans (predSucc .zero))).eqTrans leftZero
  have no : ∀ b : Nat, 0 ≠ b →
      Proof (H :: Δ) (Formula.eq (Support.Check.which (Annotation.frame t)) (.numeral b)).neg := by
    intro b hb
    exact .impIntro (.impElim (Anchor.distinct 0 b hb) ((PRA.under _ (PRA.under _ eq.symmEq)).eqTrans assumeEq))
  exact .impIntro (.impElim (no 5 (by decide)) (.impElim (.impElim selector
    (no 3 (by decide))) (no 4 (by decide))))

def guard (tag : Proof Δ (.eq (fst (Annotation.frame t)) .one))
    (reg : Proof Δ (Transfer.Dest.regular t r))
    (paid : Proof Δ (Internal.lower (Travel.credit (Annotation.pivot t)) (required (sourceF r)))) :
    Proof Δ (guarded Seal.Back.replayGate (Annotation.frame t) (Links.target t r)) := by
  have pass := Seal.Regular.Gate.write (Links.number r) (Annotation.origin t) (counter t)
    (Annotation.left t) (Annotation.deps t) (Links.notes r) (children r) reg
  have all := Minimum.Gate.fallbackPass Minimum.Gate.catalog (SetLog.fallback pass)
  have check := (fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (Links.notes r) (children r)).intro paid all
  exact .conjIntro (positiveOf (replaceBound tag.symmEq (.refl _) (withinSelf .one))) check

def cap (k : Nat) (a : Term n) :
    Proof Δ (Internal.lower (header (SourceBudget.input k a)).budget (.numeral 2)) :=
  replaceBound (readRoot k (.unary (SourceBudget.fuel k) a) a).budget.symmEq (.refl _)
    (Ordinary.liftBy 2 (fitOfGap (zeroAdd _)))

def extendSafe (prev : Proof Δ (Safe.valid k N p b labels log))
    (budget : Proof Δ (Internal.lower N (.numeral 2)))
    (ok : Proof Δ (admitted k N log a y d m src)) :
    Proof Δ (Safe.valid k N p b labels
      (Cutting.extended k N .zero question .zero log (Seal.Regular.frame a y) (stash d m) depsCtx src)) := by
  let t := Cutting.memo k N .zero .zero (Seal.Regular.frame a y) (stash d m) src
  let r := reference log question depsCtx .zero .zero
  have pivot := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t)))))))
  have credit := leftField (rightField (rightField pivot))
  have reg := Proof.conjRight (Proof.conjRight ok)
  have tag := Proof.conjLeft (Proof.conjRight ok)
  have pay := replaceBound credit.symmEq (mapOne .succ (mapOne gradeCode (Proof.conjLeft reg).symmEq))
    (Seal.Regular.paid budget)
  exact Safe.service prev (.conjLeft ok) (guard tag reg pay) (notSet (r := r) tag)

def extendSource (r : Term n) (old : Proof Δ (SourceLog.holds k scanner a log))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (SourceLog.holds k scanner a (Travel.snoc log (Links.target t r))) :=
  SourceLog.service old zero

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
