import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularStore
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
open Seal.Regular.Gate (firstRep secondRep)

def keyAt (k : Nat) (src : Row n) (w xs : Term n)
    (pin : Proof Δ (.eq (Command.pointer src.board) (.unary .succ y)))
    (amount : Proof Δ (.eq (Frame.fuel src.board) N)) :
    let t := Cutting.memo k N .zero .zero w xs src
    Proof Δ (Seal.Regular.key (Annotation.page t) (Annotation.pivot t) y) := by
  let b := src.board
  let p := src.log
  let t := Cutting.memo k N .zero .zero w xs src
  have page := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t)))))
  have pivot := Annotation.head (Annotation.tail page)
  have pay := leftField (rightField (rightField pivot))
  have ctl := rightField (rightField (Annotation.head page))
  have paid := Merge.batchPaid (Δ := Δ) k N p (fst b) (parts b) (companions b) (charge b)
    (Command.pointer b) .zero 1
  exact ctl.eqTrans (paid.eqTrans (mapTwo .pairCode (mapOne .pred (amount.eqTrans pay.symmEq)) pin))

def admitted (k : Nat) (N log a y d m : Term n) (src : Row n) :=
  let t := Cutting.memo k N .zero .zero (Seal.Regular.frame a y) (stash d m) src
  let r := reference log question depsCtx .zero .zero
  Formula.conj (.eq (Annotation.left t) .zero)
    (.conj (.eq (fst (Annotation.frame t)) .one) (Transfer.Dest.regular t r))

def admit (log a d m : Term n) (ok : Proof Δ (Regularity.candidate k N src.board y)) :
    Proof Δ (admitted k N log a y d m src) := by
  let t := Cutting.memo k N .zero .zero (Seal.Regular.frame a y) (stash d m) src
  let r := reference log question depsCtx .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have left := Annotation.tail (Annotation.tail pivot)
  have frame := Annotation.head (Annotation.tail left)
  have reps := Proof.conjLeft (Env.unpack frame)
  have first := (mapOne .leftCode (mapOne .pred reps)).eqTrans (headEq _ _)
  have rest := (mapOne .rightCode (mapOne .pred reps)).eqTrans (tailEq _ _)
  have second := (mapOne .leftCode (mapOne .pred rest)).eqTrans (headEq _ _)
  have args := mapTwo .nodeCode first (mapTwo .nodeCode second (.refl .zero))
  have eq := mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl .zero)
    (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode args (.refl .zero))))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have ctl := Proof.conjRight ok
  have key := keyAt k src (Seal.Regular.frame a y) (stash d m) (.conjLeft ctl) (.conjRight ctl)
  exact .conjIntro (Annotation.head left) (.conjIntro (leftField frame)
    (.conjIntro (sourceEq _ _ _ _ _) (.conjIntro (frame.eqTrans eq.symmEq)
      (.conjIntro ref (key.eqTrans (mapTwo .pairCode (.refl _) (mapOne .succ second.symmEq)))))))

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
