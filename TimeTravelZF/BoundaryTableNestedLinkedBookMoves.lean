import TimeTravelZF.BoundaryTableNestedLinkedBookGrow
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

def addService (N f u b pc w : Term n)
    (len : Proof Δ (.eq (size shelf) (size log)))
    (old : Proof Δ (holds k labels p log shelf)) :
    Proof Δ (holds k labels p (nextLog k N log f u b pc w) (Travel.snoc shelf .zero)) := by
  let t := specialNote k N u b pc w
  let r := specialRef log f
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have eq := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
  exact append len old (retag ((Proof.conjLeft (Proof.conjRight eq)).eqTrans ref)
    ((Proof.conjRight (Proof.conjRight eq)).eqTrans (Annotation.tail fields)) (.refl _)
    (.conjIntro (Ledger.Physical.empty _) (TreeCheck.empty _ _)))

def pairSlot (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (Travel.slot (Batch.Mixed.now k policy g i).log j u)) :
    Proof Δ (Travel.slot (Batch.Mixed.now k policy g (.unary .succ i)).log j u) := by
  let src := Batch.Mixed.now k policy g i
  let b := debit src.board
  let v := Series.body k (header g).budget src.log b .zero 1
  have e := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  exact (mapTwo Lists.lookup e (.refl j)).eqTrans
    (Travel.Birth.old (cell v .zero) (Travel.Birth.old (cell b .zero) old))

def tripleSlot (step : Proof Δ (matchesRow dst (History.Insertion.issue k cfg src x)))
    (old : Proof Δ (Travel.slot src.log j u)) : Proof Δ (Travel.slot dst.log j u) := by
  let b := debit src.board
  let v := History.Insertion.base k cfg.budget src.log b x
  let t := History.Insertion.firstRoof k cfg.budget src.log b x (level k b x)
  exact (mapTwo Lists.lookup (.conjLeft step) (.refl j)).eqTrans
    (Travel.Birth.old (cell t .zero) (Travel.Birth.old (cell v .zero) (Travel.Birth.old (cell b .zero) old)))

def labelsExtend (labels w c : Term n) : Ledger.Extends (rise labels) (rise (labelsAfter labels w c)) := by
  simp only [labelsAfter,padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
  intro Γ i x h
  exact Travel.Birth.keep _ (Travel.Birth.keep _ (Travel.Birth.keep _ (Travel.Birth.keep _
    (Travel.Birth.keep _ (Travel.Birth.keep _ (Travel.Birth.keep _ h))))))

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
