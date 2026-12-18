import TimeTravelZF.BoundaryTableNestedLinkedBookCollection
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
open Support.Check.Origin (colHole collectionGrades collectionKey unbind openNeg)

def funded (k : Nat) (N p b x ctx cs : Term n) :=
  let z := ticket x ctx cs
  let cap := Merge.cap (trip N z)
  let c := matrixAt x
  Formula.conj (ChoiceBatch.linked k N p b (keyDot (note z)) (markDot (note z))
    (Shelf.saved z) (Annotation.origin (note z)) (levelAt z) (Shelf.first z)
    (Shelf.second z) (amountAt z) (historyA z) (historyB z))
    (.conj (Internal.lower N (required (target x)))
    (.conj (Internal.lower (amountAt z) (.unary .succ (required (target x))))
    (.conj (Internal.lower cap (required (target x)))
    (.conj (Internal.lower cap (.unary .succ (required (colHole (firstArg x) c))))
      (Internal.lower cap (Support.Check.Origin.charge c))))))

def reserve (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (Safe.valid k N p b labels log))
    (info : Proof Δ (facts w ctx x)) :
    Proof Δ (funded k N p b x ctx cs) := by
  have deny := Proof.conjRight (Proof.conjRight info)
  have link := Selected.funds old deny
  have cap := strictCap N (ticket x ctx cs) (Proof.conjRight link)
  have top := replaceBound (.refl _) (mapOne gradeCode
    (collectionKey (Δ := Δ) (firstArg x) (matrixAt x))) (withinSelf _)
  have hole := openNeg (unbind top)
  have matrix := Proof.conjRight (collectionGrades cap)
  have cost := Support.Check.Origin.Weight.credit TriggerKeys.swapFirst
    (Proof.conjLeft (Proof.conjRight info)) matrix
  exact .conjIntro (.conjLeft link) (.conjIntro (originalCost old safe deny)
    (.conjIntro (.conjRight link) (.conjIntro cap (.conjIntro (extendBound cap (incBound hole)) cost))))

def startLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
    (.conj (facts w ctx x) (.conj (nonzeroTerm (Annotation.left (note (ticket x ctx cs))))
      (funded k (header g).budget src.log src.board x ctx cs))))

def startProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (startLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  have en : Proof (E :: P :: Δ) E := .logical (.premise .zero)
  have keys := Proof.impElim (Proof.impElim (checked a i table pc x log labels w shelf ctx xs cs next) h) en
  have ready := Proof.conjLeft h
  have cur := Proof.conjLeft (Proof.conjLeft ready)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  exact .impIntro (.impIntro (.conjIntro (.conjLeft keys) (.conjIntro (.conjRight keys)
    (reserve rows safe (.conjLeft keys)))))

def startInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (startLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact startProof _ _ _ _ _ _ _ _ _ _ _ _ _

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
