import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastProduce
import TimeTravelZF.BoundaryTableRoofLink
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
open Ledger.Minimum (savedFrame question)
open Reindex

def pivotAt (k : Nat) (N p b i : Term n) := Series.Dynamic.boardAt k N p b i
def markAt (k : Nat) (N p b i : Term n) := width k (pivotAt k N p b i)
def clockAt (k : Nat) (N p b i : Term n) := size (Series.Dynamic.pagesAt k N p b i)
def pagesAfter (k : Nat) (N p b i : Term n) := Series.Dynamic.pagesAt k N p b (.unary .succ i)
def boardAfter (k : Nat) (N p b i : Term n) := Series.Dynamic.boardAt k N p b (.unary .succ i)

def physicalPair (N p i : Term n) (free : Proof Δ (.eq (Command.pointer b) .zero)) :
    Proof Δ (pairData k N (pagesAfter k N p b i) (boardAfter k N p b i)
      (Series.Dynamic.point k b i) (markAt k N p b i) (pivotAt k N p b i)
      (Batch.Roofs.tick p i) (clockAt k N p b i)) := by
  have wide := Proof.conjRight (Series.Dynamic.uniform (Δ := Δ) k N p b i)
  have tick := Proof.conjLeft (Batch.Roofs.atTip (Δ := Δ) k N p b i)
  have ptr := (mapOne .rightCode (Batch.Roofs.control k N p b i)).eqTrans free
  have dia := OrdinaryCall.afterDiagonal (Δ := Δ) (archive k (pagesAfter k N p b i))
    (Series.Dynamic.nextBoard k N p b i)
  exact .conjIntro (Batch.Roofs.link _ _ _ _ _) (.conjIntro wide (.conjIntro wide
    (.conjIntro tick (.conjIntro ptr dia))))

def stackInput (k : Nat) (A : Aux.F) (N table p b log w i j xs cs : Term n) :=
  Formula.conj (.eq (Command.pointer b) .zero)
    (.conj (Env.live (width k b) (Env.obj w))
      (.conj (DiagonalRead.accepts (size (Env.obj (savedFrame j w))) (question A))
        (.conj (Internal.lower N (required (Ledger.Minimum.goal A)))
          (Shelf.valid k N table (pagesAfter k N p b i) (boardAfter k N p b i) log (size log)
            (Ledger.Minimum.frame w j) (Ledger.Minimum.contextAt A j) xs cs))))

def stackOutput (k : Nat) (A : Aux.F) (N table p b log labels w i j xs cs : Term n) :=
  produced k A N table (pagesAfter k N p b i) (boardAfter k N p b i) log labels w j xs cs
    (Series.Dynamic.point k b i) (markAt k N p b i) (pivotAt k N p b i)
    (Batch.Roofs.tick p i) (clockAt k N p b i)

/-- The physical offset and the logical index are independent. -/
def atOffset (A : Aux.F) (labels : Term n)
    (h : Proof Δ (stackInput k A N table p b log w i j xs cs)) :
    Proof Δ (stackOutput k A N table p b log labels w i j xs cs) := by
  have len := fitOfGap (Proof.refl (Δ := Δ) (Series.Dynamic.point k b i))
  have env := Env.enlarge (Proof.conjLeft (Proof.conjRight h)) len
  have live := Env.liveMap (Proof.conjLeft (Env.unpack (Proof.refl (savedFrame j w)))) env
  exact produce A labels (.conjIntro (physicalPair N p i (.conjLeft h))
    (.conjIntro live (.conjRight (.conjRight h))))

def offsetLaw (k : Nat) (A : Aux.F) (N table p b log labels w i j xs cs : Term n) :=
  Formula.imp (stackInput k A N table p b log w i j xs cs)
    (stackOutput k A N table p b log labels w i j xs cs)

def offsetInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (offsetLaw k A (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (atOffset A _ (.logical (.premise .zero)))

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
