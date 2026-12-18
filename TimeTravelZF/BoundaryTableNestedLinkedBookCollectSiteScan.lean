import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularSite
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
namespace Route
open Travel.Funding (terminal)
variable {other alternate fallback : Program 3} {next : Term n}

namespace Unified
open TreeScan.Library (startAt address catalogue lookup)
open TreeScan.Library.Encode (raw exactAddress)
open Lowering (cellP)

def reached (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) (a i x : Term n) :=
  let E := emitAt k (send k other rest)
  let D := update k (respond k alternate fallback)
  let j := Term.unary .succ (.unary .succ i)
  Formula.conj (.imp (WidthScan.atom 20 x) (Book.passedAt k init E D a (.unary .succ j)))
    (.imp (WidthScan.atom 26 x) (Book.passedAt k init E D a j))

def exclude (s j : Nat) (p γ l r : Program 2)
    (eq : Proof Δ (.eq x (val (cellP s (Lowering.fixed j p) γ l r))))
    (ne : j ≠ 20) (ne' : j ≠ 26) :
    Proof Δ (reached k init other rest alternate fallback a i x) := by
  have e := eq.eqTrans (TreeScan.Library.Encode.cell s
    (TreeScan.Library.Encode.tag j (TreeScan.Library.Encode.ident p))
    (TreeScan.Library.Encode.ident γ) (TreeScan.Library.Encode.ident l) (TreeScan.Library.Encode.ident r))
  have op : Proof Δ (WidthScan.atom j x) :=
    (mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred e)))))).eqTrans (WidthScan.tag _ _ _ _ _ _)
  exact .conjIntro (WidthScan.other op ne) (WidthScan.other op ne')

set_option maxHeartbeats 1600000 in
def atSite {siteId : Nat} {path : List Bool} (lt : siteId < 13)
    (old : Proof Δ (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (eq : Proof Δ (.eq x (TreeScan.Library.address (siteId,path))))
    (z : Site) (h : Reach (startAt siteId) path z) :
    Proof Δ (reached k init other rest alternate fallback a i x) := by
  rcases z with ⟨tree,o,m,Γ⟩
  have e := eq.eqTrans (exactAddress h)
  cases tree
  case regular I J =>
    have done := Proof.conjLeft (regular lt h old deep eq)
    exact .conjIntro (.impIntro (PRA.under _ done)) (.impIntro (PRA.under _ (Inputs.previous done)))
  case least A t =>
    have done := Proof.conjLeft (fire lt h old deep eq)
    have shape := e.eqTrans (TreeScan.Library.Encode.cell 0 (TreeScan.Library.Encode.tag 26
      (TreeScan.Library.Encode.ident _)) (TreeScan.Library.Encode.ident _)
      TreeScan.Library.Encode.zero TreeScan.Library.Encode.zero)
    exact .conjIntro (WidthScan.other (Opcode.opcode shape) (by decide))
      (.impIntro (PRA.under _ done))
  all_goals
    simp only [TreeScan.Library.Encode.code] at e
    exact exclude _ _ _ _ _ _ e (by decide) (by decide)

end Unified
end Route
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
