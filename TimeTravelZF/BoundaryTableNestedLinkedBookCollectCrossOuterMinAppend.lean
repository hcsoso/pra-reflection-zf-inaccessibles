import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinRetag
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



namespace Journal
open Service.Least.Initial (enlarged retag rootTrees)
open Ledger.Minimum (appendAligned trial)
open ProofTree.Context (base)

def guardRow (G : TagReturn.Guard)
    (h : Proof Δ (Check.Cells.tree G s w f x c)) :
    Proof Δ (Inputs.row (Parametric.Checked.test G.op) (ProofTree.Context.base .zero .zero s .zero w) f x c) := by
  have e := (Parametric.ownerEq h).symmEq
  have z := mapOne bindings e
  exact Parametric.Checked.give (.conjIntro (Parametric.relabel e (.refl _) (.refl _) h)
    (.conjIntro (mapOne .leftCode z) (mapOne .rightCode z)))

def mobile (h : Proof Δ (Lower.safeTree k labels tape s w f x c)) :
    Proof Δ (Inputs.row (Vault.test k) (Vault.params labels tape s) f x c) :=
  (Vault.testEq _ _ _ _ _ _ _).eqTrans (.conjLeft h)

def seed (A : Aux.F) (s w labels tape x : Term n)
    (allow : Proof Δ (Refill.allowed k (Cert.pointer c))) :
    Proof Δ (Vault.checked k labels tape s (Minimum.frame w .zero) (Minimum.contextAt A .zero)
      (TreeScan.push x .zero) (rootTrees A w x c)) := by
  let y := Minimum.frame w .zero
  have empty : Proof Δ (Vault.checked k labels tape s y .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _) (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  have h := Lower.deny (labels := labels) (tape := tape) s y (Minimum.liftedGoal A) x allow
  exact Scan.retag (.refl _) (.refl _) (Minimum.zeroContext A) (.refl _) (.refl _)
    (Vault.includeHead empty (.conjLeft h) (.conjLeft (.conjRight h)) (.conjRight (.conjRight h)))

def advance (A : Aux.F) (u x : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound (Minimum.frame w j)
      (Minimum.contextAt A j) xs cs))
    (old : Proof Δ (Vault.checked k labels tape s (Minimum.frame w j)
      (Minimum.contextAt A j) xs cs))
    (allow : Proof Δ (Refill.allowed k (Cert.pointer c))) :
    Proof Δ (Vault.checked k L H t (Minimum.frame w u) (Minimum.contextAt A (.unary .succ j))
      (Travel.snoc xs x) (Service.Least.Initial.enlarged A w j u cs x c)) := by
  let y := Minimum.frame w u
  have fresh := Lower.deny (labels := L) (tape := H) t y (trial A j) x allow
  refine Scan.retag (.refl _) (.refl _) (Minimum.nextContext A j) (.refl _) (.refl _) ?_
  exact .conjIntro (appendAligned
    (retagAll (L := L) (H := H) (t := t) A u (fun h => mobile h) rows old) (mobile fresh))
    (.conjIntro (appendAligned
      (retagAll (L := L) (H := H) (t := t) A u
        (fun h => guardRow Left.ReserveCheck.packetGuard (.conjLeft (.conjRight h))) rows old)
      (guardRow Left.ReserveCheck.packetGuard (.conjLeft (.conjRight fresh))))
      (appendAligned (retagAll (L := L) (H := H) (t := t) A u
        (fun h => guardRow (Check.packetGuard k) (.conjRight (.conjRight h))) rows old)
        (guardRow (Check.packetGuard k) (.conjRight (.conjRight fresh)))))

end Journal
end LeastLeaf
end Numeric
end Outer
end Vault
end Cross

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
