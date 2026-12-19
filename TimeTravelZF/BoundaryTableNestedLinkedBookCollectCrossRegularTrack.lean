import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularWitness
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain

def step (h : Proof Δ (Unary.tracking k N table p b log bound labels w ctx xs cs))
    (pre : Ledger.Stay.Prefix (rise (snapshot k p b)) (rise t))
    (move : Track.Batch.Directed (rise (snapshot k p b)) (rise t))
    (grow : Ledger.Extends (rise labels) (rise L))
    (more : Ledger.Extends (rise tape) (rise H))
    (len : Proof Δ (Internal.lower (size H) (size tape)))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs)) :
    Proof Δ (Vault.checked k L H t w ctx xs cs) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  exact Vault.moveRows pre grow move more len (.conjIntro (.refl _) (.refl _))
    (.conjLeft data) (Unary.synced h) (.conjRight (.conjRight data)) old

def charge (h : Proof Δ (Unary.tracking k N table p b log bound labels w ctx xs cs))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs)) :
    Proof Δ (Vault.checked k labels tape (snapshot k p (debit b)) w ctx xs cs) := by
  refine step (t := Preserve.paid k p b) h ?_ ?_ (fun hit => hit) (fun hit => hit) (withinSelf _) old
  · rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact fun hit => Preserve.debitDot hit
  · rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact Preserve.debitDirected _ _ _

def draw (c i f e : Term n)
    (h : Proof Δ (Unary.tracking k N table p b log bound labels w ctx xs cs))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs)) :
    Proof Δ (Vault.checked k (snoc labels .zero) (snoc tape .zero)
      (snapshot k (savedPage p b) (afterBirth k N p b c (tag i f e))) w ctx xs cs) := by
  refine step (t := Preserve.current k N p b c i f e) h ?_ ?_
    (Ticket.extendOne _ _) (Ticket.extendOne _ _) (Vault.longer _ _) old
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact fun hit => Preserve.dotSlot _ _ _ _ _ hit
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact Preserve.directed _ _ _ _ _ _ _ _

def bothPages (step₀ : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (src : let r := Batch.Mixed.now k policy g i
           Proof Δ (Unary.tracking k (header g).budget table r.log r.board log bound labels w ctx xs cs))
    (old : let r := Batch.Mixed.now k policy g i
           Proof Δ (Vault.checked k labels tape (snapshot k r.log r.board) w ctx xs cs)) :
    let r := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let u := Series.body k (header g).budget r.log (debit r.board) .zero 1
    let checks := fun b => Vault.checked k (padLabels labels 2) (padLabels tape 2)
      (snapshot k dst.log b) w ctx xs cs
    Proof Δ (.conj (checks u) (checks dst.board)) := by
  let r := Batch.Mixed.now k policy g i
  let b := debit r.board
  let u := Series.body k (header g).budget r.log b .zero 1
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  have paid := Unary.charge src
  have first := draw (Series.flag 0) .zero .one (.binary (Machine.upperEdges k) b .zero) paid (charge src old)
  have mid := Unary.roofs 1 paid
  have second := draw (Series.flag 1) .zero .one (.binary (Machine.upperEdges k) u .zero) mid first
  have fields := Proof.conjRight (Proof.conjRight step₀)
  have pages := Proof.conjLeft fields
  have board := Proof.conjLeft (Proof.conjRight fields)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight mid))
  exact .conjIntro (Vault.extendPage (P := dst.log) (Ticket.extendOne _ _) (Ticket.extendOne _ _)
    (Vault.longer _ _) (Unary.synced mid) (.conjLeft data) (.conjRight data) first)
    (Scan.retag (Paste.viewEq k pages board) (.refl _) (.refl _) (.refl _) (.refl _) second)

end Refill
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
