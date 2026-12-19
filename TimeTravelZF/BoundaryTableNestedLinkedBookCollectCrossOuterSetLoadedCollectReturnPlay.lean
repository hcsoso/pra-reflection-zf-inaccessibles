import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnGeometry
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)

def route (k : Nat) (policy : Program 3) (g i w H : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let j := Term.unary .succ i
  let mid := Batch.Mixed.now k policy g j
  let t := width k (debit src.board)
  let r := prior w
  Formula.conj (Batch.Mixed.atRoof k policy g i)
    (.eq (Batch.Mixed.action k policy g j)
      (Batch.Mixed.original (issueTravel k mid.log mid.board (Sequence.Journey.addr r (rep w) t r) H)))

def result (k : Nat) (policy : Program 3) (g i w H : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let j := Ordinary.bump 2 i
  let dst := Batch.Mixed.now k policy g j
  let r := prior w
  let t := width k (debit src.board)
  Formula.conj (Inputs.passes (Batch.Mixed.check k policy) j g)
    (.conj (Batch.Mixed.active k policy g j)
    (.conj (.eq dst.log (savedPage src.log (debit src.board)))
    (.conj (.eq dst.board (joined k (header g).budget src.log src.board w))
    (.conj (.eq dst.grade H)
      (.eq dst.tape (firstTape k (Series.tapeAt k src.tape .zero 1) r (rep w) t r))))))

def play (pass : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i g))
    (active : Proof Δ (Batch.Mixed.active k policy g i))
    (old : Proof Δ (reserve k (header g).budget (Batch.Mixed.now k policy g i).board w))
    (cmd : Proof Δ (route k policy g i w H))
    (cap : Proof Δ (Internal.lower (header g).budget (.unary .succ H)))
    (le : Proof Δ (Internal.lower (Batch.Mixed.now k policy g i).grade H)) :
    Proof Δ (result k policy g i w H) := by
  let src := Batch.Mixed.now k policy g i
  let j := Term.unary .succ i
  let mid := Batch.Mixed.now k policy g j
  let N := (header g).budget
  have paid := positiveOf (extendBound cap (incBound (fitOfGap (zeroAdd _))))
  have first := Batch.Mixed.roofRun pass active (.conjLeft cmd) (positiveOf (.conjLeft old))
  have rows := Proof.conjRight (Proof.conjRight first)
  have ep : Proof Δ (.eq mid.log (savedPage src.log (debit src.board))) := .conjLeft rows
  have eb : Proof Δ (.eq mid.board (Return.now k N src.log (debit src.board))) := .conjLeft (.conjRight rows)
  have ctrl := Proof.conjRight (Proof.conjRight rows)
  have guard := Cross.transport ep eb (guards src.log paid old)
  have step := Cross.travel (.conjLeft first) (.conjLeft (.conjRight first)) (.conjRight cmd) guard
    (replaceBound guard.full.symmEq (.refl _) cap)
    (replaceBound (Proof.conjLeft ctrl).symmEq (.refl _) le)
  have out := Proof.conjRight (Proof.conjRight step)
  have boardEq := Proof.conjLeft (Proof.conjRight out)
  have tl := Proof.conjRight (Proof.conjRight out)
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjLeft (.conjRight step))
    (.conjIntro ((Proof.conjLeft out).eqTrans ep)
      (.conjIntro (boardEq.eqTrans (mapThree (Machine.Trip.pasteCode k) (.refl _) eb (.refl _)))
        (.conjIntro (.conjLeft tl) ((Proof.conjRight tl).eqTrans
          (mapTwo (game k).snoc (.conjLeft (.conjRight ctrl)) (.refl _)))))))


def afterLink (link : Proof Δ (Selected.linked k policy (SourceBudget.input k a) i z))
    (old : let g := SourceBudget.input k a
           Proof Δ (reserve k (header g).budget (Batch.Mixed.now k policy g (.unary .succ i)).board w))
    (cmd : Proof Δ (route k policy (SourceBudget.input k a) (.unary .succ i) w .one)) :
    Proof Δ (result k policy (SourceBudget.input k a) (.unary .succ i) w .one) := by
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight link))))
  exact play (.conjLeft link) (.conjLeft (.conjRight link)) old cmd
    (replaceBound (readRoot k (.unary (SourceBudget.fuel k) a) a).budget.symmEq (.refl _)
      (Ordinary.liftBy 2 (fitOfGap (zeroAdd _))))
    (replaceBound grade.symmEq (.refl _) (withinSelf _))

end CounterReturn
end Collect
end Permit
end Loaded
end SetBirth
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
