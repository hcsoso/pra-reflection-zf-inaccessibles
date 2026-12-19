import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectIssue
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge chargeEdge)
variable {args vals certs origin : Term n} {fallback : Program 3}

def firstPage (k : Nat) (N : Term n) (src : Row n) :=
  Series.body k N src.log (debit src.board) .zero 1

def pairEvidence (k : Nat) (N : Term n) (src dst : Row n) :=
  let b := debit src.board
  pairAtLevel k N dst.log dst.board (width k b) (width k (firstPage k N src))
    (firstPage k N src) .zero (size src.log) (size (savedPage src.log b))

def pairEvidenceOf (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (pin : Proof Δ (.eq (Command.pointer (Batch.Mixed.now k policy g i).board) .zero)) :
    Proof Δ (pairEvidence k (header g).budget (Batch.Mixed.now k policy g i)
      (Batch.Mixed.now k policy g (.unary .succ i))) := by
  let src := Batch.Mixed.now k policy g i
  let N := (header g).budget
  let b := debit src.board
  have fields := Proof.conjRight (Proof.conjRight step)
  have link := ChoiceBatch.register k N src.log b .zero 0 (.conjLeft fields) (.conjLeft (.conjRight fields))
  have next := Series.next (Δ := Δ) k N src.log b .zero 0
  have saved := batchControl (Δ := Δ) k N src.log b .zero 1
  have ctl := saved.eqTrans (controlEq (.refl (debit src.board)))
  exact .conjIntro link (.conjIntro next (.conjIntro next
    (.conjIntro (Target.appendSize _ _) (.conjIntro ((rightField ctl).eqTrans pin)
      (MixedDiagonal.reached (.conjLeft step))))))

def freeAfter {j₀ : Nat} (large : 1 < j₀)
    (old : Proof Δ (Shelf.valid k N table p b log (size log) w args vals certs))
    (hit : Proof Δ (mem args (Exit.neg f)))
    (mode : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral j₀)))
    (step : Proof Δ (Selected.linked k policy g i (selectedKey args certs f))) :
    Proof Δ (.eq (Command.pointer (Batch.Mixed.now k policy g (.unary .succ i)).board) .zero) := by
  have raw := Proof.conjRight (Shelf.fromContext old hit)
  have pin := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight raw))))
  have free := Service.Regular.clear pin (.impIntro (.impElim (Anchor.distinct j₀ 1 (by omega))
    ((PRA.under _ mode.symmEq).eqTrans assumeEq)))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  exact (mapOne .rightCode ctl).eqTrans free

def firstFuel (k : Nat) (N : Term n) (src : Row n)
    (old : Proof Δ (Internal.lower (Frame.fuel src.board) (.unary .succ m))) :
    Proof Δ (Internal.lower (Frame.fuel (firstPage k N src)) m) := by
  have saved := batchControl (Δ := Δ) k N src.log (debit src.board) .zero 1
  have ctl := saved.eqTrans (controlEq (.refl (debit src.board)))
  have pos := positiveOf (extendBound old (incBound (fitOfGap (zeroAdd _))))
  exact Ordinary.spend ((Proof.impElim (zeroCases _) pos).eqTrans (mapOne .succ (leftField ctl).symmEq)) old

def domainAtDraw (N : Term n)
    (fuel : Proof Δ (Internal.lower (Frame.fuel src.board) (.numeral 4)))
    (room : Proof Δ (Inputs.inRange (Env.obj w) .zero))
    (slot₀ : Proof Δ (slotBound k (pt w .zero)))
    (edge : Proof Δ (boundedEdge (snapshot k src.log src.board) x (pt w .zero))) :
    Proof Δ (domain k (firstPage k N src) (Env.extended false w x)) := by
  have prev := unpackEdge (chargeEdge edge)
  have lo := Proof.conjLeft prev
  have hi := Proof.conjLeft (Proof.conjRight prev)
  have hit := Proof.conjRight (Proof.conjRight prev)
  have size₀ := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w x))).eqTrans (sizeCons _ _)
  have a₀ := SetReply.firstPoint (Δ := Δ) w x
  have j₀ := SetReply.shiftPoint (Δ := Δ) w x .zero
  have width₀ := Series.next (Δ := Δ) k N src.log (debit src.board) .zero 0
  exact .conjIntro (firstFuel k N src fuel)
    (.conjIntro (replaceBound size₀.symmEq (.refl _) (incBound room))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ j₀.symmEq) slot₀)
    (.conjIntro (replaceBound width₀.symmEq (mapOne .succ a₀.symmEq) (withinNext lo))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode a₀ j₀)).eqTrans
        (Permanent.preserve N src.log (Series.flag 0) .zero .one _ lo hi hit)))))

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
