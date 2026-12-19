import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectAllocate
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

namespace LocalPair
open Path.Retain
variable {level₀ : Term n}
def pay (old : Proof Δ (reservePair k N b x j r q h)) :
    Proof Δ (reservePair k N (debit b) x j r q h) := by
  have dots₀ := Proof.conjRight old
  have dots₁ := Proof.conjRight dots₀
  have rows := Proof.conjRight dots₁
  have marks : Proof Δ (.eq (companions (debit b)) (companions b)) :=
    (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  have parts₀ : Proof Δ (.eq (parts (debit b)) (parts b)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  exact .conjIntro (Batch.chargedLive (.conjLeft old))
    (.conjIntro (Frame.debitSlot (.conjLeft dots₀)) (.conjIntro (Frame.debitSlot (.conjLeft dots₁))
      (.conjIntro (changeMem marks (.conjLeft rows)) (changeMem (mapOne .rightCode parts₀) (.conjRight rows)))))

def draw (p c i f e : Term n) (old : Proof Δ (reservePair k N b x j r q h)) :
    Proof Δ (reservePair k N (afterBirth k N p b c (tag i f e)) x j r q h) := by
  have dots₀ := Proof.conjRight old
  have dots₁ := Proof.conjRight dots₀
  have rows := Proof.conjRight dots₁
  have edge := Permanent.preserve N p c i f e (.conjLeft old)
    (Paste.boundOf (.conjLeft dots₀)) (.conjRight rows)
  exact .conjIntro (replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext (.conjLeft old)))
    (.conjIntro (Frame.birthSlot _ _ _ _ _ _ (.conjLeft dots₀))
      (.conjIntro (Frame.birthSlot _ _ _ _ _ _ (.conjLeft dots₁))
        (.conjIntro (changeMem (marksAfter _ _ _ _ _ _ _ _) (catLeft _ (.conjLeft rows))) edge)))

def series (p : Term n) (len : Nat) (old : Proof Δ (reservePair k N b x j r q h)) :
    Proof Δ (reservePair k N (Series.body k N p (debit b) .zero len) x j r q h) := by
  induction len with
  | zero => exact pay old
  | succ j ih => exact draw _ _ _ _ _ ih


def keepReserve (fuel : Proof Δ (Internal.lower (Frame.fuel src.board) (.numeral 2)))
    (old : Proof Δ (reserve k N src.board w)) :
    Proof Δ (reserve k N (firstPage k N src) w) := by
  have a₀ := Proof.conjRight old
  have b₀ := Proof.conjRight a₀
  have c₀ := Proof.conjRight b₀
  have d₀ := Proof.conjRight c₀
  exact makeReserve (firstFuel k N src fuel) (.conjLeft a₀) (.conjLeft b₀)
    (.refl _) (.refl _) (.refl _) (.conjLeft c₀) (.conjLeft d₀)
    (series src.log 1 (.conjRight d₀))

def counterDraw (j : Nat)
    (old : Proof Δ (packedRows (j+1) init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (audit : let g := SourceBudget.input (j+1) a
             let src := Batch.Mixed.now (j+1) (Block.policyAt (j+1) init rest decide) g i
             Proof Δ (PageTest.holds (program (j+1)) (header g).budget src.log log))
    (state : let g := SourceBudget.input (j+1) a
             let src := Batch.Mixed.now (j+1) (Block.policyAt (j+1) init rest decide) g i
             Proof Δ (.conj (Internal.lower (Frame.fuel src.board) (.numeral 2))
               (.conj (reserve (j+1) (header g).budget src.board y)
                 (Env.live (width (j+1) src.board) (Env.obj y)))))
    (pin : let g := SourceBudget.input (j+1) a
           let src := Batch.Mixed.now (j+1) (Block.policyAt (j+1) init rest decide) g i
           Proof Δ (.eq (Command.pointer src.board) .zero))
    (cmd : Proof Δ (Batch.Mixed.atPair (j+1) (Block.policyAt (j+1) init rest decide)
      (SourceBudget.input (j+1) a) i)) :
    Proof Δ (produced .counter (j+1) (Block.policyAt (j+1) init rest decide)
      scanner a i table log labels tape shelf y) := by
  have pass := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old)))
  have fuel := Proof.conjLeft state
  have info := Proof.conjRight state
  have step := Batch.Mixed.pairRun pass (.conjLeft (Batch.Mixed.reached pass)) cmd
    (positiveOf (withinPrev fuel))
  exact produce .counter j step (filePair old audit step) pin
    (replaceBound (Frame.debitWidth _ _).symmEq (.refl _) (.conjRight info))
    (keepReserve fuel (.conjLeft info))

end LocalPair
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
