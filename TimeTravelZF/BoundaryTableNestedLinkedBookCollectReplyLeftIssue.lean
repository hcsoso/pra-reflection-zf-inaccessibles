import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftAll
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

namespace ReserveCheck

def denial (h : Proof Δ (Parametric.valid ρ N p s log y (Exit.neg f) x c))
    (eq : Proof Δ (.eq (Cert.pointer c) z)) (ruleAt : Proof Δ (atRecord (note z) (Shelf.saved z))) :
    Proof Δ (Parametric.valid test .zero .zero s .zero y (Exit.neg f) x c) := by
  have data : Proof Δ (rule (Exit.neg f) z) := .impIntro (PRA.under _ ruleAt)
  have tag := headEq (Δ := Δ) (.numeral 8) f
  refine Parametric.changeCert (Proof.conjLeft h) (Parametric.make (.conjIntro ?_
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · exact (mapTwo test (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))
      (.refl _)).eqTrans (give _ _ data)
  · exact .absurd (.impElim (Anchor.distinct 8 9 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 10 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 11 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))

def onFirst (step : Proof Δ (matchesRow dst (History.Insertion.issue k cfg src x))) :
    Proof Δ (markedAt dst.board (Permanent.width k src.board)) := by
  have m := Insertion.middleEq (Δ := Δ) k cfg.budget src.log (debit src.board) x
  have first := Proof.conjLeft (Insertion.both (Δ := Δ) (k := k) (b := debit src.board)
    (x := x) cfg.budget src.log (.refl _))
  have w := Frame.debitWidth (Δ := Δ) k src.board
  exact (mapTwo Lists.member (marksEq (Proof.conjLeft (Proof.conjRight step)))
    (mapTwo .pairCode w.symmEq ((mapOne .succ w.symmEq).eqTrans m.symmEq))).eqTrans first

def onSecond (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (h : Proof Δ (markedAt (Batch.Mixed.now k policy g i).board x)) :
    Proof Δ (markedAt (Batch.Mixed.now k policy g (.unary .succ i)).board x) := by
  let src := Batch.Mixed.now k policy g i
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  exact changeMem (marksEq eq) (inSeries k (header g).budget src.log 2 h)

def trigger (k j : Nat) (N pc w z F h : Term n) (src : Row n)
    (hit : Proof Δ (markedAt src.board z)) :
    let u := Series.body k N src.log (debit src.board) .zero 1
    let t := specialNote k N src.log (debit src.board) pc (triggerFrame j w z F h)
    Proof Δ (atRecord t u) := by
  let t := specialNote k N src.log (debit src.board) pc (triggerFrame j w z F h)
  have e := Proof.refl (Δ := Δ) t
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))
  have b := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  have frame := Annotation.head (Annotation.tail b)
  have pos := (mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne bindings frame)))).eqTrans
    (Support.Check.savedRep _ _ _ _)
  have mark := (mapTwo Lists.member (.refl _) (mapTwo .pairCode pos (mapOne .succ pos))).eqTrans
    (inSeries k N src.log 1 hit)
  exact .impIntro (.impIntro (PRA.under _ (PRA.under _ mark)))

def issued (j : Nat) (hit : Proof Δ (markedAt src.board z))
    (old : let t := triggerFrame j w z F h
      Proof Δ (Parametric.valid ρ N p s log y (Exit.neg f) (Active.valAt k N v pc t src)
        (Active.retarget k N v q L f pc t y src))) :
    let t := triggerFrame j w z F h
    Proof Δ (Parametric.valid test .zero .zero s .zero y (Exit.neg f) (Active.valAt k N v pc t src)
      (Active.retarget k N v q L f pc t y src)) := by
  let t := triggerFrame j w z F h
  let c := Active.certAt k N v q L f pc t src
  have e := Path.Retain.samePacket (Δ := Δ) .zero y (Exit.neg f) (Active.valAt k N v pc t src)
    c .zero (Nested.Right.moved k v t) (Exit.neg f)
  have ptr := Annotation.tail (Annotation.tail (Annotation.tail (headEq (Δ := Δ)
    (Cert.header (Exit.neg f) (Active.valAt k N v pc t src) (Nested.Right.moved k v t)
      (Nested.Right.renew k v q (specialNote k N src.log (debit src.board) pc t) (specialRef L f)
        (Env.obj t) (Series.body k N src.log (debit src.board) .zero 1) .zero
        (time k N src.log (debit src.board) .zero 0) (time k N src.log (debit src.board) .zero 1) N
        (Grid.indices (Series.handle k N src.log (debit src.board) .zero 0))
        (Grid.indices (Series.handle k N src.log (debit src.board) .zero 1)))) (pair .zero .zero))))
  exact denial old (e.eqTrans ptr) (pack _ _ _ _ _ _ _ (packet _ _ _ _ _ _ _ _
    (trigger k j N pc w z F h src hit)))

end ReserveCheck

end Left
end MobilePair
end Ticket
end SetReply
end Replay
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
