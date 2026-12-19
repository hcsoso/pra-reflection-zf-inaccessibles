import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRoofCarry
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
namespace Common
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)

def midpoint (k : Nat) (N p b : Term n) := Series.body k N p (debit b) (.numeral k) 1
def midLog (p b : Term n) := savedPage p (debit b)

def midpointWidth (k : Nat) (N p b : Term n) :
    Proof Δ (.eq (width k (midpoint k N p b)) (plus (width k b) .one)) :=
  (widthAfter k N p (debit b) (Series.flag 0) (.numeral k) .one
    (.binary (Machine.upperEdges k) (debit b) (.numeral k))).eqTrans
    ((mapOne .succ (Frame.debitWidth k b)).eqTrans
      ((addSucc (width k b) .zero).eqTrans (mapOne .succ (addZero _))).symmEq)

def boardEq (step : Proof Δ (pairResult k policy g i)) :
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let mid := midpoint k (header g).budget src.log src.board
    Proof Δ (.eq dst.board (afterBirth k (header g).budget (midLog src.log src.board)
      mid (Series.flag 1) (roofLabel k mid (.numeral k)))) :=
  .conjLeft (.conjRight (.conjRight (.conjRight step)))

def cappedEdge (P : Term n)
    (state : Proof Δ (Command.Region.Heights.state k p b)) (hx : Proof Δ (inBoard k b x))
    (out : Proof Δ (.eq B (afterBirth k N p b c (roofLabel k b (.numeral k))))) :
    Proof Δ (boundedEdge (snapshot k P B) x (width k b)) := by
  have edge := Permanent.roofAbove N p c hx (Command.Region.Heights.boundAt (.conjLeft state) hx)
  have len := (mapOne (Machine.width k) out).eqTrans
    (widthAfter k N p b c (.numeral k) .one (.binary (Machine.upperEdges k) b (.numeral k)))
  exact projectEdge P (replaceBound len.symmEq (.refl _) (withinNext hx))
    (replaceBound len.symmEq (.refl _) (withinSelf _))
    (changeMem (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode out))) edge)

def coverEdge (step : Proof Δ (pairResult k policy (SourceBudget.input k a) i))
    (hx : Proof Δ (inBoard k (Batch.Mixed.now k policy (SourceBudget.input k a) i).board x)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (boundedEdge (snapshot k dst.log dst.board) x (plus (width k src.board) .one)) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let N := (header g).budget
  have cap := Capped.reached (Inputs.previous (Proof.conjLeft step))
  have mid := Command.Region.Heights.roofs N (.numeral k) (withinSelf _) (Capped.debitState cap) 1
  have w := midpointWidth (Δ := Δ) k N src.log src.board
  have live : Proof Δ (inBoard k (midpoint k N src.log src.board) x) :=
    replaceBound (w.eqTrans ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))).symmEq
      (.refl _) (withinNext hx)
  exact Paste.reindex (.refl _) w (cappedEdge dst.log mid live (boardEq step))

def topAt (P : Term n) (out : Proof Δ (.eq B (afterBirth k N p b c (roofLabel k b (.numeral k))))) :
    Proof Δ (Facts.ceiling (snapshot k P B) (width k b)) := by
  have hit := Permanent.born (Δ := Δ) k N p b c (.numeral k) .one
    (.binary (Machine.upperEdges k) b (.numeral k))
  have loc : Proof Δ (Return.ordinary k B (width k b)
      (Permanent.record N p (width k b) (.numeral k) .one)) :=
    (mapTwo (Machine.ordinary k) out (.refl _)).eqTrans hit
  have hx := Paste.boundOf loc
  have pt := (Projection.pointOf (Prefix.Check.dotsEq (archive k P) k B) hx).eqTrans
    (Projection.hasDot loc)
  exact .conjIntro (replaceBound (Prefix.Check.countEq (archive k P) k B).symmEq (.refl _) hx)
    ((mapOne .leftCode pt).eqTrans ((mapOne .leftCode (pairFields.right _ _)).eqTrans
      (pairFields.left _ _)))

def ceiling (step : Proof Δ (pairResult k policy g i)) :
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (Facts.ceiling (snapshot k dst.log dst.board) (plus (width k src.board) .one)) := by
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  have top := topAt dst.log (boardEq step)
  have w := midpointWidth (Δ := Δ) k (header g).budget src.log src.board
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ w) (.conjLeft top))
    ((Proof.conjLeft (Ledger.reflex _ w)).symmEq.eqTrans (Proof.conjRight top))

def selfAt (step : Proof Δ (pairResult k policy g i)) :
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let y := plus (width k src.board) .one
    Proof Δ (Travel.Agreement.agrees (snapshot k dst.log dst.board) y y) :=
  Color.Checked.read (afterDiagonal _ (boardEq step)) (.conjLeft (ceiling step))

end Common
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
