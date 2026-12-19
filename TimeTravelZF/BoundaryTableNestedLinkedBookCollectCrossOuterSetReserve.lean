import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetThaw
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

/-- A label marks the first inserted point. The proof tape has no new
ticket until a later service actually supplies a matrix proof. -/
def fundedPages (k : Nat) (labels tape N p table log : Term n) :=
  Formula.conj (.eq (size labels) (size p))
    (.conj (Refill.reserve k labels tape N p table log)
      (.conj (Left.ReserveCheck.Tape.valid tape) (Check.Cells.valid (Check.packetGuard k) tape)))

def blank (b l : Term n)
    (pos : Proof Δ (Inputs.inRange p .zero))
    (pages : Proof Δ (Identity.archive k p))
    (old : Proof Δ (fundedPages k labels tape N p table log)) :
    Proof Δ (fundedPages k (snoc labels l) (snoc tape .zero) N (savedPage p b) table log) := by
  have len := Proof.conjLeft old
  have h := Proof.conjRight old
  have r := Proof.conjLeft h
  have tapes := Proof.conjRight h
  have next := MobilePair.Bank.blank b l len pos pages
    (.conjLeft (.conjRight r)) (.conjRight (.conjRight r))
  exact .conjIntro (Refill.sizeStep l b len)
    (.conjIntro (.conjIntro (Refill.sizeStep .zero b (.conjLeft r)) next)
      (.conjIntro (Left.ReserveCheck.Tape.blank (.conjLeft tapes))
        (Check.Cells.blank (.conjRight tapes))))

def move (eq : Proof Δ (.eq P p))
    (old : Proof Δ (fundedPages k labels tape N p table log)) :
    Proof Δ (fundedPages k labels tape N P table log) := by
  have e := mapOne Lists.size eq.symmEq
  have h := Proof.conjRight old
  have r := Proof.conjLeft h
  exact .conjIntro ((Proof.conjLeft old).eqTrans e)
    (.conjIntro (.conjIntro ((Proof.conjLeft r).eqTrans e)
      (.conjIntro (MobilePair.Bank.rebase eq (.conjLeft (.conjRight r))) (.conjRight (.conjRight r))))
      (.conjRight h))

def extend (a : Term n)
    (old : Proof Δ (fundedPages k labels tape N p table log)) :
    Proof Δ (fundedPages k labels tape N p table (snoc log a)) := by
  have h := Proof.conjRight old
  have r := Proof.conjLeft h
  exact .conjIntro (.conjLeft old)
    (.conjIntro (.conjIntro (.conjLeft r)
      (.conjIntro (Refill.addLog a (.conjLeft (.conjRight r))) (.conjRight (.conjRight r))))
      (.conjRight h))

def triple (l : Term n)
    (step : Proof Δ (matchesRow dst (History.Insertion.issue k (header g) src x)))
    (state : Proof Δ (Identity.state k src.log src.board))
    (pos : Proof Δ (Inputs.inRange src.log .zero))
    (old : Proof Δ (fundedPages k labels tape (header g).budget src.log table log)) :
    Proof Δ (fundedPages k (padLabels (snoc labels l) 2) (padLabels tape 3)
      (header g).budget dst.log table log) := by
  let b := debit src.board
  let N := (header g).budget
  let p := src.log
  let v := History.Insertion.base k N p b x
  let r := level k b x
  let t := History.Insertion.firstRoof k N p b x r
  have one := blank b l pos (.conjRight state) old
  have state₁ := Prefix.Check.debitState state
  have two := blank v .zero (Clocked.appended _ _) (Identity.store state₁) one
  have state₂ := Identity.append N .zero r .zero (.binary (Machine.insertEdges k) b x) state₁
  exact move (.conjLeft step) (blank t .zero (Clocked.appended _ _) (Identity.store state₂) two)

def pairPages
    (step : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) i))
    (old : Proof Δ (fundedPages k labels tape (header (SourceBudget.input k a)).budget (Batch.Mixed.now k policy (SourceBudget.input k a) i).log table log)) :
    Proof Δ (fundedPages k (padLabels labels 2) (padLabels tape 2) (header (SourceBudget.input k a)).budget
      (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ i)).log table log) := by
  let src := Batch.Mixed.now k policy (SourceBudget.input k a) i
  let b := debit src.board
  let v := Series.body k (header (SourceBudget.input k a)).budget src.log b .zero 1
  have pass := Inputs.previous (Proof.conjLeft step)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have one := blank b .zero (Clocked.reached pass) (.conjRight state) old
  exact move (.conjLeft (.conjRight (.conjRight step)))
    (blank v .zero (Clocked.appended _ _) (Identity.store (Prefix.Check.debitState state)) one)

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
