import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularReset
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
open MobilePair.Bank
def raiseTick (a : Term n)
    (old : Proof Δ (MobilePair.Bank.atTick k labels tape N p table log j u w f x c)) :
    Proof Δ (MobilePair.Bank.atTick k labels tape N p table (snoc log a) j u w f x c) := by
  have body := Proof.conjRight old
  have proof := Proof.conjLeft body
  exact .conjIntro (.conjLeft old) (.conjIntro
    (.conjIntro (Shelf.raiseTree (Vault.longer log a) (Nested.appendLog a (.conjLeft proof)))
      (.conjRight proof)) (.conjRight body))

def addLog (a : Term n) (old : Proof Δ (MobilePair.Bank.valid k labels tape N p table log)) :
    Proof Δ (MobilePair.Bank.valid k labels tape N p table (snoc log a)) := by
  refine Entries.move old ?_
  intro Γ z h
  exact MobilePair.Bank.encode (.impIntro (raiseTick a (.impElim
    (PRA.under _ (MobilePair.Bank.decode h)) (branchAssumption _))))

def fund (paid : Proof Δ (Credit.funded log))
    (ok : Proof Δ (Service.Regular.Refill.admitted k N log a y d m src)) :
    Proof Δ (Credit.funded (Cutting.extended k N .zero question .zero log (Seal.Regular.frame a y)
      (stash d m) depsCtx src)) := by
  let t := Cutting.memo k N .zero .zero (Seal.Regular.frame a y) (stash d m) src
  have mode := Service.regularMode (Proof.conjRight (Proof.conjRight ok))
  refine Credit.add (t := t) paid ?_ (reference log question depsCtx .zero .zero)
  exact .impIntro (.impIntro (.absurd (.impElim (Anchor.distinct 1 4 (by decide))
    ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans (Service.large (j := 3) assumeEq)))))

def sizeStep (x y : Term n) (h : Proof Δ (.eq (size tape) (size p))) :
    Proof Δ (.eq (size (snoc tape x)) (size (savedPage p y))) :=
  (Travel.Birth.length _ _).eqTrans ((mapOne .succ h).eqTrans (Target.appendSize _ _).symmEq)

def reserve (k : Nat) (labels tape N p table log : Term n) :=
  Formula.conj (.eq (size tape) (size p))
    (.conj (MobilePair.Bank.valid k labels tape N p table log) (Seal.Match.valid labels tape N))

def pairReserve (a : Term n)
    (pages : Proof Δ (.eq P (Series.logAt k N p (debit b) .zero 2)))
    (state : Proof Δ (Identity.state k p b))
    (pos : Proof Δ (Inputs.inRange p .zero))
    (len : Proof Δ (.eq (size labels) (size p)))
    (old : Proof Δ (reserve k labels tape N p table log)) :
    Proof Δ (reserve k (padLabels labels 2) (padLabels tape 2) N P table (snoc log a)) := by
  let B := debit b
  let U := Series.body k N p B .zero 1
  have first := MobilePair.Bank.blank B .zero len pos (.conjRight state)
    (.conjLeft (.conjRight old)) (.conjRight (.conjRight old))
  have hit : Proof Δ (Inputs.inRange (savedPage p B) .zero) :=
    replaceBound (Target.appendSize p B).symmEq (.refl _) (extendBound (withinPrev (withinSelf _)) pos)
  have second := MobilePair.Bank.blank U .zero (sizeStep .zero B len) hit
    (Identity.store (Prefix.Check.debitState state)) (.conjLeft first) (.conjRight first)
  have length := sizeStep .zero U (sizeStep .zero B (Proof.conjLeft old))
  exact .conjIntro (length.eqTrans (mapOne Lists.size pages.symmEq))
    (.conjIntro (addLog a (MobilePair.Bank.rebase pages (.conjLeft second))) (.conjRight second))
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
