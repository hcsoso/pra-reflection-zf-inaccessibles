import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLegacyTravel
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

def appendFive {emit decide : Program 3}
    (old : Proof Δ (records (combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init emit decide a i labels log shelf))
    (cmd : Proof Δ (Batch.Mixed.atRoof k (Block.policyAt k init emit decide) (SourceBudget.input k a) i))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (Batch.Mixed.now k (Block.policyAt k init emit decide)
      (SourceBudget.input k a) i).board))) :
    Proof Δ (.conj (Batch.Mixed.roofResult k (Block.policyAt k init emit decide) (SourceBudget.input k a) i)
      (.conj (records (combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
        a (.unary .succ i) table log shelf (snoc labels .zero))
        (Book.current k init emit decide a (.unary .succ i) (snoc labels .zero) log shelf))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init emit decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have clock := Proof.conjRight cur
  have sync := Proof.conjRight clock
  have state := Batch.Mixed.reached passed
  have step := Batch.Mixed.roofRun passed (Proof.conjLeft state) cmd fuel
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have count := (mapOne Lists.size pages).eqTrans (Target.appendSize src.log (debit src.board))
  have store := Proof.conjRight old
  have archives : Proof Δ (Records.holds k scanner a table dst.log log shelf) :=
    .conjIntro (.conjLeft store) (Store.relocate pages
      (Store.growArchive (debit src.board) (.conjRight store)))
  have len := Proof.conjLeft sync
  have safe := Proof.conjRight sync
  have extended : Proof Δ (security k (header g).budget src.log src.board (padLabels labels 1) log) :=
    .conjIntro (.conjLeft safe) (SetLog.advance (fun h => h) (fun hit => padKeep 1 hit) (.conjRight safe))
  have growLabels : Ledger.Extends (rise labels) (rise (padLabels labels 1)) := by
    simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
    intro Γ j u h
    exact padKeep 1 h
  have book : Proof Δ (Book.holds k (padLabels labels 1) dst.log log shelf) := by
    refine Book.grow ?_ growLabels len (.conjRight (.conjRight (.conjLeft state))) (.conjRight (.conjRight old))
      prior
    intro A j u slot
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans
      (Travel.Birth.old (cell (debit src.board) .zero) slot)
  have eq := (Labels.padded 1 len).eqTrans count.symmEq
  exact .conjIntro step (.conjIntro (.conjIntro (.conjIntro (.conjLeft step)
    (.conjIntro ((Labels.advancePlain (.conjLeft clock) cmd).eqTrans (Labels.single _ count)) (.conjIntro eq (rebase _ pages (appendPage dst.board (rebase (debit src.board) (.refl _) extended)))))) archives)
    book)


def carryFive {emit decide : Program 3}
    (old : Proof Δ (records (combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init emit decide a i labels log shelf))
    (cmd : Proof Δ (Cross.route k (Block.policyAt k init emit decide) (SourceBudget.input k a) i w .one))
    (guard : let g := SourceBudget.input k a
             let pol := Block.policyAt k init emit decide
             Proof Δ (saved k (header g).budget (Batch.Mixed.now k pol g i).board w))
    (done : Proof Δ (Cross.result k (Block.policyAt k init emit decide) (SourceBudget.input k a) i w .one)) :
    Proof Δ (.conj (records (combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
        a (Ordinary.bump 2 i) table log shelf (snoc labels .zero))
      (Book.current k init emit decide a (Ordinary.bump 2 i) (snoc labels .zero) log shelf)) := by
  have first := appendFive old prior (.conjLeft cmd) (positiveOf (.conjLeft (.conjRight guard)))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft first)))
  have last := Proof.conjLeft (Proof.conjRight (Proof.conjRight done))
  exact Collect.CounterReturn.keepRecords (emit := emit) (decide := decide) (i := .unary .succ i)
    (.conjLeft (.conjRight first)) (.conjRight (.conjRight first))
    (.conjLeft done) (.conjRight cmd) (last.eqTrans pages.symmEq)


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
