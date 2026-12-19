import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedPreserve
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

def cargo (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  Formula.conj (records (combined k) k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels)
    (.conj (Shelf.valid k (header g).budget table src.log src.board log (size log) w ctx xs cs)
    (.conj (Book.current k init rest decide a i labels log shelf)
    (.conj (Tail.checks labels (snapshot k src.log src.board) ctx xs cs)
      (ArithmeticReturn.checks log shelf ctx xs cs))))

def carryGuards
    (old : Proof Δ (cargo k init rest decide scanner a i table log labels w shelf ctx xs cs))
    (move : Proof Δ (Batch.Mixed.localRoofResult k (Block.policyAt k init rest decide) (SourceBudget.input k a) i q))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape w shelf ctx xs cs)) :
    Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a (.unary .succ i) table log
      (padLabels labels 1) (padLabels tape 1) w shelf ctx xs cs) := by
  let pol := Block.policyAt k init rest decide
  let g := SourceBudget.input k a
  let r := Batch.Mixed.now k pol g i
  have recs := Proof.conjLeft old
  have cur := Proof.conjLeft recs
  have passed := Proof.conjLeft cur
  have reached := Batch.Mixed.reached passed
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have rows := Proof.conjRight old
  have tail := Proof.conjRight rows
  have track : Proof Δ (Unary.tracking k (header g).budget table r.log r.board log (size log) labels w ctx xs cs) :=
    .conjIntro (.conjRight (.conjLeft reached)) (.conjIntro (Clocked.reached passed)
      (.conjIntro len (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight tail)))))
  have bank := Proof.conjRight safe
  have data := Proof.conjRight bank
  have mt := Proof.conjRight data
  have tapes := Proof.conjRight mt
  have cells := Proof.conjRight (Proof.conjRight tapes)
  have res := Cut.roofReserve (.conjLeft (.conjRight (.conjRight move))) (.conjLeft track)
    (.conjLeft (.conjRight track)) len (show Proof Δ (Refill.reserve k labels tape (header g).budget r.log table log) from
      .conjIntro (.conjLeft bank) (.conjIntro (.conjLeft data) (.conjLeft mt)))
  have l := Left.ReserveCheck.Tape.blank (Proof.conjLeft tapes)
  have h := Check.Cells.blank (Proof.conjLeft (Proof.conjRight tapes))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight move))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight move)))
  have first := Refill.draw (Series.flag 0) q .one (.binary (Machine.upperEdges k) (debit r.board) q)
    (Unary.charge track) (Refill.charge track (.conjRight cells))
  have done := Scan.retag (Paste.viewEq k pages board) (.refl _) (.refl _) (.refl _) (.refl _) first
  refine .conjIntro (.conjLeft safe) (.conjIntro (.conjLeft res) (.conjIntro (.conjLeft (.conjRight res))
    (.conjIntro (.conjRight (.conjRight res)) (.conjIntro l (.conjIntro h
      (.conjIntro ?_ done))))))
  refine Vault.grow ?_ (Ticket.extendOne _ _) len (.conjRight (.conjRight (.conjLeft reached)))
    (.conjRight (.conjRight recs)) (.conjLeft tail)
    (Ticket.extendOne _ _) (Vault.longer _ _) (.conjLeft cells)
  intro A j x hit
  exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans
    (Travel.Birth.old (cell (debit r.board) .zero) hit)



def carryShelf (step : Proof Δ (Batch.Mixed.localRoofResult k policy (SourceBudget.input k a) i q))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k a) i).log)))
    (src : let g := SourceBudget.input k a
           let r := Batch.Mixed.now k policy g i
           Proof Δ (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs))
    (old : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
           Proof Δ (Tail.checks labels (snapshot k r.log r.board) ctx xs cs)) :
    let g := SourceBudget.input k a
    let r := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (.conj (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs)
      (Tail.checks (padLabels labels 1) (snapshot k r.log r.board) ctx xs cs)) := by
  have pass := Inputs.previous (Proof.conjLeft step)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have h := Unary.append (Series.flag 0) q .one (.binary (Machine.upperEdges k)
    (debit (Batch.Mixed.now k policy (SourceBudget.input k a) i).board) q) (Unary.charge (.conjIntro state (.conjIntro (Clocked.reached pass)
    (.conjIntro len (.conjIntro src old)))))
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have data := Proof.conjRight (Proof.conjRight step)
  have pages := Proof.conjLeft data
  have board := Proof.conjLeft (Proof.conjRight data)
  exact .conjIntro (Shelf.rows (.conjLeft out)
    (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit))
    (Tail.change (Paste.viewEq k pages board) (.conjRight out))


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
