import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPermit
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

def pairGuards
    (old : Proof Δ (cargo k init rest decide scanner a i table log labels w shelf ctx xs cs))
    (move : Proof Δ (Batch.Mixed.pairResult k (Block.policyAt k init rest decide) (SourceBudget.input k a) i))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape w shelf ctx xs cs)) :
    Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a (.unary .succ i) table log
      (padLabels labels 2) (padLabels tape 2) w shelf ctx xs cs) := by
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
  have res := padReserve (.conjLeft (.conjRight (.conjRight move))) (.conjLeft track)
    (.conjLeft (.conjRight track)) len (show Proof Δ (Refill.reserve k labels tape (header g).budget r.log table log) from
      .conjIntro (.conjLeft bank) (.conjIntro (.conjLeft data) (.conjLeft mt)))
  have l := Left.ReserveCheck.Tape.blank (Left.ReserveCheck.Tape.blank (Proof.conjLeft tapes))
  have h := Check.Cells.blank (Check.Cells.blank (Proof.conjLeft (Proof.conjRight tapes)))
  refine .conjIntro (.conjLeft safe) (.conjIntro (.conjLeft res) (.conjIntro (.conjLeft (.conjRight res))
    (.conjIntro (.conjRight (.conjRight res)) (.conjIntro l (.conjIntro h
      (.conjIntro ?_ (.conjRight (Refill.bothPages move track (.conjRight cells)))))))))
  refine Vault.grow ?_ (Vault.twice _ _ _) len (.conjRight (.conjRight (.conjLeft reached)))
    (.conjRight (.conjRight recs)) (.conjLeft tail)
    (Vault.twice _ _ _) (extendBound (Vault.longer _ _) (Vault.longer _ _)) (.conjLeft cells)
  intro A j x hit
  exact Book.pairSlot (PRA.under A move) hit


def pairSecurity (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (security k N (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board labels log)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (security k N dst.log dst.board (padLabels labels 2) log) := by
  let src := Batch.Mixed.now k policy g i
  let b := debit src.board
  let u := firstPage k (header g).budget src
  have ext : Proof Δ (security k N src.log src.board (padLabels labels 2) log) :=
    .conjIntro (.conjLeft old) (SetLog.advance (fun h => h) (fun hit => padKeep 2 hit) (.conjRight old))
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have first := appendPage u (rebase b (.refl src.log) ext)
  exact rebase _ eq (appendPage u first)

def pairRows
    (old : Proof Δ (packedRows k init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (cmd : Proof Δ (Batch.Mixed.atPair k (Block.policyAt k init rest decide) (SourceBudget.input k a) i))
    (move : Proof Δ (Batch.Mixed.pairResult k (Block.policyAt k init rest decide) (SourceBudget.input k a) i)) :
    Proof Δ (packedRows k init rest decide scanner a (.unary .succ i) table log
      (padLabels labels 2) (padLabels tape 2) w shelf ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let r := Batch.Mixed.now k pol g i
  have pre := Proof.conjLeft old
  have recs := Proof.conjLeft pre
  have cur := Proof.conjLeft recs
  have passed := Proof.conjLeft cur
  have reached := Batch.Mixed.reached passed
  have sync := Proof.conjRight (Proof.conjRight cur)
  have len := Proof.conjLeft sync
  have rows := Proof.conjRight pre
  have tail := Proof.conjRight rows
  have track : Proof Δ (Unary.tracking k (header g).budget table r.log r.board log (size log) labels w ctx xs cs) :=
    .conjIntro (.conjRight (.conjLeft reached)) (.conjIntro (Clocked.reached passed)
      (.conjIntro len (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight tail)))))
  have growth := Unary.roofs 2 (Unary.charge track)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight growth))
  have fields := Proof.conjRight (Proof.conjRight move)
  have pages := Proof.conjLeft fields
  have board := Proof.conjLeft (Proof.conjRight fields)
  have eq := (Labels.padded 2 len).eqTrans (doubleClock move).symmEq
  refine .conjIntro (.conjIntro (.conjIntro (.conjIntro (.conjLeft move)
    (.conjIntro (Labels.pairTape (.conjLeft (.conjRight cur)) cmd move)
      (.conjIntro eq (pairSecurity move (.conjRight sync)))))
    (Collection.skipPair move (.conjRight recs)))
    (.conjIntro (Shelf.rows (.conjLeft out)
      (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit))
    (.conjIntro ?_ (.conjIntro (Tail.change (Paste.viewEq k pages board) (.conjRight out))
      (.conjRight (.conjRight tail)))))) (pairGuards pre move (.conjRight old))
  exact Book.grow (fun h => Book.pairSlot (PRA.under _ move) h) (Vault.twice _ _ _)
    len (.conjRight (.conjRight (.conjLeft reached))) (.conjRight (.conjRight recs)) (.conjLeft tail)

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
