import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchCutGuards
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

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace Structural
open Path.Retain
set_option maxHeartbeats 600000

namespace CutRun
set_option maxHeartbeats 650000

def protect (mid : Row n) (pc w xs : Term n)
    (old : Proof Δ (security k N P b labels log))
    (audit : Proof Δ (PageTest.holds (Collect.program k) N P log))
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx))) :
    let next := Cutting.extended k N pc f l log w xs ctx mid
    Proof Δ (.conj (security k N P b labels next) (PageTest.holds (Collect.program k) N P next)) := by
  let t := Cutting.memo k N pc l w xs mid
  let r := reference log f ctx .zero .zero
  have nz := Cut.leftLive k N pc w xs mid proof
  exact .conjIntro (.conjIntro (Transfer.Dest.pushOrdinary (.conjLeft old) r nz)
    (SetLog.append (.conjRight old)
      (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq)))
      (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq)))))
    (PageTest.append audit (Collect.install (t := t) (r := r) (.refl _)
      (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq)))))

def registration (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let d := Service.update k (updateCode k decide)
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) d
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let j := Term.unary .succ (.unary .succ i)
  let dst := Batch.Mixed.now k pol g j
  let newLog := Cutting.extended k (header g).budget pc (TreeScan.argument x) (lhs x) log w xs ctx mid
  Formula.conj (trace k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
    (.conj (Permit.records (Permit.combined k) k init (Block.tickets k (Service.emitAt k (emitCode k rest))) (Block.updatesAt d) scanner
      a j table newLog (Travel.snoc shelf cs) (padLabels labels 3))
      (.conj (Book.holds k (padLabels labels 3) dst.log newLog (Travel.snoc shelf cs))
        (PageTest.holds (Collect.program k) (header g).budget dst.log newLog)))

def registerCut
    (pre : Proof Δ (branchAt k init rest decide scanner a i table pc x log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (registration k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k decide))
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  have run := both pre en
  have first := Proof.conjLeft run
  have one := Proof.conjLeft (Proof.conjLeft first)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have data := Cutting.fitLeft (dst := mid) site en (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight one))))
  have ready := Proof.conjLeft (Proof.conjRight (Proof.conjLeft first))
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft ready)))
  have two := Proof.conjLeft (Proof.conjRight run)
  have pair := Proof.conjLeft two
  have rows := Cutting.savedInputs pair len (.conjLeft (.conjRight first)) (.conjRight (.conjRight first))
  have out := Proof.conjRight two
  have endState := Proof.conjLeft out
  have old := Proof.conjRight endState
  have book := Cutting.save (src := mid) (dst := dst) pc (TreeScan.argument x) (lhs x)
    (.conjLeft (.conjRight (.conjRight pair))) (.conjRight old) (.conjLeft (.conjRight out)) rows
  have now := Proof.conjLeft endState
  have clk := Proof.conjRight now
  have sync := Proof.conjRight clk
  let src := Batch.Mixed.now k pol g i
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight one))
  have orig := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft pre))
  have audit₁ : Proof Δ (PageTest.holds (Collect.program k) (header g).budget mid.log log) :=
    PageTest.grow (fun {A _ _} h => (mapTwo Lists.lookup (PRA.under A pages) (.refl _)).eqTrans
      (Travel.Birth.old (cell (debit src.board) .zero) h))
      (.conjRight (.conjRight orig)) (.conjLeft (.conjRight pre))
  have audit₂ : Proof Δ (PageTest.holds (Collect.program k) (header g).budget dst.log log) :=
    PageTest.grow (fun {A _ _} h => Book.pairSlot (PRA.under A pair) h)
      (.conjRight (.conjRight ready)) audit₁
  have guarded := protect mid pc w xs (.conjRight sync) audit₂ (.conjLeft data)
  exact .conjIntro run (.conjIntro (.conjIntro (.conjIntro (.conjLeft now) (.conjIntro (.conjLeft clk)
    (.conjIntro (.conjLeft sync) (.conjLeft guarded))))
    (.conjIntro (Cutting.source mid _ pc xs (.conjLeft old) data) (.conjLeft book)))
    (.conjIntro (.conjRight book) (.conjRight guarded)))

end CutRun

end Structural

end Reentry
end Shared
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
