import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchCutSave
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

def step
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    let pol := Shared.policyAt k init rest fallback
    let t := Cut.resultAt k pol a i tape pc x log labels w shelf ctx xs cs
    Proof Δ (register k init rest fallback scanner a table t) := by
  let pol := Shared.policyAt k init rest fallback
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let mid := Batch.Mixed.now k pol g j
  let F := TreeScan.argument x
  have registered := registerCut old ok
  have run := Proof.conjLeft registered
  have history := Proof.conjRight registered
  have safe := Proof.conjRight (Proof.conjLeft old)
  have cargo := Proof.conjLeft (Proof.conjLeft old)
  have one := Proof.conjLeft run
  have pulse := Proof.conjLeft one
  have step₁ := Proof.conjLeft pulse
  have kept := roof cargo step₁ safe
  have data := Proof.conjRight pulse
  have recs := Proof.conjLeft data
  have reached := Batch.Mixed.reached (Proof.conjLeft step₁)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft recs)))
  have track : Proof Δ (Unary.tracking k (header g).budget table mid.log mid.board log
      (size log) (padLabels labels 1) w ctx xs cs) :=
    .conjIntro (.conjRight (.conjLeft reached)) (.conjIntro (Clocked.reached (.conjLeft step₁))
      (.conjIntro len (.conjRight one)))
  have step₂ := Proof.conjLeft (Proof.conjLeft (Proof.conjRight run))
  have parts := cutElim (rule := scanner) (x := x) (g := ctx) (Proof.conjLeft ok) (Proof.conjRight ok)
  have guard := save pc (.conjLeft (.conjRight parts)) step₂ recs rfl
    (.conjLeft (.conjRight data)) track kept
  have lastStep := Proof.conjRight run
  have second := Proof.conjLeft lastStep
  have parent := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have right := Cutting.rightBranch (.conjLeft (.conjRight lastStep)) (.conjRight (.conjRight lastStep))
    step₁ step₂ parent ok
  let last := Batch.Mixed.reg k pol g (.unary .succ j)
  let r := Batch.Mixed.reg k pol g j
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight second))
  have unpack := Decode.evaluate (Δ := Δ) k g last r pc F (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  have eq := q.eqTrans (mapThree Prepare.router (.refl g) (.refl last) (mapOne Schedule.selectCode unpack))
  have deep := ArithmeticReturn.cut k (header g).budget pc F (lhs x) w mid
    (.conjRight (.conjRight (.conjRight (.conjRight cargo))))
  have key := Decode.evaluate (Δ := Δ) k g .zero r pc F (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  refine Reentry.put (i := .unary .succ j) (tape := padLabels tape 3)
    (pc := .binary skipLeft pc (lhs x)) (x := rhs x)
    (log := Cutting.extended k (header g).budget pc F (lhs x) log w xs ctx mid)
    (labels := padLabels labels 3) (w := w) (shelf := Travel.snoc shelf cs)
    (ctx := TreeScan.push (Exit.neg F) ctx)
    (xs := TreeScan.push (Cutting.value k (header g).budget pc (lhs x) w xs mid) xs)
    (cs := TreeScan.push (Cutting.cert k (header g).budget pc F (lhs x) log w xs ctx mid) cs)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) key))) ?_
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft history) (.conjIntro (.conjLeft (.conjRight right))
    (.conjIntro (.conjLeft (.conjRight history)) (.conjIntro (.conjRight (.conjRight right)) deep)))) guard)
    (.conjIntro (.conjRight (.conjRight history)) (.conjIntro (.conjLeft right) eq))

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
