import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterCutWrite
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
namespace Cut

def resultAt (k : Nat) (policy : Program 3)
    (a i tape pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let mid := Batch.Mixed.reg k policy g j
  let pkt := Decode.packed .zero mid pc (TreeScan.argument x) (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  Branch.pack (.unary .succ j) (padLabels tape 3)
    (pair (padLabels labels 3) (.binary (Decode.program k) g pkt))

def step
    (old : Proof Δ (Replay.active k init (Cutting.emitAt k rest) (Shared.update k (Cutting.decideAt k fallback))
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (Cutting.emitAt k rest)
      (Shared.update k (Cutting.decideAt k fallback))) a i table log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    let pol := Block.policyAt k init (Cutting.emitAt k rest) (Shared.update k (Cutting.decideAt k fallback))
    let t := resultAt k pol a i tape pc x log labels w shelf ctx xs cs
    Proof Δ (Branch.state k init (Cutting.emitAt k rest) (Shared.update k (Cutting.decideAt k fallback))
      scanner a (fst t) table (fst (snd t)) (snd (snd t))) := by
  let pol := Block.policyAt k init (Cutting.emitAt k rest) (Shared.update k (Cutting.decideAt k fallback))
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let mid := Batch.Mixed.now k pol g j
  let F := TreeScan.argument x
  have ready := Replay.recover old
  have pre := Proof.conjLeft ready
  have run := Cutting.both pre ok
  have one := Proof.conjLeft run
  have pulse := Proof.conjLeft one
  have step₁ := Proof.conjLeft pulse
  have kept := roof old step₁ safe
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
  have out := Replay.enter (Cutting.enter pre ok)
    (ArithmeticReturn.cut k (header g).budget pc F (lhs x) w mid (.conjRight ready))
  have eq := Decode.evaluate (Δ := Δ) k g .zero (Batch.Mixed.reg k pol g j)
    pc F (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  have top := Proof.refl (Δ := Δ) (resultAt k pol a i tape pc x log labels w shelf ctx xs cs)
  exact Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write ((rightField (rightField top)).eqTrans (mapTwo .pairCode (.refl _) eq)) out guard)
end Cut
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
