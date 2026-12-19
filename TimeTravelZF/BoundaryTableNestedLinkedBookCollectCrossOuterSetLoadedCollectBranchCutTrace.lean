import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchChildSteps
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
def pulse (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf y : Term n) :=
  let g := SourceBudget.input k a
  let d := Service.update k (updateCode k fallback)
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) d
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (Batch.Mixed.roofResult k pol g i)
    (.conj (Permit.records (Permit.combined k) k init (Block.tickets k (Service.emitAt k (emitCode k rest))) (Block.updatesAt d) scanner
      a j table log shelf (padLabels labels 1))
    (.conj (Book.holds k (padLabels labels 1) dst.log log shelf)
      (.eq (Block.queued k init (Service.emitAt k (emitCode k rest)) d g j)
        (tagged 5 (pair (Batch.Mixed.reg k pol g j) y)))))

def play
    (pre : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (sel : Proof Δ (.eq (.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)) (tagged 4 y))) :
    Proof Δ (pulse k init rest fallback scanner a i table log labels shelf y) := by
  have cargo := Proof.conjLeft (Proof.conjLeft pre)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have entry := Proof.conjLeft (Proof.conjRight site)
  have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) sel).eqTrans
      (Prepare.untouched (j := 4) (by decide) _ _ _))
  have output := Controller.output q
  have cmd := (Proof.conjLeft output).eqTrans (Cutting.emit4 _ _ _ _ _ _)
  have done := appendFive (Proof.conjLeft cargo) (.conjLeft (.conjRight (.conjRight cargo))) cmd
    (Ordinary.live entry)
  exact .conjIntro (.conjLeft done) (.conjIntro (.conjLeft (.conjRight done))
    (.conjIntro (.conjRight (.conjRight done)) ((Proof.conjRight output).eqTrans (Cutting.decide4 _ _ _ _ _ _))))

def first (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k decide))
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let y := Decode.payload pc (TreeScan.argument x) (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  Formula.conj (pulse k init rest decide scanner a i table log labels shelf y)
    (.conj (Shelf.valid k (header g).budget table dst.log dst.board log (size log) w ctx xs cs)
      (Tail.checks (padLabels labels 1) (snapshot k dst.log dst.board) ctx xs cs))

def beginCut
    (pre : Proof Δ (branchAt k init rest decide scanner a i table pc x log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (first k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have out := play pre (Schedule.cutCommand _ _ _ _ _ _ en)
  have r := Proof.conjLeft (Proof.conjLeft pre)
  have cur := Proof.conjLeft (Proof.conjLeft r)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  exact .conjIntro out (Cutting.carried (.conjLeft out) len (.conjLeft (.conjRight r))
    (.conjLeft (.conjRight (.conjRight (.conjRight r)))))

def doubled (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf y : Term n) :=
  let g := SourceBudget.input k a
  let d := Service.update k (updateCode k fallback)
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) d
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (Batch.Mixed.pairResult k pol g i)
    (.conj (Permit.records (Permit.combined k) k init (Block.tickets k (Service.emitAt k (emitCode k rest))) (Block.updatesAt d) scanner
      a j table log shelf (padLabels labels 2))
    (.conj (Book.holds k (padLabels labels 2) dst.log log shelf)
      (.eq (Block.queued k init (Service.emitAt k (emitCode k rest)) d g j)
        (Cutting.routed k g (Batch.Mixed.reg k pol g j) y))))

def second
    (old : Proof Δ (Permit.records (Permit.combined k) k init (Block.tickets k (Service.emitAt k (emitCode k rest)))
      (Block.updatesAt (Service.update k (updateCode k fallback))) scanner a i table log shelf labels))
    (history : Proof Δ (Book.current k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback)) a i labels log shelf))
    (q : Proof Δ (.eq (Block.queued k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))
      (SourceBudget.input k a) i) (tagged 5 y)))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (Batch.Mixed.now k
      (Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))) (SourceBudget.input k a) i).board))) :
    Proof Δ (doubled k init rest fallback scanner a i table log labels shelf y) := by
  have out := Controller.output q
  have cmd := (Proof.conjLeft out).eqTrans (Cutting.emit5 _ _ _ _ _ _)
  have done := Shared.Pin.draw old history cmd fuel
  exact .conjIntro (.conjLeft done) (.conjIntro (.conjLeft (.conjRight done))
    (.conjIntro (.conjRight (.conjRight done)) ((Proof.conjRight out).eqTrans (Cutting.decide5 _ _ _ _ _ _))))

def trace (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k decide))
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g (.unary .succ j)
  let y := Decode.payload pc (TreeScan.argument x) (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  Formula.conj (first k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
    (.conj (doubled k init rest decide scanner a j table log (padLabels labels 1) shelf
      (pair (Batch.Mixed.reg k pol g j) y))
    (.conj (Shelf.valid k (header g).budget table dst.log dst.board log (size log) w ctx xs cs)
      (Tail.checks (padLabels labels 3) (snapshot k dst.log dst.board) ctx xs cs)))

def both
    (pre : Proof Δ (branchAt k init rest decide scanner a i table pc x log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (trace k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have h := beginCut pre en
  have shape := Proof.conjLeft (cutElim (rule := scanner) (x := x) (g := ctx)
    (.conjLeft en) (.conjRight en))
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have budget := Proof.conjRight site
  have children := SourceBudget.cutBounds shape (Proof.conjLeft (Proof.conjRight budget))
  have lt := Proof.conjLeft (Proof.conjLeft (Proof.conjRight children))
  have step := Proof.conjLeft (Proof.conjLeft h)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight step))
  have paid := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have entry := Ordinary.childOne (Proof.conjLeft budget) lt (Proof.conjLeft paid) (Proof.conjRight paid)
  have save := Proof.conjRight (Proof.conjLeft h)
  have old := Proof.conjLeft save
  have out := second old (.conjLeft (.conjRight save)) (.conjRight (.conjRight save)) (Ordinary.live entry)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft old)))
  exact .conjIntro h (.conjIntro out (Unary.carried (.conjLeft out) len
    (.conjLeft (.conjRight h)) (.conjRight (.conjRight h))))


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
