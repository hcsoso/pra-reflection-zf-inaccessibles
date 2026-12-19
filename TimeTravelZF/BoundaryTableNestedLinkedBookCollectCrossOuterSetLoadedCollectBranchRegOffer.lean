import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchRegular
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

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)

namespace Regular
open Ledger Path.Retain
set_option maxHeartbeats 600000
def prepared (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf X y d c m : Term n) :=
  let g := SourceBudget.input k a
  let emit := Service.emitAt k rest
  let decide := Service.update k fallback
  let pol := Block.policyAt k init emit decide
  let src := Batch.Mixed.now k pol g i
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  let N := (header g).budget
  let w := Seal.Regular.frame X y
  let nextLog := Cutting.extended k N .zero Seal.Regular.question .zero log w (Seal.Regular.stash d m) Seal.Regular.depsCtx src
  let tree := Cutting.cert k N .zero Seal.Regular.question .zero log w (Seal.Regular.stash d m) Seal.Regular.depsCtx src
  let x := Cutting.value k N .zero .zero w (Seal.Regular.stash d m) src
  let stack := Travel.snoc shelf (Service.Regular.Refill.pairTrees X y d c m)
  Formula.conj (pagesAt k init rest fallback a j nextLog)
    (Formula.conj (Permit.records (Permit.combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
    a j table nextLog stack (padLabels labels 2))
    (.conj (Book.current k init emit decide a j (padLabels labels 2) nextLog stack)
    (.conj (Internal.lower dst.grade .one)
      (Synthesis.inputs k init rest fallback a j table nextLog (padLabels labels 2) w stack
        (TreeScan.push Seal.Regular.goal Seal.Regular.depsCtx) (TreeScan.push (Service.Regular.Refill.argument y m x) (Seal.Regular.stash d m))
        (TreeScan.push (Service.Regular.Refill.witness w y m x tree) (Service.Regular.Refill.pairTrees X y d c m)) Seal.Regular.goal))))

def prepare
    (old : Proof Δ (entry k init rest fallback scanner a i table log labels shelf X y d c m))
    (audit : Proof Δ (pagesAt k init rest fallback a i log))
    (cmd : Proof Δ (Batch.Mixed.atPair k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      (SourceBudget.input k a) i)) :
    Proof Δ (prepared k init rest fallback scanner a i table log labels shelf X y d c m) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let N := (header g).budget
  have prev := Proof.conjLeft old
  have book := Proof.conjLeft (Proof.conjRight old)
  have info := Proof.conjRight (Proof.conjRight old)
  have controls := Proof.conjRight (Proof.conjRight info)
  have pin := Proof.conjLeft controls
  have ready := Proof.conjRight controls
  have draw := Shared.Pin.draw prev book cmd (Service.Regular.Refill.available (.conjRight (.conjRight pin)))
  have move := Proof.conjLeft draw
  have store := Shared.Pin.saveHere prev (.conjLeft info) ready draw
  have gate := Service.Regular.Refill.admit (src := src) log X d m pin
  have recs := Proof.conjLeft (Proof.conjRight draw)
  have cur := Proof.conjLeft recs
  have clock := Proof.conjRight cur
  have sync := Proof.conjRight clock
  let t := Cutting.memo k N .zero .zero (Seal.Regular.frame X y) (Seal.Regular.stash d m) src
  let r := reference log Seal.Regular.question Seal.Regular.depsCtx .zero .zero
  have grown := PageTest.grow (op := Collect.program k) (fun h => Book.pairSlot (PRA.under _ move) h)
    (Proof.conjRight (Proof.conjRight prev)) audit
  have safe := Shared.Pin.recordPin (src := src) (a := X) (y := y) (d := d) (m := m)
    (Proof.conjRight sync) grown (Service.Regular.Refill.cap k a) gate
  have source := Service.Regular.Refill.extendSource (t := t) r (Proof.conjLeft (Proof.conjRight recs)) (Proof.conjLeft gate)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft prev)))
  have out := Unary.carried move len (Proof.conjLeft ready) (Proof.conjLeft (Proof.conjRight ready))
  have pair := Proof.conjRight (Proof.conjRight move)
  have board := Proof.conjLeft (Proof.conjRight pair)
  have grade := replaceBound (Proof.conjLeft (Proof.conjRight (Proof.conjRight pair))).symmEq
    (.refl _) (Proof.conjLeft (Proof.conjRight info))
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  let p := Series.logAt k N src.log b .zero 1
  have diag := afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) (Supply.archive k dst.log) board
  have mem := Service.Regular.Refill.extract (a := X) (y := y) (d := d) (m := m) (c := c)
    (Proof.conjLeft (Proof.conjRight ready))
  have ticket := Service.Regular.Refill.callable (src := src) (dst := dst) table log d m (.conjLeft mem) gate
    (Service.Regular.Refill.cap k a) (.conjLeft pair) board
  have full := Service.Regular.Refill.closePair (a := X) (y := y) (d := d) (m := m) (c := c) (log := log)
    (labels := padLabels labels 2) (table := table) (N := N) (Links.target t r)
    (.conjIntro (.conjLeft out) (.conjIntro (.conjRight out) (.conjRight (.conjRight ready)))) diag ticket
  refine .conjIntro (.conjRight safe) ?_
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft cur) (.conjIntro (.conjLeft clock) (.conjIntro (.conjLeft sync) (.conjLeft safe))))
    (.conjIntro source (.conjLeft store))) (.conjIntro (.conjLeft (.conjRight store)) (.conjIntro grade
      (.conjIntro full (.conjIntro (.conjRight (.conjRight store)) (.conjIntro (memTail _ (memHead _ _)) (memHead _ _))))))


end Regular

end Table

end OrdinaryRoute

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
