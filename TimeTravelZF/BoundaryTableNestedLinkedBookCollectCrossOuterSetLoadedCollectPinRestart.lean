import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPinHistory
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

namespace Pin
open Service.Regular
open Service.Regular.Refill
def restartAt (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i table log labels shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let j := Term.unary .succ (.unary .succ i)
  let src := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let m := Service.Regular.Refill.payload k g args certs f
  let nextLog := Cutting.extended k (header g).budget .zero Seal.Regular.question .zero log
    (Seal.Regular.frame X y) (Seal.Regular.stash d m) Seal.Regular.depsCtx src
  let w := Seal.Regular.frame X y
  let N := (header g).budget
  let c := Env.get (savedTrees shelf z) .zero
  let tree := Cutting.cert k N .zero Seal.Regular.question .zero log w (Seal.Regular.stash d m) Seal.Regular.depsCtx src
  let x := Cutting.value k N .zero .zero w (Seal.Regular.stash d m) src
  let stack := Travel.snoc shelf (Service.Regular.Refill.pairTrees X y d c m)
  Synthesis.inputs k init (emitCode k rest) (updateCode k fallback)
    a (.unary .succ j) table nextLog (padLabels labels 2) w stack
    (TreeScan.push Seal.Regular.goal Seal.Regular.depsCtx) (TreeScan.push (Service.Regular.Refill.argument y m x) (Seal.Regular.stash d m))
    (TreeScan.push (Service.Regular.Refill.witness w y m x tree) (Service.Regular.Refill.pairTrees X y d c m)) Seal.Regular.goal

def restartHere
    (deep : Proof Δ (Deep.Saved.valid log shelf))
    (done : Proof Δ (resultAt k init rest fallback scanner a i table log labels shelf args certs f origin)) :
    Proof Δ (restartAt k init rest fallback a i table log labels shelf args certs f) := by
  have st := Proof.conjLeft done
  have ready := Proof.conjLeft (Proof.conjRight done)
  have prev := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight st)))
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft prev)))
  have move := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight done)))
  have out := Unary.carried move len (Proof.conjLeft ready) (Proof.conjLeft (Proof.conjRight ready))
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := policyAt k init rest fallback
  let j := Term.unary .succ (.unary .succ i)
  let src := Batch.Mixed.now k pol g j
  let dst := Batch.Mixed.now k pol g (.unary .succ j)
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  let p := Series.logAt k N src.log b .zero 1
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight move)))
  have diag := afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) (Supply.archive k dst.log) board
  let z := selectedKey args certs f
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let m := Service.Regular.Refill.payload k g args certs f
  let c := Env.get (savedTrees shelf z) .zero
  let t := Cutting.memo k N .zero .zero (Seal.Regular.frame X y) (Seal.Regular.stash d m) src
  let r := reference log Seal.Regular.question Seal.Regular.depsCtx .zero .zero
  have hist := Proof.conjLeft (registerHere deep done)
  have pair := Proof.conjRight (Proof.conjRight move)
  have edge := Proof.conjLeft (Proof.conjRight (renewAt st))
  have gate := Service.Regular.Refill.admit (src := src) log X d m (.conjLeft (renewAt st))
  have ticket := Service.Regular.Refill.callable (src := src) (dst := dst) table log _ _ edge gate (Service.Regular.Refill.cap k a)
    (.conjLeft pair) (.conjLeft (.conjRight pair))
  have full := Service.Regular.Refill.closePair (a := X) (y := y) (d := d) (m := m) (c := c) (log := log)
    (labels := padLabels labels 2) (table := table) (N := N) (Links.target t r)
    (.conjIntro (.conjLeft out) (.conjIntro (.conjRight out) (.conjRight (.conjRight ready)))) diag ticket
  exact .conjIntro full
    (.conjIntro (.conjRight (.conjRight hist)) (.conjIntro (memTail _ (memHead _ _)) (memHead _ _)))


end Pin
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
