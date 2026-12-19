import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReentryGuard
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
open Path.Retain

def branchAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels tape w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let run := Service.emitAt k (emitCode k rest)
  let back := Service.update k (updateCode k fallback)
  let pol := policyAt k init rest fallback
  let src := Batch.Mixed.now k pol g i
  let next := Term.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)
  Formula.conj (packedRows k init run back scanner a i table log labels tape w shelf ctx xs cs)
    (.conj (pagesAt k init (emitCode k rest) (updateCode k fallback) a i log)
      (.conj (Selected.localSite k scanner a table pc x w ctx src)
        (.eq (Block.queued k init run back g i) (.ternary Prepare.router g (Batch.Mixed.reg k pol g i) next))))

def resumedAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f : Term n) :=
  let N := (header (SourceBudget.input k a)).budget
  let z := selectedKey args certs f
  branchAt k init rest fallback scanner a (.unary .succ i) table (.unary .succ (counter (note z)))
    (Annotation.left (note z)) log labels tape (Shelf.target args certs f) shelf
    (TreeScan.push (Shelf.source z) (savedCtx z))
    (TreeScan.push (valueAt k N args certs f) (savedXs z))
    (TreeScan.push (Shelf.returnedTree k N args certs f) (savedTrees shelf z))

def resume
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey args certs f))))) :
    Proof Δ (resumedAt k init rest fallback scanner a i table log labels tape shelf args certs f) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  have h := trip old nz
  have step := Proof.conjLeft h
  have out := Proof.conjRight h
  have data := Proof.conjLeft (Proof.conjLeft old)
  have rows := Proof.conjLeft (Proof.conjRight data)
  have checks := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have chk := Proof.conjLeft checks
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have neg := Proof.conjLeft body
  have pos := Proof.conjLeft (Proof.conjRight body)
  have run := Proof.conjLeft step
  have result := Proof.conjRight step
  have saved := Proof.conjRight result
  have lookup := Proof.conjRight saved
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft lookup)))
  have tail := Proof.conjRight lookup
  have site := Selected.ordinary (policy := pol) (g := g) (i := i)
    (Proof.conjRight (Shelf.fromContext rows neg)) run row nz
  have top := Returning.deliver (policy := pol) (g := g) (i := i) rows chk neg pos run (Proof.conjLeft tail)
  have hist := ArithmeticReturn.deliver (policy := pol) (g := g) (i := i)
    rows (.conjRight checks) neg pos run (.conjLeft tail)
  have ctx := Proof.conjRight tail
  have cert := Proof.conjRight top
  have base := Proof.conjRight ctx
  have pages := PageTest.keepPages (op := Collect.program k) (.conjLeft (.conjRight (.conjRight run)))
    (Proof.conjLeft (Proof.conjRight old))
  refine .conjIntro (.conjIntro ?_ (protect old h)) (.conjIntro pages (.conjIntro site ?_))
  · exact .conjIntro (.conjLeft result) (.conjIntro (Shelf.insert (.conjLeft ctx) (.conjLeft top))
      (.conjIntro (.conjLeft saved) (.conjIntro (.conjIntro
        (Ledger.Physical.add (.conjLeft base) (.conjLeft cert))
        (TreeCheck.add (.conjRight base) (.conjRight cert))) hist)))
  · exact out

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
