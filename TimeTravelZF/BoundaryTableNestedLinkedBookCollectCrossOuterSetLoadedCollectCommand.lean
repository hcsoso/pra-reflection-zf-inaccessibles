import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectFiles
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

variable {args vals certs origin : Term n} {fallback : Program 3}

def issuePairFromQueue (k : Nat) (init : Program 1) (rest decide : Program 3)
    (i g z ctx cs f log shelf origin r : Term n)
    (queue : Proof Δ (.eq (Block.queued k init (roofDriver k rest) decide g i)
      (Service.request z ctx cs f log shelf origin)))
    (id₀ : Proof Δ (identifies .collection (sourceF r) (Annotation.frame (note (selectedKey ctx cs f))))) :
    Proof Δ (Batch.Mixed.atPair k (Block.policyAt k init (roofDriver k rest) decide) g i) := by
  let v := Batch.Mixed.reg k (Block.policyAt k init (roofDriver k rest) decide) g i
  let other := Collect.LocalPair.dispatchAt k (Driver.dispatch k)
  have tag := (mapOne .leftCode (mapOne .pred (Proof.conjLeft id₀))).eqTrans (headEq _ _)
  have mode := (Service.modeEq z ctx cs f log shelf origin).eqTrans (Service.large tag)
  have out := Proof.conjLeft (Controller.output queue)
  have first := out.eqTrans (Service.Regular.trigger k (Call.minEmit k other)
    (Service.Regular.Refill.roof (Collect.LocalPair.plainTicket rest)) _ _ _ _)
  have skip := first.eqTrans (Service.Regular.skip (d := 5) (Service.Regular.resetAt k)
    (Call.minEmit k other) i v g mode)
  have next := skip.eqTrans (Service.Least.Routing.skipTwo (d := 4) _ _ _ _ _ mode)
  have select := next.eqTrans (miss (ticket k) (route 7 Block.roofTicket (route 8 Collect.LocalPair.ticket (route 9 (Cutting.ticket k) (Driver.dispatch k)))) i v g
    (d := 6) (d' := 7) (by decide) mode)
  exact (select.eqTrans (hit _ _ i v g mode)).eqTrans (Block.roofEq _ _ _ _)

def graphBirth (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k fallback)
  Formula.conj (landing k init (issueCode k rest) fallback scanner a i table log labels tape w shelf args certs f origin)
    (produced .graph k pol scanner a (.unary .succ i) table log labels tape shelf
      (frameAt k (header g).budget args certs f))

def issueGraph (j : Nat)
    (h : Proof Δ (.conj (start (j+1) init (issueCode (j+1) rest) fallback scanner
        a i table log labels tape w shelf args vals certs f origin)
      (pagesAt (j+1) init (issueCode (j+1) rest) fallback a i log))) :
    Proof Δ (graphBirth (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  let k := j+1
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let r := refAt (fst (selectedKey args certs f))
  have result₀ := land h
  have ready₀ := Proof.conjLeft result₀
  have received₀ := Proof.conjLeft ready₀
  have act := Proof.conjLeft received₀
  have ret := Proof.conjLeft act
  have rows := Proof.conjRight received₀
  have passed := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft rows)))
  have call := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have shape := Proof.conjRight (Proof.conjRight act)
  have cmd := issuePairFromQueue k init rest (Service.update k fallback)
    m g (Batch.Mixed.reg k pol g m) args certs f log shelf origin r call (.conjLeft shape)
  have step := Batch.Mixed.pairRun passed (.conjLeft (Batch.Mixed.reached passed)) cmd
    (.conjLeft (.conjRight shape))
  have files := filePair rows (.conjLeft (.conjRight ready₀)) step
  have data := Proof.conjRight result₀
  exact .conjIntro result₀ (produce .graph j step files (.conjLeft data)
    (.conjLeft (.conjRight data)) (.conjRight (.conjRight data)))

def issueGraphInPRA (j : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (.conj (start (j+1) init (issueCode (j+1) rest) fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
          (pagesAt (j+1) init (issueCode (j+1) rest) fallback (.var 12) (.var 11) (.var 9)))
        (graphBirth (j+1) init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (issueGraph j (vals := .var 3) (.logical (.premise .zero)))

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
