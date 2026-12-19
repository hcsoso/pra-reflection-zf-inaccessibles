import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectNextRoute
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

namespace GraphReply
open TreeScan.ClosedUse (form)
variable {args vals certs origin : Term n} {fallback : Program 3}

def routes (k : Nat) := LocalPair.routes k
def response (k : Nat) (fallback : Program 3) := LocalPair.respondLocal k fallback

def plainReply (k : Nat) (fallback : Program 3) :=
  let tail := switchAt 20 Thin.pop fallback
  switchAt 17 (Service.Regular.Initial.Resume.program k)
    (switchAt 4 (Service.Regular.Initial.choose Service.Regular.Initial.hold tail) tail)

def roofQueue (k : Nat) (init : Program 1) (run fallback : Program 3)
    (i g z args certs f log shelf origin r : Term n)
    (queue : Proof Δ (.eq (Block.queued k init run (Service.update k (response k fallback)) g i)
      (Service.request z args certs f log shelf origin)))
    (kind : Proof Δ (identifies .roofs (sourceF r) (Annotation.frame (note (selectedKey args certs f))))) :
    Proof Δ (.eq (Block.queued k init run (Service.update k (response k fallback)) g (.unary .succ i))
      (Output.answerCode k z g args certs f log shelf origin)) := by
  let pol := Block.policyAt k init run (Service.update k (response k fallback))
  let v := Batch.Mixed.reg k pol g i
  let u := Batch.Mixed.reg k pol g (.unary .succ i)
  let alt := routes k
  have mode := (Service.modeEq z args certs f log shelf origin).eqTrans (modeOfKind .roofs kind)
  have out := Proof.conjRight (Controller.output queue)
  have first := out.eqTrans (Service.Regular.route k (Call.minReply k alt)
    (Service.Regular.Refill.decider k (plainReply k fallback)) _ _ _ _)
  have skip := first.eqTrans (Service.Regular.skip (d := 4) Service.Regular.retain
    (Call.minReply k alt) (pair i v) u g mode)
  have go := skip.eqTrans (Service.Least.Routing.skipTwo (d := 3) _ _ _ _ _ mode)
  exact (go.eqTrans (hit _ _ _ _ _ mode)).eqTrans (Output.read _ _ _ _ _ _ _ _ _ _ _)


def graphQueue (k : Nat) (init : Program 1) (run fallback : Program 3)
    (i g z args certs f log shelf origin r : Term n)
    (queue : Proof Δ (.eq (Block.queued k init run (Service.update k (response k fallback)) g i)
      (Service.request z args certs f log shelf origin)))
    (kind : Proof Δ (identifies .collection (sourceF r) (Annotation.frame (note (selectedKey args certs f))))) :
    Proof Δ (.eq (Block.queued k init run (Service.update k (response k fallback)) g (.unary .succ i))
      (answerCode k z g args certs f log shelf origin)) := by
  let pol := Block.policyAt k init run (Service.update k (response k fallback))
  let v := Batch.Mixed.reg k pol g i
  let u := Batch.Mixed.reg k pol g (.unary .succ i)
  let alt := routes k
  have mode := (Service.modeEq z args certs f log shelf origin).eqTrans (modeOfKind .collection kind)
  have out := Proof.conjRight (Controller.output queue)
  have first := out.eqTrans (Service.Regular.route k (Call.minReply k alt)
    (Service.Regular.Refill.decider k (plainReply k fallback)) _ _ _ _)
  have skip := first.eqTrans (Service.Regular.skip (d := 5) Service.Regular.retain
    (Call.minReply k alt) (pair i v) u g mode)
  have go := skip.eqTrans (Service.Least.Routing.skipTwo (d := 4) _ _ _ _ _ mode)
  have next := go.eqTrans (miss (Output.program k) (route 7 (replyCode k) (route 8 (LocalPair.replyCode k) (route 9 Driver.hold (Driver.response k)))) (pair i v) u g (d := 6) (d' := 7) (by decide) mode)
  exact (next.eqTrans (hit _ _ _ _ _ mode)).eqTrans (GraphReply.read _ _ _ _ _ _ _ _ _ _ _)


def complete (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let back := response k fallback
  let g := SourceBudget.input k a
  let N := (header g).budget
  let run := roofDriver k rest
  let update := Service.update k back
  let pol := Block.policyAt k init run update
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let src := Batch.Mixed.now k pol g j
  let c := Shelf.returnedTree k N args certs f
  let v := frameAt k N args certs f
  let L := journal k N log v src
  let cs := certsAt k N log v c src
  Formula.conj (graphBirth k init rest back scanner a i table log labels tape w shelf args certs f origin)
    (.conj (guarded k init rest back scanner a i table log labels tape shelf args certs f)
      (.conj (Internal.lower (Batch.Mixed.now k pol g m).grade .one)
        (.eq (Block.queued k init run update g m) (Control.callState context cs goal L (snoc shelf .zero)))))

def resume (j : Nat)
    (h : Proof Δ (.conj (start (j+1) init (issueCode (j+1) rest) (response (j+1) fallback) scanner
        a i table log labels tape w shelf args vals certs f origin)
      (pagesAt (j+1) init (issueCode (j+1) rest) (response (j+1) fallback) a i log))) :
    Proof Δ (complete (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  let k := j+1
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k (response k fallback))
  let m := Term.unary .succ i
  let r := refAt (fst (selectedKey args certs f))
  have birth := issueGraph j h
  have guard₀ := protect j birth
  have nz := Proof.conjRight (Proof.conjRight guard₀)
  have act := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft birth)))
  have ret := Proof.conjLeft act
  have call := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have shape := Proof.conjRight (Proof.conjRight act)
  have queue := graphQueue k init (roofDriver k rest) fallback m g (Batch.Mixed.reg k pol g m)
    args certs f log shelf origin r call (.conjLeft shape)
  have landed := Proof.conjLeft (Proof.conjLeft ret)
  have one := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  have draw := Proof.conjLeft (Proof.conjRight birth)
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight draw))))
  have grade := replaceBound (eq.eqTrans one).symmEq (.refl _) (withinSelf .one)
  exact .conjIntro birth (.conjIntro guard₀ (.conjIntro grade
    (queue.eqTrans ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _)))))

def resumeInPRA (j : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (.conj (start (j+1) init (issueCode (j+1) rest) (response (j+1) fallback) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
          (pagesAt (j+1) init (issueCode (j+1) rest) (response (j+1) fallback) (.var 12) (.var 11) (.var 9)))
        (complete (j+1) init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (resume j (vals := .var 3) (.logical (.premise .zero)))


end GraphReply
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
