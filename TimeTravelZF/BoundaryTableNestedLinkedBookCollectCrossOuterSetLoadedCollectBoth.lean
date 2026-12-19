import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectQueue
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

def resumed (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let run := roofDriver k rest
  let back := Service.update k (response k fallback)
  let pol := Block.policyAt k init run back
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame (note (selectedKey args certs f)) x
  let y := width k (Batch.Mixed.now k pol g j).board
  let cs := nextCerts v y c
  Formula.conj (continued k init rest (response k fallback) scanner a i table log labels w shelf args certs f origin)
    (.conj (nextRows k init rest (response k fallback) scanner a i table log labels tape shelf args certs f)
    (.conj (pagesAt k init (issueCode k rest) (response k fallback) a m log)
    (.conj (Internal.lower (Batch.Mixed.now k pol g m).grade .one)
      (.eq (Block.queued k init run back g m) (Control.callState nextCtx cs goalAt log shelf)))))

def resumeRoof
    (h : Proof Δ (.conj (secured k init rest (response k fallback) scanner a i table log labels tape w shelf args vals certs f origin)
      (pagesAt k init (issueCode k rest) (response k fallback) a i log))) :
    Proof Δ (resumed k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  have guarded₀ := Proof.conjLeft h
  have pre := Proof.conjLeft guarded₀
  have done := restart pre
  have answer := Proof.conjLeft done
  have landed := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft answer)))
  have one := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  have draw := Proof.conjLeft (Proof.conjLeft (Proof.conjRight answer))
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight draw))))
  have grade := replaceBound (eq.eqTrans one).symmEq (.refl _) (withinSelf .one)
  have nz := Proof.conjRight (Proof.conjRight done)
  have act := Proof.conjLeft answer
  have ret := Proof.conjLeft act
  have call := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have shape := Proof.conjRight (Proof.conjRight act)
  have next := roofQueue _ _ _ _ _ _ _ _ _ _ _ _ _ _ call (.conjLeft shape)
  have neg := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have more := PageTest.afterTrip (Proof.conjRight h) (Proof.conjLeft pre) ret neg
  have recs := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ret))
  have store := Proof.conjRight (Proof.conjRight recs)
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight draw))
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k (response k fallback))
  let src := Batch.Mixed.now k pol (SourceBudget.input k a) (.unary .succ i)
  have audit := PageTest.keepPages pages (PageTest.singleDraw (debit src.board) store (Proof.conjRight more))
  exact .conjIntro done (.conjIntro (preserveRows guarded₀) (.conjIntro audit (.conjIntro grade
    (next.eqTrans ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))))))

def resumeRoofInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (.conj (secured k init rest (response k fallback) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
          (pagesAt k init (issueCode k rest) (response k fallback) (.var 12) (.var 11) (.var 9)))
        (resumed k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (resumeRoof (vals := .var 3) (.logical (.premise .zero)))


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
