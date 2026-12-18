import TimeTravelZF.BoundaryTableNestedLinkedCollectTrace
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

def queuedAt (k : Nat) (init : Program 1) (rest decide : Program 3) (a i z y : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  Formula.eq (Block.queued k init rest decide g i)
    (Block.beginCollect (Batch.Mixed.reg k pol g i) z y)

def result (k : Nat) (init : Program 1) (rest decide : Program 3) (a i z y : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  Formula.conj (Batch.Mixed.pairResult k pol g i)
    (.conj (Batch.Mixed.pairResult k pol g (.unary .succ i))
    (.conj (Batch.Mixed.Linked.landed k pol g (Ordinary.bump 2 i)
      (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
      (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z))
      (.eq (Block.collectExit k init rest decide g i) (Block.endCollect k pol g i z y))))

def play {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx))
    (q : Proof Δ (queuedAt k init rest decide a i (ticket x ctx cs) y)) :
    Proof Δ (result k init rest decide a i (ticket x ctx cs) y) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let z := ticket x ctx cs
  have ready := Proof.conjLeft pre
  have pass := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ready))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have fuel := Pages.priced (Proof.conjLeft (Proof.conjRight site))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight site)))))
  have keys := Proof.impElim (Proof.impElim (startProof a i table pc x log labels w shelf ctx xs cs next) pre) en
  have paid := Proof.conjRight (Proof.conjRight keys)
  have cap := Proof.conjLeft (Proof.conjRight (Proof.conjRight paid))
  have credit := extendBound cap (incBound (Denials.positive _))
  have start : Proof Δ (Batch.Mixed.Linked.carrying k pol g i
      (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
      (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)) :=
    .conjIntro pass (.conjIntro (.conjLeft (Batch.Mixed.reached pass)) (.conjIntro grade (.conjLeft paid)))
  have trace := Block.traceCollect q
  have ops := Proof.conjLeft trace
  have both := Batch.Mixed.Linked.bothPairs start (.conjLeft ops) (.conjLeft (.conjRight ops)) (withinPrev fuel)
  have call := Proof.conjRight (Proof.conjRight ops)
  have last := Batch.Mixed.Linked.linkedReturn (.conjRight (.conjRight both)) (.conjLeft call) (.conjRight call) credit
  exact .conjIntro (.conjLeft both) (.conjIntro (.conjLeft (.conjRight both)) (.conjIntro last (.conjRight trace)))

def playLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next y : Term n) :=
  let z := ticket x ctx cs
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
    (.imp (queuedAt k init rest decide a i z y) (result k init rest decide a i z y)))

def playInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (playLaw k init rest decide scanner (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (play (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) assumeEq)))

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
