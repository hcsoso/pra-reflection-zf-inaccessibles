import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRight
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

namespace Cutting

def child (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let d := Shared.update k (decideAt k decide)
  let pol := Block.policyAt k init (emitAt k rest) d
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let j := Term.unary .succ (.unary .succ i)
  let F := TreeScan.argument x
  let l := lhs x
  let newLog := extended k N pc F l log w xs ctx mid
  let c := cert k N pc F l log w xs ctx mid
  let y := value k N pc l w xs mid
  let G := TreeScan.push (Exit.neg F) ctx
  let X := TreeScan.push y xs
  let C := TreeScan.push c cs
  let pc' := Term.binary skipLeft pc l
  let next := Term.unary Schedule.selectCode
    (Decode.branch pc' (rhs x) w G X C newLog (Travel.snoc shelf cs))
  live k init (emitAt k rest) d scanner a j table pc' (rhs x) newLog
    (padLabels labels 3) w (Travel.snoc shelf cs) G X C next

def enter {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (Shared.update k (decideAt k decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (Shared.update k (decideAt k decide))
  let mid := Batch.Mixed.reg k pol g (.unary .succ i)
  let last := Batch.Mixed.reg k pol g (.unary .succ (.unary .succ i))
  have registered := registerCut pre en
  have run := Proof.conjLeft registered
  have history := Proof.conjRight registered
  have first := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft run))
  have lastStep := Proof.conjRight run
  have second := Proof.conjLeft lastStep
  have parent := Proof.conjLeft (Proof.conjRight (Proof.conjLeft pre))
  have right := rightBranch (.conjLeft (.conjRight lastStep)) (.conjRight (.conjRight lastStep))
    first (Proof.conjLeft second) parent en
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight second))
  have unpack := Decode.evaluate (Δ := Δ) k g last mid pc (TreeScan.argument x)
    (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  have eq := q.eqTrans (mapThree Prepare.router (.refl g) (.refl last)
    (mapOne Schedule.selectCode unpack))
  exact .conjIntro (.conjIntro (.conjLeft history) (.conjIntro (.conjLeft right)
    (.conjIntro (.conjLeft (.conjRight right)) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjRight history) (.conjIntro (.conjRight (.conjRight right)) eq))

def enterLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3) : Formula 0 :=
  (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp
    (live k init (emitAt k rest) (Shared.update k (decideAt k decide)) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled cutRule scanner (.var 8) (.var 3))
      (child k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)))))))))))))))))


def enterInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (enterLaw k init rest decide scanner) := by
  unfold enterLaw
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (enter (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Cutting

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
