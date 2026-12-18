import TimeTravelZF.BoundaryTableNestedLinkedTape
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

def insert (pc : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) (Batch.Mixed.now k policy g i) x)))
    (post : Proof Δ (Batch.Mixed.Linked.post k policy g i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)))
    (fuel : Proof Δ (Internal.lower (Frame.fuel (Batch.Mixed.now k policy g i).board) (.numeral 3)))
    (scope : Proof Δ (Support.Check.Scope.oneArg (width k (Batch.Mixed.now k policy g i).board) (Env.obj w) c))
    (paid : Proof Δ (prices (header g).budget c))
    (sync : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy g i).log)))
    (old : Proof Δ (Safe.valid k (header g).budget (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board labels log)) :
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (Labels.aligned k (header g).budget (labelsAfter labels w c)
      (finalLog k policy g i log pc w c src) dst) := by
  let src := Batch.Mixed.now k policy g i
  have lift (d : Nat) : Proof Δ (.eq (Ordinary.bump d (size labels)) (Ordinary.bump d (size src.log))) := by
    induction d with
    | zero => exact sync
    | succ d ih => exact mapOne .succ ih
  have eq := (clocks labels w c).eqTrans ((lift 7).eqTrans (postClock step post).symmEq)
  have facts := checkTriggers w (width k src.board) sync (withinPrev (.conjLeft paid))
    (withinPrev (.conjLeft (.conjRight paid))) (.conjRight (.conjRight paid))
  have left := Proof.conjLeft post
  have right := Proof.conjLeft (Proof.conjRight post)
  have back := Proof.conjRight (Proof.conjRight post)
  have pos := Frame.debitWidth (Δ := Δ) k src.board
  have mem₁ := Pages.fromDraw step fuel
  have mem₂ := Pages.keep left mem₁
  have hit₁ := Support.Check.left (Pages.demand mem₁ w c 3 pos) (Support.Check.savedTag _ _ _ _ _)
  have hit₂ := Support.Check.right (Pages.demand mem₂ w c 4 pos) (Support.Check.savedTag _ _ _ _ _)
  have first := Safe.register (src₀ := Batch.Mixed.now k policy g (.unary .succ i)) pc (leftHole c)
    (Safe.triple step (Safe.grow w c old)) hit₁ (.conjLeft facts)
    (Support.Check.Scope.build w (size src.log) 3 (Support.Check.Scope.leftForm scope))
    (savedLive _ _ _ (nodeLive _ _))
  have second := Safe.register (src₀ := Batch.Mixed.now k policy g (Ordinary.bump 2 i)) pc (rightHole c)
    (Safe.pairStep left first) hit₂ (.conjRight facts)
    (Support.Check.Scope.build w (size src.log) 4 (Support.Check.Scope.rightForm scope))
    (savedLive _ _ _ (nodeLive _ _))
  exact .conjIntro eq (Safe.relocate _ (.conjLeft (.conjRight (.conjRight back))) (Safe.pairStep right second))

def records (pre : Proof Δ (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs))
    (done : Proof Δ (exitAt k init rest decide a i x table log pc labels w y ctx cs)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g i
    let c := bodyArg x
    Proof Δ (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a (Ordinary.bump 4 i) table (finalLog k pol g i log pc w c src) (padLabels shelf 2)
      (labelsAfter labels w c)) := by
  have old := Proof.conjLeft pre
  have limit := Proof.conjLeft (Proof.conjRight pre)
  have logOK := Proof.conjLeft old
  have clock := Proof.conjRight (Proof.conjLeft logOK)
  have sync := Proof.conjRight clock
  have q := Proof.conjLeft (Proof.conjRight old)
  have h2 := Proof.conjRight (Proof.conjRight old)
  have h4 := Proof.conjRight (Proof.conjRight h2)
  have h5 := Proof.conjRight h4
  have keys := scan (Proof.conjLeft (Proof.conjRight h5)) (Proof.conjLeft h5)
  have path := Proof.conjLeft done
  have step := Proof.conjLeft path
  have run := Proof.conjLeft (Proof.conjRight path)
  have budget := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight path))))
  have pay := Active.pricesOf budget
  have rates : Proof Δ (prices (header (SourceBudget.input k a)).budget (bodyArg x)) :=
    .conjIntro (extendBound limit (.conjLeft pay))
      (.conjIntro (extendBound limit (.conjLeft (.conjRight pay))) (extendBound limit (.conjRight (.conjRight pay))))
  have checked := insert pc step run (Pages.priced (.conjLeft h2))
    (.conjIntro (.conjLeft h4) (.conjLeft keys)) rates (.conjLeft sync) (.conjRight sync)
  have ret := Proof.conjRight (Proof.conjRight run)
  exact .conjIntro (.conjIntro (.conjLeft ret) (.conjIntro (blockTape (.conjLeft clock) q run) checked))
    (through pc w (bodyArg x) step run (.conjRight logOK))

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
