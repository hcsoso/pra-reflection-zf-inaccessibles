import TimeTravelZF.BoundaryTableNestedLinkedBookCollectBorn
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

def branchReady (k : Nat) (scanner : Program 3)
    (a N table pc F l R log labels w ctx xs cs : Term n) (mid dst : Row n) :=
  let newLog := extended k N pc F l log w xs ctx mid
  let c := cert k N pc F l log w xs ctx mid
  let y := value k N pc l w xs mid
  let G := TreeScan.push (Exit.neg F) ctx
  let X := TreeScan.push y xs
  let C := TreeScan.push c cs
  Formula.conj (localSite k scanner a table (.binary skipLeft pc l) R w G dst)
    (.conj (Shelf.valid k N table dst.log dst.board newLog (size newLog) w G X C)
      (checks labels (snapshot k dst.log dst.board) G X C))

def rightBranch (rows : Proof Δ (Shelf.valid k (header (SourceBudget.input k a)).budget
      table (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ (.unary .succ i))).log
      (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ (.unary .succ i))).board
      log (size log) w ctx xs cs))
    (chk : let dst := Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ (.unary .succ i))
           Proof Δ (checks labels (snapshot k dst.log dst.board) ctx xs cs))
    (one : Proof Δ (Batch.Mixed.roofResult k policy (SourceBudget.input k a) i))
    (two : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) (.unary .succ i)))
    (parent : Proof Δ (localSite k scanner a table pc x w ctx
      (Batch.Mixed.now k policy (SourceBudget.input k a) i)))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    let g := SourceBudget.input k a
    let mid := Batch.Mixed.now k policy g (.unary .succ i)
    let dst := Batch.Mixed.now k policy g (.unary .succ (.unary .succ i))
    Proof Δ (branchReady k scanner a (header g).budget table pc (TreeScan.argument x)
      (lhs x) (rhs x) log labels w ctx xs cs mid dst) := by
  let g := SourceBudget.input k a
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let mid := Batch.Mixed.now k policy g (.unary .succ i)
  let dst := Batch.Mixed.now k policy g (.unary .succ (.unary .succ i))
  let F := TreeScan.argument x
  let l := lhs x
  have facts := cutElim (rule := scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
  have eq := Proof.conjLeft facts
  have site := Placement.place (Placement.expand (Proof.conjLeft parent) (mapOne tableCode eq))
  have prices := Proof.conjRight parent
  have entry := transferCost eq (Proof.conjLeft prices)
  have cost := replaceBound (.refl _) (SourceBudget.demandEq eq) (Proof.conjLeft (Proof.conjRight prices))
  have envs := Proof.conjRight (Proof.conjRight prices)
  have fit := WidthScan.cutParts (WidthScan.change eq (.refl _) (Proof.conjLeft (Proof.conjRight envs)))
  have covered := Fresh.cut cost
  have funds : Proof Δ (SourceBudget.funds N src.board (cutCell F ctx l (rhs x))) :=
    .conjIntro entry (extendBound (Fresh.spare k a cost) (withinNext (withinSelf _)))
  have branches := Proof.conjRight (SourceBudget.cutBounds (.refl _) (Proof.conjRight funds))
  have first := Proof.conjRight (Proof.conjRight (Proof.conjRight one))
  have pair := Proof.conjRight (Proof.conjRight two)
  have second := Proof.conjRight pair
  have debit1 := Proof.conjRight (Proof.conjRight (Proof.conjRight first))
  have debit2 := Proof.conjRight (Proof.conjRight (Proof.conjRight second))
  have room := SourceBudget.liveChild funds (Proof.conjLeft branches) debit1
  have saved := ChoiceBatch.child funds (Proof.conjLeft branches) debit1
    (savedCost k N mid (Ordinary.live (Proof.conjLeft room)))
  have liveRight := ChoiceBatch.child funds (Proof.conjRight branches) debit1 debit2
  have left := fitLeft (dst := mid) parent en (Proof.conjLeft first)
  have early := Proof.conjRight (Proof.conjRight (Proof.conjRight left))
  have born := newborn (mid := mid) (dst := dst) log xs site (Proof.conjLeft fit)
    (Proof.conjLeft covered) early (Proof.conjLeft pair) (Proof.conjLeft second) saved liveRight
  have widthEq := (mapOne (Machine.width k) (Proof.conjLeft second)).eqTrans
    ((Unary.widthPair k N mid.log mid.board).eqTrans
      (mapOne .succ (mapOne .succ (Frame.debitWidth k mid.board).symmEq)))
  have grade := (Proof.conjLeft (Proof.conjRight second)).eqTrans (Proof.conjLeft (Proof.conjRight first))
  let t := memo k N pc l w xs mid
  let target := Links.target t (reference log F ctx .zero .zero)
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log target).symmEq (.refl _)
    (withinNext (withinSelf _))
  have head := guards (Δ := Δ) labels (snapshot k dst.log dst.board) w F
    (value k N pc l w xs mid) (ptr k N pc F l log w xs ctx mid)
  refine .conjIntro ?_ (.conjIntro (Shelf.insert (Shelf.increase le (Shelf.extendLog target rows)) born)
    (.conjIntro (Ledger.Physical.add (.conjLeft chk) (.conjLeft head))
      (TreeCheck.add (.conjRight chk) (.conjRight head))))
  exact .conjIntro (Placement.cut site).right (.conjIntro (.conjLeft liveRight)
    (.conjIntro (.conjRight (.conjRight covered))
    (.conjIntro (replaceBound widthEq.symmEq (.refl _) (withinNext (withinNext early)))
    (.conjIntro (.conjRight (.conjRight fit)) (.conjIntro
      (replaceBound grade.symmEq (.refl _) (.conjLeft (.conjRight (.conjRight envs))))
      (.conjRight (.conjRight facts)))))))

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
