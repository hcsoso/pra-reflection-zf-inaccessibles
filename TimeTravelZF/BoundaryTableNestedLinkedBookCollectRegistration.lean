import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSave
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

def source (mid : Row n) (N pc xs : Term n) (old : Proof Δ (SourceLog.holds k scanner p log))
    (data : Proof Δ (SourceLog.facts k scanner p (width k (debit mid.board)) F l w ctx)) :
    Proof Δ (SourceLog.holds k scanner p (extended k N pc F l log w xs ctx mid)) := by
  let t := memo k N pc l w xs mid
  let r := reference log F ctx .zero .zero
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have j := Annotation.head start
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  have eq := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact SourceLog.write old (SourceLog.change j.symmEq (sourceEq _ _ _ _ _).symmEq
    (Annotation.head frame).symmEq (Annotation.head (Annotation.tail frame)).symmEq
    eq.symmEq (.impIntro (PRA.under _ data)))


def protect (mid : Row n) (pc w xs : Term n)
    (old : Proof Δ (Safe.valid k N P b labels log))
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx))) :
    Proof Δ (Safe.valid k N P b labels (extended k N pc f l log w xs ctx mid)) := by
  let t := memo k N pc l w xs mid
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  have eq := Annotation.head frame
  refine Safe.ordinary old (reference log f ctx .zero .zero) (.impIntro ?_)
  exact .impElim (PRA.under _ (Cert.Vault.Special.checked proof))
    ((PRA.under _ eq.symmEq).eqTrans assumeEq)


def fitLeft (site : Proof Δ (localSite k scanner a table pc x w ctx src))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx))
    (eq : Proof Δ (.eq dst.board (Series.body k N src.log (debit src.board) .zero 1))) :
    Proof Δ (SourceLog.facts k scanner a (width k (debit dst.board))
      (TreeScan.argument x) (lhs x) w ctx) := by
  have facts := cutElim (rule := scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
  have shape := Proof.conjLeft facts
  have cost := Proof.conjRight (Proof.conjRight site)
  have branches := SourceBudget.cutBounds shape (Proof.conjLeft cost)
  have frame := Proof.conjRight cost
  have sizes := WidthScan.cutParts (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  let b := debit src.board
  have widthEq := (Frame.debitWidth (Δ := Δ) k dst.board).eqTrans
    ((mapOne (Machine.width k) eq).eqTrans
      ((widthAfter k N src.log b .zero .zero .one (.binary (Machine.upperEdges k) b .zero)).eqTrans
        (mapOne .succ (Frame.debitWidth _ _))))
  exact .conjIntro (.conjLeft (.conjRight facts)) (.conjIntro (.conjLeft (.conjRight sizes))
    (.conjIntro (.conjRight (.conjLeft (.conjRight branches)))
      (replaceBound widthEq.symmEq (.refl _) (withinNext (.conjLeft frame)))))

def registration (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let d := Shared.update k (decideAt k decide)
  let pol := Block.policyAt k init (emitAt k rest) d
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let j := Term.unary .succ (.unary .succ i)
  let dst := Batch.Mixed.now k pol g j
  let newLog := extended k (header g).budget pc (TreeScan.argument x) (lhs x) log w xs ctx mid
  Formula.conj (trace k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)
    (.conj (Records.ready k init (Block.tickets k (emitAt k rest)) (Block.updatesAt d) scanner
      a j table newLog (Travel.snoc shelf cs) (padLabels labels 3))
      (Book.holds k (padLabels labels 3) dst.log newLog (Travel.snoc shelf cs)))

def registerCut {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (Shared.update k (decideAt k decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (registration k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (Shared.update k (decideAt k decide))
  let mid := Batch.Mixed.now k pol g (.unary .succ i)
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  have run := both pre en
  have first := Proof.conjLeft run
  have one := Proof.conjLeft (Proof.conjLeft first)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft pre))
  have data := fitLeft (dst := mid) site en (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight one))))
  have ready := Proof.conjLeft (Proof.conjRight (Proof.conjLeft first))
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft ready)))
  have two := Proof.conjLeft (Proof.conjRight run)
  have pair := Proof.conjLeft two
  have rows := savedInputs pair len (.conjLeft (.conjRight first)) (.conjRight (.conjRight first))
  have out := Proof.conjRight two
  have endState := Proof.conjLeft out
  have old := Proof.conjRight endState
  have book := save (src := mid) (dst := dst) pc (TreeScan.argument x) (lhs x)
    (.conjLeft (.conjRight (.conjRight pair))) (.conjRight old) (.conjLeft (.conjRight out)) rows
  have now := Proof.conjLeft endState
  have clk := Proof.conjRight now
  have sync := Proof.conjRight clk
  exact .conjIntro run (.conjIntro (.conjIntro (.conjIntro (.conjLeft now) (.conjIntro (.conjLeft clk)
    (.conjIntro (.conjLeft sync) (protect mid pc w xs (.conjRight sync) (.conjLeft data)))))
    (.conjIntro (source mid _ pc xs (.conjLeft old) data) (.conjLeft book))) (.conjRight book))

def registrationLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3) : Formula 0 :=
  (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp
    (live k init (emitAt k rest) (Shared.update k (decideAt k decide)) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled cutRule scanner (.var 8) (.var 3))
      (registration k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)))))))))))))))))


def registrationInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (registrationLaw k init rest decide scanner) := by
  unfold registrationLaw
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (registerCut (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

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
