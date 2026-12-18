import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCut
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
variable {fallback : Program 3}

def pulse (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf y : Term n) :=
  let g := SourceBudget.input k a
  let d := Shared.update k (decideAt k fallback)
  let pol := Block.policyAt k init (emitAt k rest) d
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (Batch.Mixed.roofResult k pol g i)
    (.conj (Records.ready k init (Block.tickets k (emitAt k rest)) (Block.updatesAt d) scanner
      a j table log shelf (padLabels labels 1))
    (.conj (holds k (padLabels labels 1) dst.log log shelf)
      (.eq (Block.queued k init (emitAt k rest) d g j)
        (tagged 5 (pair (Batch.Mixed.reg k pol g j) y)))))

def play {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (Shared.update k (decideAt k fallback)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (sel : Proof Δ (.eq (.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)) (tagged 4 y))) :
    Proof Δ (pulse k init rest fallback scanner a i table log labels shelf y) := by
  let g := SourceBudget.input k a
  let d := Shared.update k (decideAt k fallback)
  let pol := Block.policyAt k init (emitAt k rest) d
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have r := Proof.conjLeft pre
  have old := Proof.conjLeft r
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have clock := Proof.conjRight cur
  have sync := Proof.conjRight clock
  have entry := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight r)))
  have nxt := (Proof.conjRight (Proof.conjRight (Proof.conjRight r))).eqTrans
    ((Schedule.selectEq _ _ _ _ _ _ _ _).symmEq.eqTrans sel)
  have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))).eqTrans
    ((mapThree Prepare.router (.refl _) (.refl _) nxt).eqTrans
      (Prepare.untouched (j := 4) (by decide) _ _ _))
  have output := Controller.output q
  have cmd := (Proof.conjLeft output).eqTrans (emit4 _ _ _ _ _ _)
  have state := Batch.Mixed.reached passed
  have step := Batch.Mixed.roofRun passed (Proof.conjLeft state) cmd (Ordinary.live entry)
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have count := (mapOne Lists.size pages).eqTrans (Target.appendSize src.log (debit src.board))
  have prior := Proof.conjRight old
  have records : Proof Δ (Records.holds k scanner a table dst.log log shelf) :=
    .conjIntro (.conjLeft prior) (Store.relocate pages
      (Store.growArchive (debit src.board) (.conjRight prior)))
  have len := Proof.conjLeft sync
  have safe := Proof.conjRight sync
  have extended : Proof Δ (Safe.valid k (header g).budget src.log src.board (padLabels labels 1) log) :=
    .conjIntro (.conjLeft safe) (SetLog.advance (fun h => h) (fun hit => padKeep 1 hit) (.conjRight safe))
  have growLabels : Ledger.Extends (rise labels) (rise (padLabels labels 1)) := by
    simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
    intro Γ j u h
    exact padKeep 1 h
  have book : Proof Δ (holds k (padLabels labels 1) dst.log log shelf) := by
    refine Book.grow ?_ growLabels len (.conjRight (.conjRight (.conjLeft state))) (.conjRight (.conjRight old))
      (.conjLeft (.conjRight pre))
    intro A j u slot
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans
      (Travel.Birth.old (cell (debit src.board) .zero) slot)
  have eq := (Labels.padded 1 len).eqTrans count.symmEq
  exact .conjIntro step (.conjIntro (.conjIntro (.conjIntro (.conjLeft step)
    (.conjIntro ((Labels.advancePlain (.conjLeft clock) cmd).eqTrans (Labels.single _ count)) (.conjIntro eq (Safe.relocate _ pages (Safe.appendPage dst.board (Safe.relocate (debit src.board) (.refl _) extended)))))) records)
    (.conjIntro book ((Proof.conjRight output).eqTrans (decide4 _ _ _ _ _ _))))


def first (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (Shared.update k (decideAt k decide))
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let y := payload pc (TreeScan.argument x) (lhs x) (rhs x) log w xs ctx .zero .zero cs shelf
  Formula.conj (pulse k init rest decide scanner a i table log labels shelf y)
    (.conj (Shelf.valid k (header g).budget table dst.log dst.board log (size log) w ctx xs cs)
      (checks (padLabels labels 1) (snapshot k dst.log dst.board) ctx xs cs))

def beginCut {next : Term n}
    (pre : Proof Δ (live k init (emitAt k rest) (Shared.update k (decideAt k decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (first k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have out := play pre (Schedule.cutCommand _ _ _ _ _ _ en)
  have r := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft r)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  exact .conjIntro out (carried (.conjLeft out) len (.conjLeft (.conjRight (.conjRight r)))
    (.conjLeft (.conjRight (.conjRight pre))))

def firstLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3) : Formula 0 :=
  (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp
    (live k init (emitAt k rest) (Shared.update k (decideAt k decide)) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled cutRule scanner (.var 8) (.var 3))
      (first k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)))))))))))))))))


def firstInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (firstLaw k init rest decide scanner) := by
  unfold firstLaw
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (beginCut (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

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
