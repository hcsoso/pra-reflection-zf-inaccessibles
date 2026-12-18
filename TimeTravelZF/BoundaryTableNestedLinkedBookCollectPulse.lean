import TimeTravelZF.BoundaryTableNestedLinkedBookCollectProgress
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

namespace Unary

def emitAt (rest : Program 3) := switchAt 8 Block.roofTicket rest

def resumeCode : Program 3 :=
  Prepare.router.apply₃ (.proj 2) regPart (Schedule.selectCode.apply₁ Thin.pop)

def decideAt (fallback : Program 3) := switchAt 8 resumeCode fallback

def emitEq (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt rest)) i (pair v (tagged 7 x)) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) :=
  (Dispatch.skip (j := 7) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 7 _ _ _ _ _ _).eqTrans (Block.roofEq _ _ _ _)))))

def resumeEq (i v g x : Term n) :
    Proof Δ (.eq (.ternary resumeCode i (pair v (tagged 7 x)) g)
      (.ternary Prepare.router g v (.unary Schedule.selectCode x))) := by
  let σ := Generate.triple i (pair v (tagged 7 x)) g
  exact ternaryComp Prepare.router (.proj 2) regPart _ σ (.equation (.proj 2 σ))
    (regEq i g (.refl _)) (unaryComp Schedule.selectCode Thin.pop σ (Thin.popEq _ _ _ _))

def decideEq (k : Nat) (fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (Shared.update k (decideAt fallback))) i (pair v (tagged 7 x)) g)
      (.ternary Prepare.router g v (.unary Schedule.selectCode x))) :=
  (Dispatch.skip (j := 7) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 7) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 7 _ _ _ _ _ _).eqTrans (resumeEq _ _ _ _))))))

variable {fallback : Program 3}

def pulse (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels shelf y : Term n) :=
  let g := SourceBudget.input k a
  let d := Shared.update k (decideAt fallback)
  let pol := Block.policyAt k init (emitAt rest) d
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  Formula.conj (Batch.Mixed.pairResult k pol g i)
    (.conj (Records.ready k init (Block.tickets k (emitAt rest)) (Block.updatesAt d) scanner
      a j table log shelf (padLabels labels 2))
    (.conj (holds k (padLabels labels 2) dst.log log shelf)
      (.eq (Block.queued k init (emitAt rest) d g j)
        (.ternary Prepare.router g (Batch.Mixed.reg k pol g j) (.unary Schedule.selectCode y)))))

def play {next : Term n}
    (pre : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt fallback)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (sel : Proof Δ (.eq (.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)) (tagged 7 y))) :
    Proof Δ (pulse k init rest fallback scanner a i table log labels shelf y) := by
  let g := SourceBudget.input k a
  let d := Shared.update k (decideAt fallback)
  let pol := Block.policyAt k init (emitAt rest) d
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
      (Prepare.untouched (j := 7) (by decide) _ _ _))
  have output := Controller.output q
  have cmd := (Proof.conjLeft output).eqTrans (emitEq _ _ _ _ _ _)
  have state := Batch.Mixed.reached passed
  have step := Batch.Mixed.pairRun passed (Proof.conjLeft state) cmd (Ordinary.live entry)
  have records := skipPair step (Proof.conjRight old)
  have len := Proof.conjLeft sync
  have safe := Proof.conjRight sync
  have extended : Proof Δ (Safe.valid k (header g).budget src.log src.board (padLabels labels 2) log) :=
    .conjIntro (.conjLeft safe) (SetLog.advance (fun h => h) (fun hit => padKeep 2 hit) (.conjRight safe))
  have growLabels : Ledger.Extends (rise labels) (rise (padLabels labels 2)) := by
    simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
    intro Γ j u h
    exact padKeep 2 h
  have book : Proof Δ (holds k (padLabels labels 2) dst.log log shelf) := by
    refine Book.grow ?_ growLabels len (.conjRight (.conjRight (.conjLeft state))) (.conjRight (.conjRight old))
      (.conjLeft (.conjRight pre))
    intro A j u slot
    exact pairSlot (PRA.under A step) slot
  have eq := (Labels.padded 2 len).eqTrans (doubleClock step).symmEq
  exact .conjIntro step (.conjIntro (.conjIntro (.conjIntro (.conjLeft step)
    (.conjIntro (Labels.pairTape (.conjLeft clock) cmd step) (.conjIntro eq (Safe.pairStep step extended)))) records)
    (.conjIntro book ((Proof.conjRight output).eqTrans (decideEq _ _ _ _ _ _))))

end Unary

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
