import TimeTravelZF.BoundaryTableNestedLinkedSource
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

def both (k : Nat) (policy : Program 3) (g i z table log pc f h w y : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let mid := Batch.Mixed.now k policy g (.unary .succ i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 3 i)
  let v := Shelf.saved z
  let q := trip N z
  let log₁ := nextLog k N log f src.log (debit src.board) pc w
  let out := nextLog k N log₁ h mid.log (debit mid.board) pc y
  let suffix := Links.target (specialNote k N mid.log (debit mid.board) pc y) (specialRef log₁ h)
  Formula.conj (later k N dst v q table log f src.log (debit src.board) pc w suffix)
    (.conj (treeAt k N dst v q table out log f pc w src)
      (treeAt k N dst v q table out log₁ h pc y mid))

def land (table log pc : Term n)
    (left : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (right : Proof Δ (Batch.Mixed.pairResult k policy g (.unary .succ i)))
    (ret : Proof Δ (Batch.Mixed.Linked.landed k policy g (Ordinary.bump 2 i) (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)))
    (early : Proof Δ (Env.live (atKey k (header g).budget (Batch.Mixed.now k policy g i)) (Env.obj w)))
    (early₂ : Proof Δ (Env.live (atKey k (header g).budget
      (Batch.Mixed.now k policy g (.unary .succ i))) (Env.obj y)))
    (start : Proof Δ (.eq (Command.pointer (Batch.Mixed.now k policy g i).board) .zero))
    (first : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f))
    (second : Proof Δ (DiagonalRead.accepts (size (Env.obj y)) h))
    (cost₁ : Proof Δ (Internal.lower (header g).budget (.unary .succ (required f))))
    (cost₂ : Proof Δ (Internal.lower (header g).budget (.unary .succ (required h))))
    (cap₁ : Proof Δ (Internal.lower (Merge.cap (trip (header g).budget z)) (.unary .succ (required f))))
    (cap₂ : Proof Δ (Internal.lower (Merge.cap (trip (header g).budget z)) (.unary .succ (required h)))) :
    Proof Δ (both k policy g i z table log pc f h w y) := by
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let mid := Batch.Mixed.now k policy g (.unary .succ i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 3 i)
  let log₁ := nextLog k N log f src.log (debit src.board) pc w
  let t := specialNote k N mid.log (debit mid.board) pc y
  let suffix := Links.target t (specialRef log₁ h)
  have one := launchPair table log pc left early (withinPrev cost₁)
  have kept := grow suffix (keepDraw one right)
  have two := launchPair table log₁ pc right early₂ (withinPrev cost₂)
  have data := Proof.conjRight (Proof.conjRight ret)
  have pages := Proof.conjLeft data
  have board := Proof.conjLeft (Proof.conjRight data)
  have L := TableCopy.shift (dst₀ := dst) (v := Shelf.saved z) kept pages board (withinPrev cap₁)
  have R := TableCopy.shift (dst₀ := dst) (v := Shelf.saved z) two pages board (withinPrev cap₂)
  have tail := Proof.conjRight (Proof.conjRight (Proof.conjRight left))
  have spend := Proof.conjRight (Proof.conjRight (Proof.conjRight tail))
  have next := (Proof.conjRight spend).eqTrans start
  exact .conjIntro L (.conjIntro
    (Active.recover L first (Saved.nextTime _ _ _ _ _ 0) (pin _ _ _ start) (Reserve.floor cost₁ cap₁))
    (Active.recover R second (Saved.nextTime _ _ _ _ _ 0) (pin _ _ _ next) (Reserve.floor cost₂ cap₂)))

def trees (k : Nat) (policy : Program 3) (g i z table log pc w c : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let v := width k src.board
  let h := size src.log
  both k policy g (.unary .succ i) z table log pc (leftHole c) (rightHole c)
    (triggerFrame 3 w v c h) (triggerFrame 4 w v c h)

def activate (pc : Term n)
    (pre : Proof Δ (start k init rest decide scanner a i x table log labels w y shelf ctx xs cs))
    (limit : Proof Δ (Internal.lower (header (SourceBudget.input k a)).budget (amountAt (keyAt x ctx cs)))) :
    Proof Δ (trees k (Block.policyAt k init rest decide) (SourceBudget.input k a) i
      (keyAt x ctx cs) table log pc w (bodyArg x)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let u := debit src.board
  let o := pt w (firstArg x)
  have done := play pre
  have step := Proof.conjLeft done
  have run := Proof.conjLeft (Proof.conjRight done)
  have left := Proof.conjLeft run
  have legs := Proof.conjRight run
  have costs := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight done)))
  have rates := Proof.conjLeft costs
  have caps := Proof.conjRight costs
  have ctl := (History.Insertion.control (Δ := Δ) k (header g).budget src.log u o (level k u o)).eqTrans
    (Merge.controlEq (.refl u))
  have ptr := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (Proof.conjLeft (Proof.conjRight step)))))).eqTrans (rightField ctl)
  have h2 := Proof.conjRight (Proof.conjRight pre)
  have h4 := Proof.conjRight (Proof.conjRight h2)
  have h5 := Proof.conjRight h4
  have keys := scan (Proof.conjLeft (Proof.conjRight h5)) (Proof.conjLeft h5)
  have fit : Proof Δ (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) (bodyArg x)) :=
    .conjIntro (.conjLeft h4) (.conjLeft keys)
  have early := bothEarly (src₀ := src) step left (Proof.conjLeft h4) (bodyArg x)
  exact land table log pc left (.conjLeft legs) (.conjRight legs)
    (.conjLeft early) (.conjRight early) (ptr.eqTrans (.conjLeft (.conjLeft h2)))
    (leftWidth _ fit) (rightWidth _ fit)
    (extendBound limit (withinPrev (.conjLeft rates)))
    (extendBound limit (withinPrev (.conjLeft (.conjRight rates))))
    (.conjLeft caps) (.conjRight caps)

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
