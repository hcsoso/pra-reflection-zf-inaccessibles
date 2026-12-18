import TimeTravelZF.BoundaryTableNestedActiveService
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

open Support.Check.Origin (leftHole rightHole)

def treeAt (k : Nat) (N : Term n) (dst : Row n) (v q table out log f pc w : Term n) (src : Row n) :=
  let p := src.log
  let b := debit src.board
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let t := specialNote k N p b pc w
  let r := specialRef log f
  let u := Series.body k N p b .zero 1
  let code := cert k v q t r w f u .zero (time k N p b .zero 0) (time k N p b .zero 1)
    N (indices x) (indices z)
  archived k N table dst.log dst.board out (size out) (Nested.Right.moved k v w) (Exit.neg f)
    (Copy.payload k v t) code

def both (k : Nat) (policy : Program 3) (g i p b table log pc f h w y : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let mid := Batch.Mixed.now k policy g (.unary .succ i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 3 i)
  let v := Batch.Mixed.callerPage k N p b
  let q := Batch.Mixed.callerFields k N p b
  let log₁ := nextLog k N log f src.log (debit src.board) pc w
  let out := nextLog k N log₁ h mid.log (debit mid.board) pc y
  Formula.conj (treeAt k N dst v q table out log f pc w src)
    (treeAt k N dst v q table out log₁ h pc y mid)

def recoverBoth (old : Proof Δ (bothSaved k policy g i p b table log pc f h w y))
    (rights : Proof Δ (Batch.Mixed.rights k policy g i p b L))
    (pairOK : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (start : Proof Δ (.eq (Command.pointer (Batch.Mixed.now k policy g i).board) .zero))
    (first : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f))
    (second : Proof Δ (DiagonalRead.accepts (size (Env.obj y)) h))
    (paid₁ : Proof Δ (Internal.lower (header g).budget (.unary .succ (.unary .succ (required f)))))
    (paid₂ : Proof Δ (Internal.lower (header g).budget (.unary .succ (.unary .succ (required h))))) :
    Proof Δ (both k policy g i p b table log pc f h w y) := by
  have cut := Proof.conjLeft (Proof.conjRight (Proof.conjRight rights))
  have one := replaceBound cut.symmEq (.refl _) (prevAllowance paid₁)
  have two := replaceBound cut.symmEq (.refl _) (prevAllowance paid₂)
  have tail := Proof.conjRight (Proof.conjRight (Proof.conjRight pairOK))
  have spend := Proof.conjRight (Proof.conjRight (Proof.conjRight tail))
  have next := (Proof.conjRight spend).eqTrans start
  exact .conjIntro
    (recover (.conjLeft old) first (Saved.nextTime _ _ _ _ _ 0) (pin _ _ _ start) one)
    (recover (.conjRight old) second (Saved.nextTime _ _ _ _ _ 0) (pin _ _ _ next) two)

def room (k : Nat) (N w c : Term n) (src : Row n) :=
  let v := width k src.board
  let h := size src.log
  Formula.conj (.eq (Command.pointer src.board) .zero)
    (.conj (DiagonalRead.accepts (size (Env.obj (triggerFrame 3 w v c h))) (leftHole c))
    (.conj (DiagonalRead.accepts (size (Env.obj (triggerFrame 4 w v c h))) (rightHole c))
    (.conj (Internal.lower N (.unary .succ (.unary .succ (required (leftHole c)))))
      (Internal.lower N (.unary .succ (.unary .succ (required (rightHole c))))))))

def trees (k : Nat) (policy : Program 3) (g i p b table log pc w c : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let v := width k src.board
  let h := size src.log
  both k policy g (.unary .succ i) p b table log pc (leftHole c) (rightHole c)
    (triggerFrame 3 w v c h) (triggerFrame 4 w v c h)

def activate (old : Proof Δ (Block.finished k init rest decide a i x p b table log pc labels w c y))
    (step : let g := SourceBudget.input k a
      let pol := Block.policyAt k init rest decide
      Proof Δ (matchesRow (Batch.Mixed.now k pol g (.unary .succ i))
        (History.Insertion.issue k (header g) (Batch.Mixed.now k pol g i) x)))
    (space : Proof Δ (room k (header (SourceBudget.input k a)).budget w c
      (Batch.Mixed.now k (Block.policyAt k init rest decide) (SourceBudget.input k a) i))) :
    Proof Δ (trees k (Block.policyAt k init rest decide) (SourceBudget.input k a) i p b table log pc w c) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let u := debit src.board
  have ctl := (History.Insertion.control (Δ := Δ) k (header g).budget src.log u x (level k u x)).eqTrans
    (Merge.controlEq (.refl u))
  have ptr := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (Proof.conjLeft (Proof.conjRight step)))))).eqTrans (rightField ctl)
  have start := ptr.eqTrans (.conjLeft space)
  have saved := Proof.conjRight (Proof.conjLeft (Proof.conjLeft (Proof.conjRight old)))
  have run := Proof.conjLeft old
  have rights := Proof.conjRight (Proof.conjRight (Proof.conjRight run))
  have rest₁ := Proof.conjRight space
  have rest₂ := Proof.conjRight rest₁
  have rest₃ := Proof.conjRight rest₂
  exact recoverBoth saved rights (.conjLeft run) start (.conjLeft rest₁) (.conjLeft rest₂)
    (.conjLeft rest₃) (.conjRight rest₃)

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
