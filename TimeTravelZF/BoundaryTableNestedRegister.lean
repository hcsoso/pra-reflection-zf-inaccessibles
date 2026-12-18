import TimeTravelZF.BoundaryTableNestedRelease
import TimeTravelZF.BoundaryTablePageAdvance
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
variable {dst : Term n}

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

namespace Transfer

namespace Dest
open Cert.Vault.Special.Mixed (item guarded selectLive selectZero extract)
variable {gate : Program 1}
open Depth.Ledger
open Support.Check (which)
open Support.Check.Scope (bodyOf argsOf selection)
variable {labels : Term n}

namespace Safe
def triple (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (old : Proof Δ (valid k cfg.budget src₀.log src₀.board labels log)) :
    Proof Δ (valid k cfg.budget dst₀.log dst₀.board labels log) := by
  let b := debit src₀.board
  let N := cfg.budget
  let p := src₀.log
  let a := level k b x
  have before := relocate b (.refl p) old
  have first := appendPage (History.Insertion.base k N p b x) before
  have second := appendPage (History.Insertion.firstRoof k N p b x a) first
  exact relocate _ (.conjLeft step) (appendPage dst₀.board second)

def pairStep (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (valid k N (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board labels log)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (valid k N dst.log dst.board labels log) := by
  let src := Batch.Mixed.now k policy g i
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b .zero 1
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have first := appendPage u (relocate b (.refl src.log) old)
  exact relocate _ eq (appendPage u first)

def returnStep (step : Proof Δ (Batch.Mixed.returned k policy g i p b))
    (old : Proof Δ (valid k N (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board labels log)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (valid k N dst.log dst.board labels log) :=
  relocate _ (.conjLeft (.conjRight (.conjRight step))) old

open Support.Check.Origin (leftHole rightHole)

def grow (w c : Term n) (old : Proof Δ (valid k N p b labels log)) :
    Proof Δ (valid k N p b (labelsAfter labels w c) log) :=
  .conjIntro (.conjLeft old) (SetLog.advance (fun h => h)
    (fun hit => padKeep 6 (Travel.Birth.keep (Support.Check.Origin.label c (Env.obj w)) hit))
    (.conjRight old))

def admitSet (j v pc u : Term n)
    (paid : Proof Δ (Internal.lower (Travel.credit v) (required f)))
    (ok : Proof Δ (Support.Check.Scope.shape w))
    (nz : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (Entries.valid (Dest.inspect Seal.Back.replayGate) .zero
      (item i f j v pc .zero w u .zero .zero .zero .zero)) := by
  rw [← Support.Check.Scope.substTest] at ok
  have gate := (Support.Check.Scope.equation (Δ := Δ) i f j v pc .zero w u
    .zero .zero .zero .zero).eqTrans ((Inputs.Test.correct _ Support.Check.Scope.basic).give ok)
  have pass := SetLog.pass Seal.Regular.Gate.code gate
  have all := Minimum.Gate.fallbackPass Minimum.Gate.catalog pass
  have test := (fundingTest _ i f j v pc .zero w u .zero .zero .zero .zero).intro paid all
  exact (Dest.checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((selectZero _ _ (.refl .zero)).eqTrans ((selectLive _ _ nz).eqTrans test))

def register (pc f : Term n)
    (old : Proof Δ (valid k N src₀.log src₀.board labels log))
    (ok : Proof Δ (Support.Check.condition N (fst (snapshot k src₀.log src₀.board))
      (Pages.page k N src₀) .zero w))
    (origin : Proof Δ (Support.Check.Origin.check N labels f .zero w .zero .zero .zero .zero))
    (shape : Proof Δ (Support.Check.Scope.shape w))
    (nz : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (valid k N src₀.log src₀.board labels (nextLog k N log f src₀.log (debit src₀.board) pc w)) := by
  let p := src₀.log
  let b := debit src₀.board
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := roof (time k N p b .zero 0) N (indices x)
  let d := roof (time k N p b .zero 1) N (indices z)
  let u := Pages.page k N src₀
  have e := Mixed.freshTarget (Δ := Δ) log f x z x a d u a pc w
  have budget := Proof.conjLeft (Proof.conjRight (Proof.impElim origin (.refl .zero)))
  have paid := replaceBound (creditEq (time k N p b .zero 0) N (indices x)).symmEq (.refl _) budget
  have gate := admitSet (i := size log) x a pc u paid shape nz
  exact .conjIntro
    (Entries.append (.conjLeft old)
      ((mapTwo (Dest.inspect Seal.Back.replayGate) e (.refl _)).eqTrans gate))
    (.conjIntro
      (Entries.append (.conjLeft (.conjRight old)) (SetLog.admit
        ((mapTwo Support.Check.inspect e (.refl _)).eqTrans (Support.Check.encode _ _ _ _ _ _ _ _ _ ok))))
      (Entries.append (.conjRight (.conjRight old)) (SetLog.admit
        ((mapTwo Support.Check.Origin.inspect e (.refl _)).eqTrans
          (Support.Check.Origin.encode _ _ _ _ _ origin)))))

end Safe

end Dest

end Transfer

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
