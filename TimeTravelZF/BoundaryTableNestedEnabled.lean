import TimeTravelZF.BoundaryTableNestedRunning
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

def startState (k : Nat) (e : Bool) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx ann kids cs shelf : Term n) :=
  Formula.conj (running k (run e k init rest decide) scanner p i table pc x log w xs ctx cs shelf)
    (.conj (TreeScan.enabled cutRule scanner x ctx)
      (.eq (pendingAt e k init rest decide (SourceBudget.input k p) i)
        (requestAt x pc log w xs ctx ann kids cs shelf)))

def finishState (k : Nat) (e : Bool) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx ann kids cs shelf : Term n) :=
  let driver := run e k init rest decide
  let g := SourceBudget.input k p
  let j := Term.unary .succ (.unary .succ i)
  let F := TreeScan.argument x
  let l := lhs x
  let R := rhs x
  Formula.conj (.eq (.binary (program k) g (pendingAt e k init rest decide g j))
      (output k driver g i pc F l R log w xs ctx ann kids cs shelf))
    (.conj (running k driver scanner p j table (.binary skipLeft pc l) R
      (extendedLog k driver g i pc F l log w xs ctx ann kids) w
      (TreeScan.push (proofValue k driver g i pc l w xs) xs) (deniedCtx F ctx)
      (TreeScan.push (certAt k driver g i pc F l log w xs ctx ann kids) cs) (Travel.snoc shelf cs))
    (.conj (Placement.part table (.unary .succ pc) l)
      (.conj (TreeScan.provesAt scanner l (TreeScan.push F ctx))
        (.conj (WidthScan.valid l (size (Env.obj w))) (covered k p l)))))

def execute (old : Proof Δ (startState k one init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf)) :
    Proof Δ (finishState k one init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf) := by
  have enabled := Proof.conjLeft (Proof.conjRight old)
  have facts := cutElim (rule := scanner) (x := x) (g := ctx) (.conjLeft enabled) (.conjRight enabled)
  have args := launch (Proof.conjLeft old) enabled (Proof.conjRight (Proof.conjRight old))
  have done := runningRight args (Proof.conjRight (Proof.conjRight facts))
  have fields := Proof.conjRight (Proof.conjRight args)
  have children := Placement.cut (Proof.conjLeft fields)
  have prices := Proof.conjRight fields
  have cost := cut (Proof.conjLeft (Proof.conjRight prices))
  have sizes := Proof.conjRight (Proof.conjRight prices)
  have fit := WidthScan.cutParts (Proof.conjLeft (Proof.conjRight sizes))
  exact .conjIntro (.conjLeft done) (.conjIntro (.conjRight done)
    (.conjIntro children.left (.conjIntro (.conjLeft (.conjRight facts))
      (.conjIntro (.conjLeft (.conjRight fit)) (.conjLeft (.conjRight cost))))))

def enabledInPRA (k : Nat) (e : Bool) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (startState k e init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (finishState k e init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (execute (.logical (.premise .zero)))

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
