import TimeTravelZF.BoundaryTableNestedWitness
import TimeTravelZF.BoundaryTableNestedDiagonal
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

namespace Thin

namespace Instance

def command (pc w xs cs log shelf : Term n)
    (en : Proof Δ (TreeScan.enabled Inst.rule Replace.scanner x ctx)) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (requestFor pc x w ctx xs cs log shelf)) := by
  let d := TreeScan.argument x
  have shape := Proof.conjLeft (Cert.Vault.instFacts en)
  have cell : Proof Δ (.eq x (unaryCell 7 d ctx (lhs x))) :=
    shape.eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl .one)
      (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 7)) (PairRange.allPairs d)) (.refl ctx))) (.refl _))
  exact (selectEq _ _ _ _ _ _ _ _).eqTrans
    ((Path.no (miss (j := 3) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 0) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (differentUnary (j := 1) (by decide) cell) _ _).eqTrans
    ((Path.no (differentUnary (j := 3) (by decide) cell) _ _).eqTrans
    ((Path.no (miss (j := 2) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (differentUnary (j := 6) (by decide) cell) _ _).eqTrans (Path.yes cell _ _)))))))

def service (pc log shelf : Term n)
    (h : Proof Δ (TreeScan.enabled Inst.rule Replace.scanner x ctx))
    (zero : Proof Δ (.eq (Annotation.left (note (keyAt x w ctx xs cs))) .zero)) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (waiting (Control.callState (context ctx (fst (TreeScan.argument x))) (trees x w ctx xs cs) (tagTerm 10 (fst (TreeScan.argument x))) log shelf) (branch pc x w ctx xs cs log shelf))) :=
  (command _ _ _ _ _ _ h).eqTrans
    ((mapThree .ifZero zero (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def start (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  Formula.conj (state k init rest decide Replace.scanner p i table pc x log w xs ctx cs shelf)
    (.conj (TreeScan.enabled Inst.rule Replace.scanner x ctx)
      (nonzeroTerm (Annotation.left (note (keyAt x w ctx xs cs)))))

def finish (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i table x log w xs ctx cs shelf : Term n) :=
  let f := fst (TreeScan.argument x)
  arrivalAt k init rest decide Replace.scanner p i table (tagTerm 10 f) log
    (context ctx f) (trees x w ctx xs cs) shelf

def runInstance (e : Proof Δ (start k init rest decide p i table pc x log w xs ctx cs shelf)) :
    Proof Δ (finish k init rest decide p i table x log w xs ctx cs shelf) := by
  let F := tagTerm 10 (fst (TreeScan.argument x))
  have old := Proof.conjLeft e
  have conditions := Proof.conjRight e
  have en := Proof.conjLeft conditions
  have diag := Reflexivity.checked (Proof.conjLeft (Proof.conjLeft old))
  have nz := Proof.conjRight conditions
  have start₀ := Proof.conjLeft old
  have archive := Proof.conjRight old
  have extra := Proof.conjRight archive
  have src := Proof.conjRight (Proof.conjRight start₀)
  have env := Proof.conjRight (Proof.conjRight src)
  have rows := Proof.conjRight (Proof.conjRight env)
  have result := instantiate (.conjIntro (.conjLeft rows) (.conjIntro (.conjLeft env)
    (.conjIntro diag (.conjIntro (.conjLeft (.conjRight env)) en))))
  exact fire (.conjLeft start₀) (.conjRight result) (.conjLeft (.conjRight rows)) (.conjLeft archive)
    (.conjLeft extra) (memHead F ctx) (memTail F (.conjLeft result)) nz
    ((Proof.conjRight extra).eqTrans ((command _ _ _ _ _ _ en).eqTrans
      ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))))

def stepInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) : Proof (n := 0) [] (
      (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp (start k init rest decide (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (finish k init rest decide (.var 10) (.var 9) (.var 8) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (runInstance (.logical (.premise .zero)))

end Instance

end Thin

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
