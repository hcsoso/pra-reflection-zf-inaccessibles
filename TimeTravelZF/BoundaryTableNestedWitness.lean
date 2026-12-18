import TimeTravelZF.BoundaryTableNestedInstance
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

def differentUnary {tag j : Nat} (ne : tag ≠ j)
    (cell : Proof Δ (.eq x (unaryCell tag f ctx (lhs x)))) :
    Proof Δ (Formula.eq x (unaryCell j f ctx (lhs x))).neg := by
    apply Proof.impIntro
    have eq := (PRA.under (Formula.eq x (unaryCell j f ctx (lhs x))) cell).symmEq.eqTrans
      (Proof.logical (.premise .zero))
    have header := (headEq _ _).symmEq.eqTrans
      ((mapOne .leftCode (mapOne .pred eq)).eqTrans (headEq _ _))
    have data := (pairFields.right _ _).symmEq.eqTrans (rightField header)
    have op := (pairFields.left _ _).symmEq.eqTrans (leftField data)
    have cmp := (headEq _ _).symmEq.eqTrans ((mapOne .leftCode (mapOne .pred op)).eqTrans (headEq _ _))
    exact .impElim (Anchor.distinct tag j ne) cmp

namespace Raise

def command (pc w xs cs log shelf : Term n)
    (cell : Proof Δ (.eq x (unaryCell 6 (TreeScan.argument x) ctx (lhs x)))) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (tagged 7 (next pc x w ctx xs cs log shelf))) :=
  (selectEq _ _ _ _ _ _ _ _).eqTrans
    ((Path.no (miss (j := 3) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 0) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (differentUnary (j := 1) (by decide) cell) _ _).eqTrans
    ((Path.no (differentUnary (j := 3) (by decide) cell) _ _).eqTrans
    ((Path.no (miss (j := 2) (by decide) _ _ _ _ cell) _ _).eqTrans (Path.yes cell _ _))))))

def childAt (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  let d := TreeScan.argument x
  let y := witness ctx xs d
  hereAt k init rest decide Replace.scanner p (.unary .succ i) table pc (lhs x) log
    (Env.extended false w (lhs y)) (TreeScan.push (rhs y) xs)
    (TreeScan.push d (imageOf Commute.targetLift ctx))
    (TreeScan.push (lhs (witness ctx cs d)) (tailTrees w (lhs y) ctx xs cs)) shelf

def stepWitness
    (old : Proof Δ (hereAt k init rest decide Replace.scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled witnessRule Replace.scanner x ctx)) :
    Proof Δ (childAt k init rest decide p i table pc x log w xs ctx cs shelf) := by
  have facts := Cert.Vault.witnessFacts enabled
  have shape := Proof.conjLeft facts
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight facts))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old))))
  have pass := WidthScan.witnessPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  let a := lhs (witness ctx xs (TreeScan.argument x))
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w a))).eqTrans (sizeCons _ _)
  refine changeFrame old shape (command _ _ _ _ _ _ shape) ?_
    (WidthScan.change (.refl _) len.symmEq pass) (.conjRight (.conjRight facts))
  intro N P b rows env
  have opened := openWitness rows hit
  exact .conjIntro (Env.objectLive env (.conjLeft opened)) (.conjRight opened)

def witnessLaw (k : Nat) (init : Program 1) (rest decide : Program 3) : Formula 0 :=
  .all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all ( .imp
    (hereAt k init rest decide Replace.scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled witnessRule Replace.scanner (.var 6) (.var 2))
      (childAt k init rest decide (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))


def stepInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof [] (witnessLaw k init rest decide) := by
  unfold witnessLaw
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (stepWitness (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Raise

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
