import TimeTravelZF.BoundaryTableNestedSeed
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

def miss {j tag : Nat} (ne : 1 ≠ j) (u v a b : Term n)
    (cell : Proof Δ (.eq x (unaryCell tag h ctx l))) :
    Proof Δ (Formula.eq x (Stock.cellTerm (.numeral j) u v a b)).neg := by
  let other := Stock.cellTerm (.numeral j) u v a b
  apply Proof.impIntro
  have eq := (PRA.under (Formula.eq x other) cell).symmEq.eqTrans (Proof.logical (.premise .zero))
  have tags := mapOne .leftCode (mapOne .leftCode (mapOne .pred eq))
  exact .impElim (Anchor.distinct _ _ ne)
    ((kind _ _ _ _ _).symmEq.eqTrans (tags.eqTrans (kind _ _ _ _ _)))

def select (pc w xs cs log shelf : Term n)
    (cell : Proof Δ (.eq x (unaryCell 1 (TreeScan.argument x) ctx (lhs x)))) :
    Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (tagged 7 (narrow pc x w ctx xs cs log shelf))) :=
  (selectEq _ _ _ _ _ _ _ _).eqTrans
    ((Path.no (miss (j := 3) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (miss (j := 0) (by decide) _ _ _ _ cell) _ _).eqTrans (Path.yes cell _ _)))

def send (rest : Program 3) := switchAt 8 Ordinary.tick rest
def pop : Program 3 := Program.rightCode.apply₁ (Program.rightCode.apply₁ (.proj 1))
def advance (decide : Program 3) := switchAt 8 pop decide

def popEq (i v g x : Term n) :
    Proof Δ (.eq (.ternary pop i (pair v (tagged 7 x)) g) x) := by
  let σ := TreeScan.input i (pair v (tagged 7 x)) g
  have input : Proof Δ (.eq (.app (.proj 1) σ) (pair v (tagged 7 x))) := .equation (.proj 1 σ)
  have first := (unaryComp .rightCode _ σ input).eqTrans (pairFields.right _ _)
  exact (unaryComp .rightCode _ σ first).eqTrans (pairFields.right _ _)

def drawEq (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (action k (send rest)) i (pair v (tagged 7 x)) g)
      (askDraw (Permanent.roof .zero))) :=
  (skip (j := 7) (a := 3) (by decide) (Carrier.issue true k) (commands (send rest)) i v g x).eqTrans
    ((skip (j := 7) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((skip (j := 7) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 7 _ _ _ _ _ _).eqTrans (Ordinary.tickEq _ _ _))))

def forward (k : Nat) (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Control.dispatch true k (updates (advance decide))) i
      (pair v (tagged 7 x)) g) x) :=
  (skip (j := 7) (a := 3) (by decide) (Control.execute true k) (updates (advance decide)) i v g x).eqTrans
    ((skip (j := 7) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((skip (j := 7) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 7 _ _ _ _ _ _).eqTrans (popEq _ _ _ _))))

def commandsAt
    (q : Proof Δ (.eq (queue k init (send rest) (advance decide) g i) (tagged 7 (tagged 3 x)))) :
    let driver := driverCode k init (send rest) (advance decide)
    Proof Δ (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
      (.eq (queue k init (send rest) (advance decide) g (.unary .succ i))
        (.unary selectCode (tagged 3 x)))) :=
  .conjIntro ((runOutside q).eqTrans (drawEq _ _ _ _ _ _))
    ((move q).eqTrans ((mapTwo (route k) (.refl _) (forward _ _ _ _ _ _)).eqTrans (restored _ _ _)))

def tickGrade (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board))) :
    Proof Δ (.eq (here k driver g (.unary .succ i)).grade (here k driver g i).grade) := by
  have plan := roofPlan (k := k) (Δ := Δ) (debit (here k driver g i).board)
    (i := .zero) (fitOfGap (zeroAdd _))
  have out := (emitDraw k tick).eqTrans (Command.drawEq (Frame.paid fuel) plan)
  have eq := (Generate.nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (Generate.updateEq _ _ _ _)
  have written := Generate.first eq (leftField out) (leftField (rightField out))
  exact leftField (rightField (rightField (rightField written)))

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
