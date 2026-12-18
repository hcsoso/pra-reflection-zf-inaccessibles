import TimeTravelZF.BoundaryTableNestedCarrierStep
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

variable {shelf : Term n}
namespace Carrier
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Graded renaming fire → fireWith
open Denials (rank)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

def levelCode (e : Bool) := if e then 1 else 0
def formula (e : Bool) : Term n :=
  if e then Exit.neg (tagTerm 3 .zero) else tagTerm 3 .zero

def valueEq (e : Bool) :
    Proof Δ (.eq (rank (formula e)) (.numeral (levelCode e))) := by
  have small : Proof Δ (Internal.lower (.numeral 7) (.numeral 3)) :=
    withinNext (withinNext (withinNext (withinNext (withinSelf _))))
  have atom : Proof Δ (.eq (rank (tagTerm 3 .zero)) .zero) :=
    .conjRight (Links.Signature.atom (replaceBound (.refl _) (headEq _ _).symmEq small))
  cases e
  · exact atom
  · exact (Denials.negRank _).eqTrans (mapOne .succ atom)

def issue (e : Bool) (k : Nat) : Program 3 :=
  let cmd := Control.execute false k
  let arg := Program.rightCode.apply₁ (Program.rightCode.apply₁ cmd)
  Program.pairCode.apply₂ (Program.leftCode.apply₁ cmd)
    (Program.pairCode.apply₂ (constNat 3 (levelCode e)) arg)

def issueEq (e : Bool) (k : Nat) (i v g ctx cs f log shelf : Term n) :
    Proof Δ (.eq (.ternary (issue e k) i (pair v (Control.callState ctx cs f log shelf)) g)
      (request (note (selectedKey ctx cs f)) (formula e))) := by
  let σ := TreeScan.input i (pair v (Control.callState ctx cs f log shelf)) g
  have cmd := Control.executeEq (Δ := Δ) false k i v g ctx cs f log shelf
  have op := (unaryComp .leftCode _ σ cmd).eqTrans (pairFields.left _ _)
  have data := (unaryComp .rightCode _ σ cmd).eqTrans (pairFields.right _ _)
  have addr := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  exact binaryComp .pairCode _ _ σ op (binaryComp .pairCode _ _ σ
    ((numeralEquation _ _).eqTrans (valueEq e).symmEq) addr)

def choose (e : Bool) (k : Nat) (rest : Program 3) : Program 3 :=
  Program.ifZero.apply₃ Control.guard (issue e k) rest

def branchEq (e : Bool) (k : Nat) (rest : Program 3) (i v g ctx cs f log shelf : Term n) :
    Proof Δ (.eq (.ternary (choose e k rest) i (pair v (Control.callState ctx cs f log shelf)) g)
      (request (note (selectedKey ctx cs f)) (formula e))) := by
  let q := Control.callState ctx cs f log shelf
  let σ := TreeScan.input i (pair v q) g
  have eq : Proof Δ (.eq (fst (snd (pair v q))) (.numeral 3)) := Annotation.head (pairFields.right _ _)
  have test := Test.termEq (Δ := Δ) σ (Commute.delta (fst (snd (.var 1))) (.numeral 3))
  simp only [Commute.delta,fst,snd,Term.numeral,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst] at test
  have hit := test.eqTrans (Commute.deltaIntro eq)
  exact (ternaryComp .ifZero Control.guard _ rest σ hit (issueEq _ _ _ _ _ _ _ _ _ _) (.refl _)).eqTrans
    (zeroBranch _ _)

end Carrier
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
