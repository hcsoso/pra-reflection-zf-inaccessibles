import TimeTravelZF.BoundaryTableNestedHandler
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
namespace Control
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState
variable {init : Program 1} {rest decide : Program 3}

def executeEq (postMove : Bool) (k : Nat) (i v g ctx cs f log shelf : Term n) :
    Proof Δ (.eq (.ternary (execute postMove k) i (pair v (callState ctx cs f log shelf)) g)
      (response postMove k g ctx cs f log shelf)) := by
  let q := callState ctx cs f log shelf
  let σ := TreeScan.input i (pair v q) g
  have id : Proof Δ (.eq (.app (.proj 1) σ) (pair v q)) := .equation (.proj 1 σ)
  have cmd := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ σ cmd).eqTrans (pairFields.right _ _)
  have key := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have kids := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have a := (unaryComp .leftCode _ σ kids).eqTrans (pairFields.left _ _)
  have b := (unaryComp .rightCode _ σ kids).eqTrans (pairFields.right _ _)
  let args := Reframe.values g ctx cs f log shelf
  have packed : Proof Δ (.eq (.ternary (execute postMove k) i (pair v q) g)
      (.app (Test.term (blueprint postMove k)) args)) := by
    refine Proof.replaceArgs (xs := argumentTerms σ inputs)
      (.equation (.comp _ inputs σ)) ?_
    exact consEq (.equation (.proj 2 σ))
      (consEq ((unaryComp .leftCode _ σ a).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .rightCode _ σ a).eqTrans (pairFields.right _ _))
      (consEq key (consEq ((unaryComp .leftCode _ σ b).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .rightCode _ σ b).eqTrans (pairFields.right _ _)) (fun j => Fin.elim0 j))))))
  have e := Test.termEq (Δ := Δ) args (blueprint postMove k)
  unfold args at e
  rw [substitute] at e
  exact packed.eqTrans e

def guard : Program 3 :=
  Test.term (Commute.delta (fst (snd (.var 1))) (.numeral 3))

def dispatch (postMove : Bool) (k : Nat) (fallback : Program 3) : Program 3 :=
  Program.ifZero.apply₃ guard (execute postMove k) fallback

def selectEq (postMove : Bool) (k : Nat) (fallback : Program 3) (i v g q : Term n) :
    Proof Δ (.eq (.ternary (dispatch postMove k fallback) i (pair v q) g)
      (Path.pick (Commute.delta (fst q) (.numeral 3))
        (.ternary (execute postMove k) i (pair v q) g) (.ternary fallback i (pair v q) g))) := by
  let σ := TreeScan.input i (pair v q) g
  have test := Test.termEq (Δ := Δ) σ (Commute.delta (fst (snd (.var 1))) (.numeral 3))
  simp only [Commute.delta,fst,snd,Term.numeral,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst] at test
  have eq := mapOne .leftCode (pairFields.right v q : Proof Δ (.eq (snd (pair v q)) q))
  exact ternaryComp .ifZero guard _ _ σ (test.eqTrans
    (mapTwo .add (mapTwo .sub eq (.refl _)) (mapTwo .sub (.refl _) eq))) (.refl _) (.refl _)

def selected (postMove : Bool) (k : Nat) (fallback : Program 3) (i v g ctx cs f log shelf : Term n) :
    Proof Δ (.eq (.ternary (dispatch postMove k fallback) i (pair v (callState ctx cs f log shelf)) g)
      (response postMove k g ctx cs f log shelf)) :=
  (selectEq _ _ _ _ _ _ _).eqTrans ((Path.yes (pairFields.left _ _) _ _).eqTrans
    (executeEq _ _ _ _ _ _ _ _ _ _))

def other (postMove : Bool) (k : Nat) (fallback : Program 3) (i v g : Term n)
    (miss : Proof Δ (Formula.eq (fst q) (.numeral 3)).neg) :
    Proof Δ (.eq (.ternary (dispatch postMove k fallback) i (pair v q) g)
      (.ternary fallback i (pair v q) g)) :=
  (selectEq _ _ _ _ _ _ _).eqTrans (Path.no miss _ _)

end Control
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
