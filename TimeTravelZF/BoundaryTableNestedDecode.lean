import TimeTravelZF.BoundaryTableNestedRebuild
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

def selectors : Arguments 2 14 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let sub := R (R (.proj 1))
  (.cons (.proj 0)
    (.cons (L sub)
    (.cons (L (L (L (R sub))))
    (.cons (L (R (L (L (R sub)))))
    (.cons (R (R (L (L (R sub)))))
    (.cons (L (R (L (R sub))))
    (.cons (L (R (R (L (R sub)))))
    (.cons (R (R (R (L (R sub)))))
    (.cons (L (L (R (R sub))))
    (.cons (L (R (L (R (R sub)))))
    (.cons (R (R (L (R (R sub)))))
    (.cons (L (R (R (R sub))))
    (.cons (L (R (R (R (R sub)))))
    (.cons (R (R (R (R (R sub)))))
    .nil))))))))))))))

def program (k : Nat) : Program 2 :=
  .comp (Test.term (template k)) selectors

def packed (last mid pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  tagged 6 (pair last (pair mid (payload pc F l R log w xs ctx ann kids cs shelf)))

def evaluate (k : Nat) (g last mid pc F l R log w xs ctx ann kids cs shelf : Term n) :
    Proof Δ (.eq (.binary (program k) g (packed last mid pc F l R log w xs ctx ann kids cs shelf))
      (rebuild k g mid pc F l R log w xs ctx ann kids cs shelf)) := by
  let q := packed last mid pc F l R log w xs ctx ann kids cs shelf
  let σ := Path.binaryArgs g q
  have inputEq : Proof Δ (.eq (.app (.proj 1) σ) q) := .equation (.proj 1 σ)
  have bodyEq := (unaryComp .rightCode _ σ inputEq).eqTrans (pairFields.right _ _)
  have subEq := (unaryComp .rightCode _ σ bodyEq).eqTrans (pairFields.right _ _)
  have wordEq := (unaryComp .leftCode _ σ subEq).eqTrans (pairFields.left _ _)
  have fieldsEq := (unaryComp .rightCode _ σ subEq).eqTrans (pairFields.right _ _)
  have h0 := (unaryComp .leftCode _ σ fieldsEq).eqTrans (pairFields.left _ _)
  have h1 := (unaryComp .leftCode _ σ h0).eqTrans (pairFields.left _ _)
  have h2 := (unaryComp .leftCode _ σ h1).eqTrans (pairFields.left _ _)
  have h3 := (unaryComp .rightCode _ σ h1).eqTrans (pairFields.right _ _)
  have h4 := (unaryComp .leftCode _ σ h3).eqTrans (pairFields.left _ _)
  have h5 := (unaryComp .rightCode _ σ h3).eqTrans (pairFields.right _ _)
  have h6 := (unaryComp .rightCode _ σ h0).eqTrans (pairFields.right _ _)
  have h7 := (unaryComp .leftCode _ σ h6).eqTrans (pairFields.left _ _)
  have h8 := (unaryComp .rightCode _ σ h6).eqTrans (pairFields.right _ _)
  have h9 := (unaryComp .leftCode _ σ h8).eqTrans (pairFields.left _ _)
  have h10 := (unaryComp .rightCode _ σ h8).eqTrans (pairFields.right _ _)
  have h11 := (unaryComp .rightCode _ σ fieldsEq).eqTrans (pairFields.right _ _)
  have h12 := (unaryComp .leftCode _ σ h11).eqTrans (pairFields.left _ _)
  have h13 := (unaryComp .leftCode _ σ h12).eqTrans (pairFields.left _ _)
  have h14 := (unaryComp .rightCode _ σ h12).eqTrans (pairFields.right _ _)
  have h15 := (unaryComp .leftCode _ σ h14).eqTrans (pairFields.left _ _)
  have h16 := (unaryComp .rightCode _ σ h14).eqTrans (pairFields.right _ _)
  have h17 := (unaryComp .rightCode _ σ h11).eqTrans (pairFields.right _ _)
  have h18 := (unaryComp .leftCode _ σ h17).eqTrans (pairFields.left _ _)
  have h19 := (unaryComp .rightCode _ σ h17).eqTrans (pairFields.right _ _)
  have h20 := (unaryComp .leftCode _ σ h19).eqTrans (pairFields.left _ _)
  have h21 := (unaryComp .rightCode _ σ h19).eqTrans (pairFields.right _ _)
  let vals := values g mid pc F l R log w xs ctx ann kids cs shelf
  have equation : Proof Δ (.eq (.binary (program k) g q) (.app (Test.term (template k)) vals)) := by
    refine Proof.replaceArgs (xs := argumentTerms σ selectors) (.equation (.comp _ selectors σ)) ?_
    exact (consEq (.equation (.proj 0 σ))
      (consEq wordEq
      (consEq h2
      (consEq h4
      (consEq h5
      (consEq h7
      (consEq h9
      (consEq h10
      (consEq h13
      (consEq h15
      (consEq h16
      (consEq h18
      (consEq h20
      (consEq h21
      (fun j => Fin.elim0 j)))))))))))))))
  have e := Test.termEq (Δ := Δ) vals (template k)
  unfold vals at e
  rw [subst] at e
  exact equation.eqTrans e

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
