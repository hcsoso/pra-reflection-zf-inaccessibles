import TimeTravelZF.BoundaryTableNestedBranch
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

open Denials (rank)

def roomAt (old : Proof Δ (archived k N table p b log bound y f x c))
    (paid : Proof Δ (Internal.lower (Merge.cap q) (required f))) :
    Proof Δ (charge q f c) := by
  let P := Formula.eq (hd f) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have row := Nested.take (Parametric.active (PRA.under P old))
  have use := Proof.impElim (ByTable.take (.conjLeft row)) tag
  have compat := Proof.conjLeft (Proof.conjRight use)
  have eq := (mapOne gradeCode (Archive.tagShape tag)).eqTrans
    ((Denials.negRank _).eqTrans (mapOne .succ (Proof.conjRight compat).symmEq))
  exact .impIntro (replaceBound (.refl _) (mapOne .succ eq) (PRA.under P paid))

def rankBoth (tag : Proof Δ (.eq (hd f) (.numeral 9)))
    (paid : Proof Δ (Internal.lower N (required f))) :
    Proof Δ (.conj (Internal.lower N (required (lhs f))) (Internal.lower N (required (rhs f)))) := by
  have join := replaceBound (.refl _) (mapOne .succ (mapOne gradeCode (Cert.exposePair tag))) paid
  have parts := Cert.componentBounds (Δ := Δ) (lhs f) (rhs f)
  exact .conjIntro (extendBound join (incBound (.conjLeft parts))) (extendBound join (incBound (.conjRight parts)))

def rankUnder (j : Nat) (tag : Proof Δ (.eq (hd f) (.numeral (10+j))))
    (paid : Proof Δ (Internal.lower N (required f))) :
    Proof Δ (Internal.lower N (required (tl f))) := by
  have tag' : Proof Δ (.eq (hd f) (.numeral (9+j+1))) := by
    rw [show 9+j+1 = 10+j by omega]
    exact tag
  have e := Cert.Vault.Dynamic.reveal (j := 9+j) tag'
  rw [show 9+j+1 = 10+j by omega] at e
  exact replaceBound (.refl _) (mapOne .succ ((mapOne gradeCode e).eqTrans (Denials.binderRank j _))) paid

end Right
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
