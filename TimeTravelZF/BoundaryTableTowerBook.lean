import TimeTravelZF.BoundaryTableTowerPath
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

namespace Fixed
open Aux.Boundary (tower)
open Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary (towerProof Collects collection)
variable {C₀ : Aux.F}

/-- The second branch descends one level. The first stays at this boundary. -/
def downRoute : List Bool :=
  [false, false,true,false, false, false,true, false, false,true,false]

def towerRoute : Nat → Nat → List Bool
  | 0,_ => closedRoute
  | _+1,0 => false :: true :: closedRoute
  | k+1,j+1 => downRoute ++ towerRoute k j

set_option maxHeartbeats 1600000 in
theorem atTower (c₀ : Collects C₀) (k j : Nat) (hj : j ≤ k)
    (yes : tower C₀ k ∈ Γ) (no : (Aux.Boundary.image (ZF.Boundary.tower k)).neg ∈ Γ) :
    Found (depth+j) nums (towerRoute k j)
      (siteOf (towerProof (n := depth) (m := nums) c₀ k yes no)) := by
  induction k generalizing depth Γ j with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact atClosed c₀ yes no
  | succ k ih =>
    cases j with
    | zero =>
      apply viaUnpack
      apply viaFirst
      apply atClosed
    | succ j =>
      rw [show depth + (j+1) = depth+1+j by omega]
      apply viaUnpack
      apply viaSecond
      apply viaUnpack
      apply viaShare
      apply viaUnpack
      apply viaSecond
      exact ih (depth := depth+1) j (Nat.le_of_succ_le_succ hj) _ _

theorem atTop (k j : Nat) (hj : j ≤ k)
    {yes : tower (Aux.Boundary.localCollect 0) k ∈ Γ}
    {no : (Aux.Boundary.image (ZF.Boundary.tower k)).neg ∈ Γ} :
    Found j 0 (towerRoute k j) (siteOf (towerProof (n := 0) (m := 0) collection k yes no)) := by
  simpa only [Nat.zero_add] using atTower (depth := 0) (nums := 0) collection k j hj yes no

def route (k j : Nat) := false :: true :: towerRoute k j

theorem fromBook (k j : Nat) (hj : j ≤ k) :
    Found j 0 (route k j) (Theory.Compile.TowerReplay.start k) := by
  change Found j 0 (route k j) (siteOf (Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary.root collection k))
  unfold Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary.root
  apply viaShare
  apply atTop k j hj

end Fixed
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
