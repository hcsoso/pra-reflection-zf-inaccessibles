import TimeTravelZF.BoundaryTableFirstFuel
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
open Aux.Boundary (powerContext)

def childBudget {k j : Nat} (hj : j ≤ k) (driver : Program 3) (p : Term n)
    (old : Proof Δ (available ((serviceRoute k j).length+1)
      (here (k+1) driver (SourceBudget.input (k+1) p) .zero).board u))
    (cost : Proof Δ (costBetween 6 u t)) :
    let γ := nextContext 0 2 (powerContext (powerFrameAt k j))
    let child := code (n := n) ⟨Aux.Replay.lower (afterPower j 0 (frameFacts hj).1).erase γ,
      j+4, 0, γ⟩
    Proof Δ (.conj (Placement.part (sourceTable (k+1) p) (bookPC k p (toChild k j)) child)
      (SourceBudget.funds (header (SourceBudget.input (k+1) p)).budget t child)) :=
  .conjIntro (placed p (atChild hj))
    (atDestination k driver p (atChild hj) (atChildCredit k j old cost))

def exitInPRA {k j : Nat} (hj : j ≤ k) (driver : Program 3) :
    let γ := nextContext 0 2 (powerContext (powerFrameAt k j))
    let child := code (n := 3) ⟨Aux.Replay.lower (afterPower j 0 (frameFacts hj).1).erase γ,
      j+4, 0, γ⟩
    let g := SourceBudget.input (n := 3) (k+1) (.var 2)
    Proof (n := 0) [] (.all (.all (.all
      (.imp (available ((serviceRoute k j).length+1) (here (k+1) driver g .zero).board (.var 1))
        (.imp (costBetween 6 (.var 1) (.var 0))
          (.conj (Placement.part (sourceTable (k+1) (.var 2)) (bookPC k (.var 2) (toChild k j)) child)
            (SourceBudget.funds (header g).budget (.var 0) child))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact childBudget hj driver _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
