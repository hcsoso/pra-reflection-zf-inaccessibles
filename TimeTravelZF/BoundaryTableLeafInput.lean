import TimeTravelZF.BoundaryTableLeafInside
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
variable {init : Program 1} {entry tail : Program 3}

def atLeaf {k j : Nat} (hj : j ≤ k) (init : Program 1) (entry tail : Program 3)
    (p i w z y : Term n) :=
  let after := Feedback.insertPlan tail
  let driver := Feedback.screenDriver (k+1) init entry after
  let g := SourceBudget.input (k+1) p
  let frame := Env.extended false w y
  Formula.conj (insertOutcome hj init entry tail p i w z y)
    (.conj (screenOutcome hj init entry after p i w z y)
    (.conj (Feedback.resumed (k+1) init entry Ordinary.tick (Feedback.pairPlan after) g i w z y)
    (.conj (Inputs.passes (checkCode (k+1) (compile (k+1) driver)) i g)
    (.conj (available ((toChild k j).length+1) (here (k+1) driver g .zero).board (here (k+1) driver g i).board)
    (.conj (slotBound (k+1) (pt frame (.numeral 3)))
      (between (k+1) (here (k+1) driver g i).board (pt frame .one) (pt frame .zero)
        (pt frame (.numeral 3))))))))

set_option maxHeartbeats 1200000 in
def leafPermission {k j : Nat} (hj : j ≤ k)
    (facts : Proof Δ (atLeaf hj init entry tail p i w z y)) :
    let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan tail)
    let g := SourceBudget.input (k+1) p
    Proof Δ (History.Insertion.allowed (k+1) (here (k+1) driver g (two (two i)))
      (pt (Env.extended false w y) .zero)) := by
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan tail)
  have second := Proof.conjLeft facts
  have first := Proof.conjLeft (Proof.conjRight facts)
  have state := Proof.conjRight (Proof.conjRight facts)
  have commands := Feedback.screenCommands (Proof.conjLeft state)
  have ok := Proof.conjLeft (Proof.conjRight state)
  have before := Proof.conjRight (Proof.conjRight state)
  have funds := atDestination k driver p (atChild hj) (.conjLeft before)
  have region := Region.Archive.reached ok
  have ordered := Proof.conjLeft (Proof.conjLeft (Proof.conjRight region))
  have edge := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight before)))
  have loc := Region.regionOfEdge ordered edge (Proof.conjLeft (Proof.conjRight before))
  have pair₀ := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight first)))))
  have mid := insideCut (.conjLeft (Control.recover ok)) (.conjLeft commands)
    (Ordinary.live (.conjLeft funds)) pair₀ loc
  have right := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight pair₀)))
  have tick := Proof.conjLeft (Feedback.insertCommands (Proof.conjLeft (Proof.conjRight first)))
  have items := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight second))))
  have pair₁ := Proof.conjLeft items
  have last := insideCut (.conjLeft (Control.recover (.conjLeft first))) tick
    (Ordinary.live (.conjLeft right)) pair₁ mid
  have paid := Proof.conjRight (Proof.conjRight (Proof.conjRight items))
  exact History.Insertion.allow (Ordinary.live (.conjLeft paid)) last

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
