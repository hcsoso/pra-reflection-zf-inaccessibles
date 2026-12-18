import TimeTravelZF.BoundaryTableLeafInput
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
variable {init : Program 1} {entry finish : Program 3}

def leafResult {k j : Nat} (hj : j ≤ k) (init : Program 1) (entry finish : Program 3)
    (p i w z y : Term n) :=
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
  let g := SourceBudget.input (k+1) p
  let mid := here (k+1) driver g (.unary .succ (two i))
  let src := here (k+1) driver g (two (two i))
  let x := pt (Env.extended false w y) .zero
  let dst := History.Insertion.issue (k+1) (header g) src x
  Formula.conj (atLeaf hj init entry finish p i w z y)
    (.conj (History.Insertion.allowed (k+1) src x)
    (.conj (History.ready (k+1) (header g) dst)
    (.conj (SourceBudget.spent src.board dst.board)
    (.conj (.eq dst.grade .one)
      (ChoiceBatch.fresh (k+1) (header g).budget mid.log (debit mid.board) .zero dst.log dst.board 0)))))

set_option maxHeartbeats 2000000 in
def startLeaf {k j : Nat} (hj : j ≤ k)
    (facts : Proof Δ (atLeaf hj init entry finish p i w z y)) :
    Proof Δ (leafResult hj init entry finish p i w z y) := by
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
  let g := SourceBudget.input (k+1) p
  let src := here (k+1) driver g (two (two i))
  let x := pt (Env.extended false w y) .zero
  have allowed := leafPermission hj facts
  have second := Proof.conjLeft facts
  have now := Proof.conjLeft (Control.recover (.conjLeft second))
  have status := Proof.conjRight (Proof.conjRight second)
  have prep := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight status)))
  have reg := Proof.conjLeft (Proof.conjRight prep)
  have fresh := Proof.conjLeft (Proof.conjRight reg)
  exact .conjIntro facts (.conjIntro allowed (.conjIntro (History.Insertion.advance now allowed)
    (.conjIntro (History.Insertion.spent (header g) allowed) (.conjIntro (.conjLeft status)
      (History.Insertion.preserve (src := src) (header g) x fresh)))))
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
