import TimeTravelZF.BoundaryTableLeafLaw
import TimeTravelZF.BoundaryTripleLength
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

def pairFuel (entry : Proof Δ (Ordinary.entry b h))
    (paid : Proof Δ (SourceBudget.spent b t)) :
    Proof Δ (Internal.lower (Frame.fuel t) (.unary .succ .one)) := by
  have four := Ordinary.spend (.conjLeft paid) (.conjRight entry)
  exact extendBound four (Ordinary.liftBy 2
    (fitOfGap (zeroAdd (Ordinary.bump 2 (Ordinary.twice (Ordinary.twice h))))))

def callerCredit (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (SourceBudget.input k p)).budget (.unary .succ .one)) := by
  let c := Term.unary (SourceBudget.fuel k) p
  have F := readRoot (Δ := Δ) k c p
  exact replaceBound F.budget.symmEq (.refl _)
    (withinNext (incBound (incBound (fitOfGap (zeroAdd c)))))

def leafReturn {k j : Nat} (hj : j ≤ k) (init : Program 1) (entry finish : Program 3)
    (p i w z y : Term n) :=
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
  let g := SourceBudget.input (k+1) p
  let mid := here (k+1) driver g (.unary .succ (two i))
  let src := here (k+1) driver g (two (two i))
  let x := pt (Env.extended false w y) .zero
  let dst := History.Insertion.issue (k+1) (header g) src x
  Formula.conj (History.Insertion.played (k+1) (header g) src x mid.log (debit mid.board))
    (.conj (leafResult hj init entry finish p i w z y)
    (History.Insertion.completed (k+1) (header g) dst mid.log (debit mid.board)))

set_option maxHeartbeats 2000000 in
def returnLeaf {k j : Nat} (hj : j ≤ k)
    (facts : Proof Δ (leafResult hj init entry finish p i w z y)) :
    Proof Δ (leafReturn hj init entry finish p i w z y) := by
  have cut := Proof.conjLeft (Proof.conjLeft facts)
  have prep := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight cut)))))
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight prep)))
  have state := Proof.conjRight (Proof.conjRight facts)
  have cost := Proof.conjRight state
  have fuel := pairFuel (.conjLeft funds) (.conjLeft cost)
  have last := Proof.conjRight cost
  have done := History.Insertion.finish (.conjLeft state) fuel
    (.conjRight last) (callerCredit (k+1) p) (.conjLeft last)
  exact .conjIntro (History.Insertion.playedOf done) (.conjIntro facts done)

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
