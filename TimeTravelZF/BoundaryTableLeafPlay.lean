import TimeTravelZF.BoundaryTableLeafClock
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
variable {init startTime : Program 1} {entry finish : Program 3}

def atSwitch {k j : Nat} (hj : j ≤ k) (init startTime : Program 1) (entry finish : Program 3)
    (p w z : Term n) :=
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
  let g := SourceBudget.input (k+1) p
  let i := serviceTime startTime g
  leafResult hj init entry finish p (two (two (two (two (two i))))) w z
    (pointAtReturn (k+1) driver g i)

def switched (k : Nat) (driver : Program 3) (startTime : Program 1) (p w : Term n) :=
  let c := Term.unary (SourceBudget.fuel k) p
  let g := SourceBudget.input k p
  let policy := scheduled k driver startTime
  let i := leafTime startTime g
  let j := Term.unary .succ i
  let x := pt (Env.extended false w (pointAtReturn k driver g (serviceTime startTime g))) .zero
  Formula.conj (.eq (Batch.Mixed.reg k policy g i) (regs k driver g i))
    (.conj (Inputs.passes (Batch.Mixed.check k policy) j g)
    (.conj (matchesRow (Batch.Mixed.now k policy g j)
      (History.Insertion.issue k (header g) (Batch.Mixed.now k policy g i) x))
    (.conj (Batch.Mixed.alignedRun k policy (limit c) g j)
      ((game k).accepts (Batch.Mixed.schedule k policy) (amount c) g j))))

set_option maxHeartbeats 2000000 in
def scheduleLeaf {k j : Nat} (hj : j ≤ k)
    (facts : Proof Δ (atSwitch hj init startTime entry finish p w z)) :
    Proof Δ (switched (k+1) (Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish))
      startTime p w) := by
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
  let g := SourceBudget.input (k+1) p
  let i := leafTime startTime g
  have passed := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft facts))
  have ok := Proof.conjLeft (Proof.conjRight facts)
  have result := Batch.Mixed.beginInsert (switchCodeEq startTime g) passed
    (argumentEq (k+1) driver startTime g i (regs (k+1) driver g i) w) ok
  have run := Proof.conjRight result
  have tests := Proof.conjLeft run
  exact .conjIntro (.conjLeft result) (.conjIntro tests (.conjIntro (.conjRight run)
    (.conjIntro (Batch.Mixed.reached tests) (Batch.Mixed.accepted tests))))

def scheduleInPRA {k j : Nat} (hj : j ≤ k) (init startTime : Program 1) (entry finish : Program 3) :
    Proof (n := 0) [] (.all (.all (.all
      (.imp (atSwitch hj init startTime entry finish (.var 2) (.var 1) (.var 0))
        (switched (k+1) (Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish))
          startTime (.var 2) (.var 1)))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (scheduleLeaf hj (.logical (.premise .zero))))))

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
