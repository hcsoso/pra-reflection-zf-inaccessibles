import TimeTravelZF.BoundaryTablePageAdvance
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
open Travel (size)
variable {init startTime : Program 1} {entry finish : Program 3}

def pagedResult (k : Nat) (driver : Program 3) (startTime : Program 1) (suffix : Program 3)
    (p w log pc labels : Term n) :=
  let g := SourceBudget.input k p
  let i := leafTime startTime g
  let src := here k driver g i
  let policy := runSegment k driver startTime suffix
  let env := Env.extended false w (pointAtReturn k driver g (serviceTime startTime g))
  Formula.conj (checkedResult k driver startTime suffix p w log pc labels)
    (TableCopy.Pages.update k policy g i log pc env filterCode src)

set_option maxHeartbeats 1050000 in
def checkPages {k j : Nat} (hj : j ≤ k) (rest : Program 3) (log pc labels : Term n)
    (facts : Proof Δ (atSwitch hj init startTime entry finish p (towerReceiver k j x y) z))
    (env : let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
           let g := SourceBudget.input (k+1) p
           let i := serviceTime startTime g
           Proof Δ (Env.live (width (k+1) (here (k+1) driver g (Ordinary.bump 10 i)).board)
             (Env.obj (Env.extended false (towerReceiver k j x y) (pointAtReturn (k+1) driver g i))))) :
    Proof Δ (pagedResult (k+1) (Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish))
      startTime rest p (towerReceiver k j x y) log pc labels) := by
  have checked := checkLog hj rest log pc labels facts env
  let w := towerReceiver k j x y
  let driver := Feedback.screenDriver (k+1) init entry (Feedback.insertPlan finish)
  let g := SourceBudget.input (k+1) p
  let i := leafTime startTime g
  let policy := runSegment (k+1) driver startTime rest
  let target := targetCode (k+1) driver startTime
  have cut := Proof.conjLeft (Proof.conjLeft facts)
  have prep := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight cut)))))
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight prep)))
  have start := Batch.Mixed.beginSegment (switchCodeEq startTime g) (.conjLeft cut)
    (argumentEq (k+1) driver startTime g i (regs (k+1) driver g i) w)
    (.conjLeft (.conjRight facts)) target rest
  have done := Proof.conjLeft (Proof.conjLeft checked)
  have first := Proof.conjRight done
  have last := Proof.conjRight first
  have ret := Proof.conjLeft (Proof.conjRight last)
  let mid := caller (k+1) driver startTime g
  have post : Proof Δ (Batch.Mixed.post (k+1) policy g i mid.log (debit mid.board)) :=
    .conjIntro (.conjLeft first) (.conjIntro (.conjLeft last) ret)
  exact .conjIntro checked (TableCopy.Pages.advance log pc
    (Env.extended false w (pointAtReturn (k+1) driver g (serviceTime startTime g)))
    filterCode (.conjRight (.conjRight start)) post (TableCopy.Pages.priced (.conjLeft funds)))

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
