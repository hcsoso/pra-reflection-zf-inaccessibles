import TimeTravelZF.BoundaryTableCostStep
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
open Positive.FirstCut (preludeCode)

def firstCredit (k : Nat) (rest : Program 3) (p : Term n) :=
  let driver := Positive.FirstCut.run rest
  let g := SourceBudget.input (k+1) p
  let b := (here (k+1) driver g .zero).board
  let next := Term.unary (n := n) .succ .one
  Formula.conj (Inputs.passes (checkCode (k+1) (compile (k+1) driver)) (two next) g)
    (.conj (available 3 b (ChoiceBatch.savedAt (k+1) driver g (.unary .succ next) .zero))
      (available 3 b (here (k+1) driver g (two next)).board))

set_option maxHeartbeats 1200000 in
def firstCreditProof (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ (firstCredit k rest p) := by
  let driver := Positive.FirstCut.run rest
  let g := SourceBudget.input (k+1) p
  let next := Term.unary (n := n) .succ .one
  have first := SourceBudget.step (Δ := Δ) (k+1) (Positive.second (preludeCode rest)) p
  have h₁ := advanced (unchanged _) (Proof.conjLeft (Proof.conjRight (Proof.conjRight first)))
  have funds₁ := atDestination k driver p Reach.here h₁
  have tick₁ := Positive.atWitness (Δ := Δ) (preludeCode rest) (regs (k+1) driver g .one) g
  have step := SourceBudget.pay (Proof.conjLeft (Proof.conjRight first)) tick₁ (Proof.conjLeft funds₁)
  have h₂ := advanced h₁ (Proof.conjLeft (Proof.conjRight (Proof.conjRight step)))
  have funds₂ := atDestination k driver p (Positive.descend k) h₂
  have paid := Positive.FirstCut.transportFunds (Positive.FirstCut.instruction k) funds₂
  have tick₂ := Positive.FirstCut.tick (Δ := Δ) rest (regs (k+1) driver g next) g
  have pair₂ := Positive.FirstCut.pairAt (Δ := Δ) rest (regs (k+1) driver g (.unary .succ next)) g
  have ready := ChoiceBatch.prepare (Proof.conjLeft (Proof.conjRight step)) tick₂ pair₂
    (f := Positive.FirstCut.formula k) (m := Positive.FirstCut.context k)
    (l := Positive.FirstCut.leftTree k) (r := Positive.FirstCut.rightTree k) (.refl _) paid
  have check₁ := SourceBudget.firstCheck (Δ := Δ) (k+1) (Positive.second (preludeCode rest)) p
  have check₂ := (Inputs.yes (giveGuard (Proof.conjLeft step))).eqTrans check₁
  exact .conjIntro (ChoiceBatch.extend check₂ ready) (cutCredit h₂ paid ready)

def firstCreditInPRA (k : Nat) (rest : Program 3) :
    Proof (n := 0) [] (.all (firstCredit k rest (.var 0))) :=
  .allIntro (firstCreditProof _ _ _)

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
