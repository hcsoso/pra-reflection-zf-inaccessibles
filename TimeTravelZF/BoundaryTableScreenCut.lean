import TimeTravelZF.BoundaryTableScreen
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
variable {init : Program 1} {entry after : Program 3}

def screenOutcome {k j : Nat} (hj : j ≤ k) (init : Program 1) (entry after : Program 3)
    (p i w z y : Term n) :=
  let driver := Feedback.screenDriver (k+1) init entry after
  let g := SourceBudget.input (k+1) p
  let v := regs (k+1) driver g i
  let t := regs (k+1) driver g (.unary .succ i)
  let b := (here (k+1) driver g .zero).board
  let dst := here (k+1) driver g (two i)
  let path := toChild k j
  let pc := bookPC k p path
  Formula.conj (Inputs.passes (checkCode (k+1) (compile (k+1) driver)) (two i) g)
    (.conj (.eq (Feedback.screenQueue (k+1) init entry after g (two i))
      (.ternary after (pair i v) (pair t (pair (Env.extended false w y) z)) g))
    (.conj (.eq dst.grade .one)
    (.conj (available (path.length+2) b (ChoiceBatch.savedAt (k+1) driver g (.unary .succ i) .zero))
    (.conj (available (path.length+2) b dst.board)
    (.conj (ChoiceBatch.prepared (k+1) driver g i (screenFormula hj) (screenLeft hj) (screenRight hj))
      (atCut (k+1) driver g i (sourceTable (k+1) p) pc (screenFormula hj) (screenLeft hj) (screenRight hj)))))))

set_option maxHeartbeats 1200000 in
def screenStep {k j : Nat} (hj : j ≤ k) (p : Term n)
    (go : Proof Δ (Feedback.resumed (k+1) init entry Ordinary.tick (Feedback.pairPlan after)
      (SourceBudget.input (k+1) p) i w z y))
    (ok : Proof Δ (Inputs.passes (checkCode (k+1) (compile (k+1)
      (Feedback.screenDriver (k+1) init entry after))) i (SourceBudget.input (k+1) p)))
    (grade : Proof Δ (.eq (here (k+1) (Feedback.screenDriver (k+1) init entry after)
      (SourceBudget.input (k+1) p) i).grade .one))
    (credit₀ : Proof Δ (available ((toChild k j).length+1)
      (here (k+1) (Feedback.screenDriver (k+1) init entry after) (SourceBudget.input (k+1) p) .zero).board
      (here (k+1) (Feedback.screenDriver (k+1) init entry after) (SourceBudget.input (k+1) p) i).board)) :
    Proof Δ (screenOutcome hj init entry after p i w z y) := by
  let driver := Feedback.screenDriver (k+1) init entry after
  have commands := Feedback.screenCommands go
  have tick := Proof.conjLeft commands
  have choose := Proof.conjLeft (Proof.conjRight commands)
  have funds := atDestination k driver p (atChild hj) credit₀
  have paid := moveFunds (screenEq hj) funds
  have site := adjust (screenEq hj) (placed (Δ := Δ) p (atChild hj))
  have ready := ChoiceBatch.prepare (Proof.conjLeft (Control.recover ok)) tick choose
    (f := screenFormula hj) (m := val (Source.Quote.contextP (screenContext k j)))
    (l := screenLeft hj) (r := screenRight hj) (.refl _) paid
  have cost := cutCredit credit₀ paid ready
  have kept := (cutGrade tick choose (Ordinary.live (Proof.conjLeft paid))).eqTrans grade
  exact .conjIntro (ChoiceBatch.extend ok ready) (.conjIntro (.conjRight (.conjRight commands))
    (.conjIntro kept (.conjIntro (.conjLeft cost) (.conjIntro (.conjRight cost)
      (.conjIntro ready (fromPrepared site ready))))))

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
