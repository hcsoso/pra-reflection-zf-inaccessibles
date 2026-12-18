import TimeTravelZF.BoundaryTableRetainCut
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

namespace Retention

def thirdPage
    (now : Proof Δ (current k (compile k driver) g i))
    (script : Proof Δ (Queue.script k driver g i x H))
    (paid : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (flightCell f l o h Z U ctx a b)))
    (old : Proof Δ (active k driver g i table log w ctx xs cs))
    (done : Proof Δ (arrivalAtGrade F k driver g i table pc f l o h w ctx xs a b)) :
    Proof Δ (active k driver g (two (two (two (two (two i))))) table log w ctx xs cs) := by
  unfold flightCell at paid
  dsimp only at paid
  have tick := Proof.conjLeft script
  have choose := Proof.conjLeft (Proof.conjRight script)
  have next := Proof.conjRight (Proof.conjRight script)
  have tick₁ := Proof.conjLeft next
  have choose₁ := Proof.conjLeft (Proof.conjRight next)
  have tick₂ := Proof.conjLeft (Proof.conjRight (Proof.conjRight next))
  have outer := ChoiceBatch.prepare now tick choose (.refl _) paid
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight outer))
  have after := Proof.conjLeft (Proof.conjRight step)
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight outer)))
  have smaller := Proof.conjLeft (Proof.conjRight (SourceBudget.cutBounds (.refl _) (Proof.conjRight funds)))
  have inner := SourceBudget.savedChild funds smaller (t := (here k driver g (two i)).board) (.refl _)
  have middle := ChoiceBatch.prepare after tick₁ choose₁ (.refl _) inner
  have step₁ := Proof.conjLeft (Proof.conjLeft (Proof.conjRight middle))
  have after₁ := Proof.conjLeft (Proof.conjRight step₁)
  have keep := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight middle)))
  have child := SourceBudget.unaryBounds (.refl _) (Proof.conjRight keep)
  have finalFunds := SourceBudget.savedChild keep child
    (t := (here k driver g (two (two i))).board) (.refl _)
  have choose₂ := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight next)))
  have last := ChoiceBatch.prepare after₁ tick₂ choose₂ (.refl _) finalFunds
  have first := Proof.conjLeft (cut now tick (.conjLeft paid) step old)
  have second := Proof.conjLeft (cut after tick₁ (.conjLeft inner) step₁ first)
  have finalStep := Proof.conjLeft (Proof.conjLeft (Proof.conjRight last))
  exact back (.conjRight (cut after₁ tick₂ (.conjLeft finalFunds) finalStep second)) done

def addDenial (f x w z : Term n) (old : Proof Δ (Ledger.Physical.aligned s ctx xs cs)) :
    Proof Δ (Ledger.Physical.aligned s (TreeScan.push (neg f) ctx)
      (TreeScan.push x xs) (TreeScan.push (ByTable.leaf f x w z) cs)) :=
  Ledger.Physical.add old (Ledger.Physical.leaf (q := 8) (by decide)
    (Ledger.Physical.other (by decide) (by decide) (by decide)))

end Retention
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
