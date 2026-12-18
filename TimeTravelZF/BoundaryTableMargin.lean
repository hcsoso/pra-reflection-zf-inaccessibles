import TimeTravelZF.BoundaryTableAllowance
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
variable {dest : Site}

def towerCharge (k : Nat) (driver : Program 3) (p : Term n)
    (path : Reach (Theory.Compile.TowerReplay.start k) bs dest) :
    let g := SourceBudget.input (k+1) p
    Proof Δ (allowanceAt (header g).budget (SourceBudget.tree (k+1) p) (code dest)
      (bs.length+1)) := by
  have initial := SourceBudget.startFunds (Δ := Δ) (k+1) driver p
  have step := Proof.conjLeft (Proof.conjRight
    (SourceBudget.towerBounds k p (Proof.conjRight initial)))
  have eq := Theory.Compile.TowerReplay.atSite (Δ := Δ) (k := k) Reach.here
  have branch : Proof Δ (SourceBudget.branch (header (SourceBudget.input (k+1) p)).budget
      (SourceBudget.tree (k+1) p) (code (Theory.Compile.TowerReplay.start k))) :=
    .conjIntro (replaceBound (.refl _) (mapOne .succ (SourceBudget.depthEq eq)) (.conjLeft step))
      (replaceBound (.refl _) (SourceBudget.demandEq eq) (.conjRight step))
  exact prependCharge branch (pathCharge path (.conjRight branch))

def cancelFuel (distance : Nat)
    (h : Proof Δ (Internal.lower (Ordinary.bump distance x) (Ordinary.bump distance y))) :
    Proof Δ (Internal.lower x y) := by
  induction distance with
  | zero => exact h
  | succ d ih => exact ih (TreeScan.Inst.strip h)

def available (distance : Nat) (initial now : Term n) :=
  Formula.conj (.eq (Command.pointer now) (Command.pointer initial))
    (Internal.lower (Ordinary.bump (4*distance) (Frame.fuel now)) (Frame.fuel initial))

def recover {distance : Nat} (paid : Proof Δ (SourceBudget.funds N b x))
    (route₀ : Proof Δ (allowanceAt N x y distance))
    (credit₀ : Proof Δ (available distance b t)) :
    Proof Δ (SourceBudget.funds N t y) := by
  have entry := Proof.conjLeft paid
  have total := extendBound (Proof.conjRight credit₀) (Proof.conjRight entry)
  exact .conjIntro (.conjIntro ((Proof.conjLeft credit₀).eqTrans (Proof.conjLeft entry))
    (cancelFuel (4*distance) (extendBound total (Proof.conjRight route₀)))) (.conjLeft route₀)

def atDestination (k : Nat) (driver : Program 3) (p : Term n)
    (path : Reach (Theory.Compile.TowerReplay.start k) bs dest)
    (credit₀ : Proof Δ (available (bs.length+1)
      (here (k+1) driver (SourceBudget.input (k+1) p) .zero).board t)) :
    Proof Δ (SourceBudget.funds (header (SourceBudget.input (k+1) p)).budget t (code dest)) :=
  recover (SourceBudget.startFunds (k+1) driver p) (towerCharge k driver p path) credit₀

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
