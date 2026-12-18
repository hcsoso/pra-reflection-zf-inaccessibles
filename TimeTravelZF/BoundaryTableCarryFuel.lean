import TimeTravelZF.BoundaryTableDebit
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

def toChild (k j : Nat) :=
  serviceRoute k j ++ [true,false,true,false,false,false,false,false,false,false]

theorem atChild {k j : Nat} (hj : j ≤ k) :
    let γ := nextContext 0 2 (powerContext (powerFrameAt k j))
    Reach (Theory.Compile.TowerReplay.start k) (toChild k j)
      ⟨Aux.Replay.lower (afterPower j 0 (frameFacts hj).1).erase γ, j+4, 0, γ⟩ :=
  (serviceAt hj).append ((keyPath (Nat.succ_pos _) (upper (frameFacts hj).2.1)
    (lower _) (afterPower j 0 (frameFacts hj).1)).append (continuePath _ _ _ _ _ _))

def surplus (extra : Nat) (x : Term n) :
    Proof Δ (Internal.lower (Ordinary.bump extra x) x) := by
  induction extra with
  | zero => exact withinSelf _
  | succ j ih => exact withinNext ih

def carryTen {distance : Nat} (old : Proof Δ (available distance b u))
    (cost : Proof Δ (costBetween 6 u t)) : Proof Δ (available (distance+10) b t) := by
  have more : Proof Δ (Internal.lower (Ordinary.bump 40 (Frame.fuel t)) (Frame.fuel u)) :=
    replaceBound (.refl _) (Proof.conjLeft cost).symmEq (surplus 34 (Ordinary.bump 6 (Frame.fuel t)))
  have bound := Ordinary.liftBy (4*distance) more
  rw [← bumps, Nat.add_comm 40 (4*distance)] at bound
  unfold available
  rw [Nat.mul_add]
  exact .conjIntro ((Proof.conjRight cost).eqTrans (Proof.conjLeft old))
    (extendBound bound (Proof.conjRight old))

def atChildCredit (k j : Nat)
    (old : Proof Δ (available ((serviceRoute k j).length+1) b u))
    (cost : Proof Δ (costBetween 6 u t)) :
    Proof Δ (available ((toChild k j).length+1) b t) := by
  rw [show (toChild k j).length+1 = (serviceRoute k j).length+1+10 by
    simp only [toChild,List.length_append,List.length_cons,List.length_nil]]
  exact carryTen old cost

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
