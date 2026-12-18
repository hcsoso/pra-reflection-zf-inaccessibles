import TimeTravelZF.BoundaryTableMargin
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
variable {distance : Nat}

theorem bumps (a d : Nat) (x : Term n) :
    Ordinary.bump (d+a) x = Ordinary.bump a (Ordinary.bump d x) := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (Term.unary .succ) ih

def accumulate (old : Proof Δ (available distance b u))
    (step : Proof Δ (available 1 u t)) : Proof Δ (available (distance+1) b t) := by
  have e := Ordinary.liftBy (4*distance) (Proof.conjRight step)
  rw [← bumps, Nat.add_comm (4*1) (4*distance)] at e
  exact .conjIntro ((Proof.conjLeft step).eqTrans (Proof.conjLeft old))
    (extendBound e (Proof.conjRight old))

def unchanged (b : Term n) : Proof Δ (available 0 b b) :=
  .conjIntro (.refl _) (withinSelf _)

def restored (old : Proof Δ (available distance b u))
    (eq : Proof Δ (.eq (controls t) (controls u))) :
    Proof Δ (available (distance+1) b t) :=
  accumulate old (.conjIntro (mapOne .rightCode eq) (withinNext (withinNext (withinNext (withinNext
    (replaceBound (.refl _) (mapOne .leftCode eq) (withinSelf _)))))))

def advanced (old : Proof Δ (available distance b u))
    (paid : Proof Δ (SourceBudget.spent u t)) :
    Proof Δ (available (distance+1) b t) :=
  accumulate old (.conjIntro (.conjRight paid) (withinNext (withinNext (withinNext
    (replaceBound (.refl _) (Proof.conjLeft paid).symmEq (withinSelf _))))))

def cutAdvance (old : Proof Δ (available distance b u))
    (cost : Proof Δ (.eq (Frame.fuel u) (Ordinary.bump 3 (Frame.fuel t))))
    (pin : Proof Δ (.eq (Command.pointer t) (Command.pointer u))) :
    Proof Δ (available (distance+1) b t) :=
  accumulate old (.conjIntro pin (withinNext
    (replaceBound (.refl _) cost.symmEq (withinSelf _))))

def initialPage (k : Nat) (driver : Program 3) (g : Term n) :
    Proof Δ (available 1 (here k driver g .zero).board (SourceBudget.page k g)) :=
  restored (unchanged _) (SourceBudget.savedControls k driver g)

def advanceInPRA (distance : Nat) : Proof (n := 0) []
    (.all (.all (.all (.imp (available distance (.var 2) (.var 1))
      (.imp (available 1 (.var 1) (.var 0)) (available (distance+1) (.var 2) (.var 0))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact accumulate (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
