import TimeTravelZF.BoundarySupplyHigherAddress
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

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

def recallAt {Ξ : Aux.Ctx} (rest : Program 3) (L f : Term n)
    (old : Proof Δ (Inputs.passes (checkCode k (compile k (runCode init step rest)))
      (clockAt i) (SourceBudget.input k p)))
    (e : Proof Δ (.eq (event init step (SourceBudget.input k p) (clockAt i))
      (scanning w (.numeral υ) cs a)))
    (rows : Proof Δ (leafRows k α υ (runCode init step rest) Γ (SourceBudget.input k p)
      (clockAt i) q log w xs cs))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).board)))
    (phys : Proof Δ (physicalRows k α υ (runCode init step rest) Γ (SourceBudget.input k p)
      (clockAt i) xs cs))
    (slot : Proof Δ (slotBound k (pt w (.numeral υ))))
    (all : Proof Δ (Mobile.live k (runCode init step rest) (SourceBudget.input k p) (clockAt i)
      table log bound pool))
    (hit : Proof Δ (Travel.slot pool h (datum j (formulaAt α₀ υ₀) x t r W m u l A B c C D)))
    (eq : Proof Δ (.eq (recordAt cs) (packet t r m)))
    (room : Proof Δ (Internal.lower
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).grade bound))
    (small : Proof Δ (Mobile.live k (runCode init step rest) (SourceBudget.input k p) (clockAt i)
      table log d b))
    (le : Proof Δ (Internal.lower (Denials.rank (formulaAt α₀ υ₀)) d))
    (le₀ : Proof Δ (Internal.lower (clockAt i) (two z)))
    (issued : Proof Δ (launched k (runCode init step rest) (SourceBudget.input k p) z table pc
      (formulaAt α₀ υ₀) o q past L V X (val (Source.Quote.contextP (forkContext α₀ υ₀ Ξ)))
      ann kids Y U I J))
    (suffixEq : Proof Δ (.eq log (Travel.cat (extendedLog k (runCode init step rest)
      (SourceBudget.input k p) z pc (formulaAt α₀ υ₀) o past V X
      (val (Source.Quote.contextP (forkContext α₀ υ₀ Ξ))) ann kids) S)))
    (idx : Proof Δ (.eq (Links.number r) (size past))) :
    let row := here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)
    let labels := Waiting.pad (saveLabels L U I J) row.log
    Proof Δ (continued k α υ α₀ υ₀ Ξ init step rest p i q log (savedPage labels f)
      w xs cs u l A B c C D a table W b d X Y) := by
  have call := fromPool all hit eq room
  have ref : Proof Δ (.eq (entryRef cs) r) := leftField (rightField eq)
  have addr := (mapOne .leftCode ref).eqTrans idx
  have tail := recoverFork α₀ υ₀ Ξ old le₀ issued suffixEq call addr
  exact resumeSaved (Γ := Γ) (Ξ := Ξ) rest _ f old e rows fuel phys slot all hit eq room small le tail

end Control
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
