import TimeTravelZF.BoundaryTableSite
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

open Source.Quote (form contextP addr)
open Library.Encode (Builds ident cons raw)
variable (hi : α < depth) (service : localRoofs υ ∈ Γ) (below : Aux.F.prec α υ ∈ Γ)
  (next : Aux.Der (depth+1) nums (nextContext α υ Γ))

def movePart (eq : Proof Δ (.eq x y)) (site : Proof Δ (Placement.part table pc x)) :
    Proof Δ (Placement.part table pc y) :=
  Placement.place (site.eqTrans (mapTwo Lists.append (mapOne tableCode eq) (.refl _)))

def moveFunds (eq : Proof Δ (.eq x y)) (paid : Proof Δ (SourceBudget.funds N b x)) :
    Proof Δ (SourceBudget.funds N b y) := by
  have h := SourceBudget.depthEq eq
  have u := mapTwo .add h h
  have v := mapTwo .add u u
  have cost := mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ v))))
  exact .conjIntro (.conjIntro (.conjLeft (.conjLeft paid))
    (replaceBound (.refl _) cost (.conjRight (.conjLeft paid))))
    (replaceBound (.refl _) (SourceBudget.demandEq eq) (.conjRight paid))

def entrySlots (path : Reach (Theory.Compile.TowerReplay.start k) bs (entrySite hi service below next))
    (room : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral depth))) :
    Proof Δ (.conj (Inputs.inRange (Env.obj w) (.numeral α))
      (Inputs.inRange (Env.obj w) (.numeral υ))) := by
  have slots := Command.Selector.bindings (path.append (keyPath hi service below next)) room
  exact .conjIntro (Grid.inside (.conjRight slots)) (Grid.inside (.conjLeft slots))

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
