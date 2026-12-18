import TimeTravelZF.BoundaryTableFiltered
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

def branchResult (k : Nat) (driver : Program 3) (p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q : Term n) :=
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let ctx := TreeScan.push atom row
  let deps := TreeScan.push (Inputs.pick row xs atom) xs
  let trees := TreeScan.push (Inputs.pick row cs atom) cs
  let right := unaryCell 1 (TreeScan.push (neg (neg f)) row) (TreeScan.push (neg (neg f)) ctx) H
  let dst := here k driver g (two i)
  let next := extendedLog k driver g i pc (neg f) l log w deps ctx ann kids
  let ref := reference log (neg f) ctx ann kids
  Formula.conj (issued k driver g i table pc (neg f) l log w deps ctx ann kids trees right)
    (.conj (archiveAt k driver g i table pc (neg f) l log w deps ctx ann kids trees)
    (.conj (Saved.anchored k (header g).budget dst.log table next (Links.number ref)
      (joinCode 9 atom (neg f)) Y T R w (Env.obj w) v L I J E P Q)
      (atKept k driver g i table pc (neg f) l H log w deps ctx ann kids row xs cs (pt w a) (pt w b))))

def branchLaw (k : Nat) (driver : Program 3) (p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q : Term n) :=
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let ctx := TreeScan.push atom row
  let right := unaryCell 1 (TreeScan.push (neg (neg f)) row) (TreeScan.push (neg (neg f)) ctx) H
  let cell := cutCell (neg f) ctx l right
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc cell)
    (.imp (SourceBudget.funds (header g).budget (here k driver g i).board cell)
    (.imp (Env.live (width k (here k driver g i).board) (Env.obj w))
    (.imp (WidthScan.valid cell (size (Env.obj w)))
    (.imp (rows k driver g i table log w row xs cs)
    (.imp (mem row atom)
    (.imp (edgeAt k driver g i (pt w a) (pt w b))
    (.imp (armed k driver g i table log (joinCode 9 atom (neg f)) Y T R w (Env.obj w) v L I J E P Q)
      (branchResult k driver p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q)))))))))))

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
