import TimeTravelZF.BoundaryTableTwiceLaw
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

open Travel.Birth (boundedEdge)

def commandsResult (k : Nat) (driver : Program 3)
    (p i table pc f l log w deps ctx ann kids a b t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X row xs book : Term n) :=
  let g := SourceBudget.input k p
  let j := two i
  let next := extendedLog k driver g i pc f l log w deps ctx ann kids
  let N := (header g).budget
  let mid := here k driver g (.unary .succ i)
  let base := debit mid.board
  let x := Series.handle k N mid.log base .zero 0
  let z := Series.handle k N mid.log base .zero 1
  let u := Series.body k N mid.log base .zero 1
  Formula.conj (delivered k driver g j table (neg f) t₁ w (Env.obj w) u₁ l₁ A₁ B₁ c₁ C₁ D₁)
    (twiceResult k driver g j table next a b f (newNote k driver g i pc l w deps)
      (reference log f ctx ann kids) w u .zero (time k N mid.log base .zero 0)
      (time k N mid.log base .zero 1) N (indices x) (indices z)
      t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X row xs book)

def commandsLaw (k : Nat) (driver : Program 3)
    (p i table pc f l log w deps ctx ann kids cs H a b x₁ t₁ r₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T Y R v L I J E P Q y X row xs book : Term n) :=
  let g := SourceBudget.input k p
  let j := two i
  let next := extendedLog k driver g i pc f l log w deps ctx ann kids
  Formula.imp (issued k driver g i table pc f l log w deps ctx ann kids cs H)
    (.imp (armed k driver g j table next (neg f) x₁ t₁ r₁ w (Env.obj w) u₁ l₁ A₁ B₁ c₁ C₁ D₁)
    (.imp (.eq (inputAt k driver g j) (.unary returnCode (packet t₁ r₁ (Env.obj w))))
    (.imp (Internal.lower (here k driver g j).grade (required f))
    (.imp (armed k driver g (.unary .succ j) table next (joinCode 9 (joinCode 2 a b) (neg f)) Y T R w (Env.obj w) v L I J E P Q)
    (.imp (.eq (inputAt k driver g (.unary .succ j)) (.unary returnCode (packet T R (Env.obj w))))
    (.imp (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) f)
    (.imp (Context.equalEnv y w)
    (.imp (Inputs.inRange (Env.obj w) a)
    (.imp (Inputs.inRange (Env.obj w) b)
    (.imp (boundedEdge (snapshot k (here k driver g j).log (here k driver g j).board) (pt w a) (pt w b))
    (.imp (rows k driver g (two j) table next y row xs book)
      (commandsResult k driver p i table pc f l log w deps ctx ann kids a b t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X row xs book))))))))))))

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
