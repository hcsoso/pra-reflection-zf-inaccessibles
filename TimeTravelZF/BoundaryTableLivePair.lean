import TimeTravelZF.BoundaryTableSelectCopy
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

def selectedResult (k : Nat) (driver : Program 3)
    (g i table log a b f t r w m u l A B c C D T v L I J E P Q y X ctx xs cs pool h : Term n) :=
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let tag := returnTag k g T v L I J E P Q t r m A B c C D
  let trees := TreeScan.push (pairTree a b f y X (OrdinaryCall.Copy.payload k v t) tag) cs
  Formula.conj (joinedResult k driver g i table log a b f t r w m u l A B c C D T v L I J E P Q y X ctx xs cs)
    (selectedState k driver g (.unary .succ i) table log (Mobile.image k pool v q)
      h (Links.number r) f trees)

def selectPair (X : Term n)
    (outer : Proof Δ (armed k driver g i table log (joinCode 9 (joinCode 2 a b) (neg f)) Y T R w M v L I J E P Q))
    (inner : Proof Δ (Mobile.live k driver g i table log (required f) pool))
    (hit : Proof Δ (Travel.slot pool h (datum j f x t r w m u l A B c C D)))
    (done : Proof Δ (delivered k driver g i table (joinCode 9 (joinCode 2 a b) (neg f)) T w M v L I J E P Q))
    (rel : Proof Δ (Rows.done (snapshot k (here k driver g i).log (here k driver g i).board) (Env.obj w) m M))
    (width : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) f))
    (envEq : Proof Δ (Context.equalEnv y w))
    (left : Proof Δ (Inputs.inRange (Env.obj w) a)) (right : Proof Δ (Inputs.inRange (Env.obj w) b))
    (edge : Proof Δ (boundedEdge (snapshot k (here k driver g i).log (here k driver g i).board)
      (Env.get m a) (Env.get m b)))
    (tail : Proof Δ (rows k driver g (.unary .succ i) table log y ctx xs cs)) :
    Proof Δ (selectedResult k driver g i table log a b f t r w m u l A B c C D T v L I J E P Q y X ctx xs cs pool h) := by
  have old := Proof.conjRight (Proof.conjRight (Mobile.read inner hit))
  have result := joinReturn X old done rel width envEq (landingEdge done rel envEq left right edge) tail
  have record := Proof.conjRight (Proof.conjRight (Proof.conjRight result))
  exact .conjIntro result (selectLanding outer inner hit done
    (Denials.throughPairRight _ (Denials.direct f)) record)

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
