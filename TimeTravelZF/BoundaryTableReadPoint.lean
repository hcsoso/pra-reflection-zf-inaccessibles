import TimeTravelZF.BoundaryTableLastIndex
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

def endpoint (k : Nat) (b : Term n) := Term.unary .pred (width k b)

set_option maxHeartbeats 1100000 in
def readPoint {ann₁ kids₁ : Term n}
    (state : Proof Δ (flightResult k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X))
    (result : Proof Δ (arrivalAtGrade F k driver (SourceBudget.input k p) i table pc f l o h w ctx xs a b))
    (slot : Proof Δ (slotBound k (pt w b)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two (two (two (two i)))))
      (askDraw (Permanent.roof (pt w b))))) :
    let g := SourceBudget.input k p
    Proof Δ (.eq (endpoint k (here k driver g (two (two (two (two (two i)))))).board)
      (pointAtReturn k driver g i)) := by
  let g := SourceBudget.input k p
  let clock := two (two (two (two i)))
  let src := here k driver g clock
  have back := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight state)))
  have ok := Proof.conjLeft back
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight back))
  have draw := RoofStep.atLevel (.conjLeft (Control.recover ok)) tick (Ordinary.live (.conjLeft funds)) slot
  have board := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight draw)))
  have len := (mapOne (Machine.width k) board).eqTrans
    (Frame.pastWidth k (header g).budget src.log src.board (pt w b) .one
      (.binary (Machine.upperEdges k) (debit src.board) (pt w b)))
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft result))
  have trip := Proof.conjLeft receipt
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight trip))))
  exact (mapOne .pred (lastImage len eq)).eqTrans (predSucc _)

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
