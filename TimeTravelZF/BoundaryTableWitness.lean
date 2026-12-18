import TimeTravelZF.BoundaryTablePairEdge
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

variable {t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ : Term n}

set_option maxHeartbeats 900000 in
def witnessFromReturns
    (first : Proof Δ (delivered k driver (SourceBudget.input k p) i table (neg f) t₁ w (Env.obj w) u₁ l₁ A₁ B₁ c₁ C₁ D₁))
    (state : Proof Δ (twiceResult k driver (SourceBudget.input k p) i table log a b f t r w u l A B c C D
      t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X ctx xs cs))
    (result : Proof Δ (served k driver (SourceBudget.input k p) i table F t w u l A B c C D
      t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q))
    (eq : Proof Δ (.eq (Env.obj y) (Env.obj w)))
    (left : Proof Δ (Inputs.inRange (Env.obj w) a))
    (right : Proof Δ (Inputs.inRange (Env.obj w) b))
    (slot : Proof Δ (slotBound k (pt w b)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two i))
      (askDraw (Permanent.roof (pt w b))))) :
    Proof Δ (bracket k driver (SourceBudget.input k p) (two i) u w a b) := by
  have second := Proof.conjLeft state
  have back := Proof.conjLeft second
  have ok := Proof.conjLeft back
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight back))
  have fuel := Ordinary.live (Proof.conjLeft funds)
  have joined := Proof.conjLeft (Proof.conjRight state)
  have call := Proof.conjLeft (Proof.conjLeft joined)
  have data := Proof.conjRight joined
  have edge := pairEdgeAt (.conjLeft data) (.conjLeft (.conjRight data))
  have out := RoofStep.provide (.conjLeft (Control.recover ok)) tick fuel (interval ok edge eq slot)
  have ids := Proof.conjRight (Control.recover (RoofStep.passes ok (.conjLeft out)))
  exact bracketOf out ids call result (landingRows second (ByTable.reverseRows (.conjRight first))) left right

def obtained (k : Nat) (driver : Program 3) (g i w a b : Term n) :=
  let u := ChoiceBatch.savedAt k driver g (.unary .succ (two (two i))) .zero
  bracket k driver g (two (two (two (two i)))) u w a b

set_option maxHeartbeats 900000 in
def witnessAtSite {ann₁ kids₁ : Term n}
    (state : Proof Δ (flightResult k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X))
    (result : Proof Δ (arrivalAtGrade F k driver (SourceBudget.input k p) i table pc f l o h w ctx xs a b))
    (left : Proof Δ (Inputs.inRange (Env.obj w) a))
    (right : Proof Δ (Inputs.inRange (Env.obj w) b))
    (slot : Proof Δ (slotBound k (pt w b)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two (two (two (two i)))))
      (askDraw (Permanent.roof (pt w b))))) :
    Proof Δ (obtained k driver (SourceBudget.input k p) i w a b) :=
  witnessFromReturns (.conjLeft (.conjRight state)) (.conjRight (.conjRight state)) result
    (originalObjects k driver _ i pc l w xs) left right slot tick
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
