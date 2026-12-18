import TimeTravelZF.BoundaryTableEnterProof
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

def resumeEnv (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D)) :
    Proof Δ (Context.equalEnv (Context.resume t) w) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old)))
  have eq := mapOne bindings (Proof.conjLeft data)
  have branch := Context.branchEnv (Δ := Δ) (counter t) (Annotation.frame t)
  exact .conjIntro ((Proof.conjLeft branch).eqTrans (mapOne .leftCode eq))
    ((Proof.conjRight branch).eqTrans (mapOne .rightCode eq))

/-- The two intervening logical records are appended in their actual order.
The saved board itself remains at its original address. -/
def completeTail (z h : Term n)
    (page : Proof Δ (stored k driver g i table log w ctx xs cs u))
    (done : Proof Δ (delivered k driver g (.unary .succ (two (two i))) table f t w m u l A B c C D))
    (envEq : Proof Δ (Context.equalEnv y w)) :
    Proof Δ (rows k driver g (two (two (two i))) table (Travel.snoc (Travel.snoc log z) h) y ctx xs cs) := by
  have checked := Proof.conjLeft (Proof.conjLeft done)
  have ok := Inputs.previous checked
  have le : Proof Δ (Internal.lower (.unary .succ (two (two i))) i) :=
    withinNext (withinNext (withinNext (withinNext (withinNext (withinSelf i)))))
  have kept := Waiting.keep ok le page
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  exact ByTable.reframe envEq (ByTable.append h (ByTable.append z (land step kept)))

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
