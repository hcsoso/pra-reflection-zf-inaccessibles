import TimeTravelZF.BoundarySupplyHigherLawful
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

def caller (cs : Term n) := TreeScan.rhs (Env.get cs .zero)
def recordAt (cs : Term n) := Cert.pointer (caller cs)
def entryNote (cs : Term n) := noteAt (recordAt cs)
def entryRef (cs : Term n) := refAt (recordAt cs)
def entryImages (cs : Term n) := Track.Batch.images (recordAt cs)

def reindexSlot (hit : Proof Δ (Travel.slot pool h (datum j f x t r W m u l A B c C D)))
    (eq : Proof Δ (.eq (recordAt cs) (packet t r m))) :
    Proof Δ (Travel.slot pool h (datum j f x (entryNote cs) (entryRef cs) W (entryImages cs)
      u l A B c C D)) := by
  have same := mapTwo .pairCode (mapTwo .pairCode (leftField eq) (leftField (rightField eq)))
    (mapTwo .pairCode (.refl W) (rightField (rightField eq)))
  exact hit.eqTrans (mapOne .succ (mapTwo .pairCode
    (mapTwo .pairCode (.refl _) same.symmEq) (.refl _)))

def ready (k : Nat) (driver : Program 3) (g i table log f x cs W u l A B c C D : Term n) :=
  Formula.conj (Internal.lower (here k driver g i).grade (Denials.rank f))
    (armed k driver g i table log f x (entryNote cs) (entryRef cs) W (entryImages cs)
      u l A B c C D)

def fromPool (all : Proof Δ (Mobile.live k driver g i table log bound pool))
    (hit : Proof Δ (Travel.slot pool h (datum j f x t r W m u l A B c C D)))
    (eq : Proof Δ (.eq (recordAt cs) (packet t r m)))
    (room : Proof Δ (Internal.lower (here k driver g i).grade bound)) :
    Proof Δ (ready k driver g i table log f x cs W u l A B c C D) := by
  have item := Mobile.read all (reindexSlot hit eq)
  exact .conjIntro (withinPrev (extendBound room (.conjLeft item))) (.conjRight (.conjRight item))

def shape (old : Proof Δ (ready k driver g i table log f x cs W u l A B c C D)) :
    Proof Δ (.eq (Physical.source (caller cs)) f) :=
  .conjLeft (.conjRight (.conjRight (.conjLeft (.conjRight old))))

def affordable (old : Proof Δ (ready k driver g i table log f x cs W u l A B c C D)) :
    Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank (Physical.source (caller cs)))) :=
  replaceBound (.refl _) (mapOne gradeCode (shape old).symmEq) (.conjLeft old)

def registeredAt (old : Proof Δ (ready k driver g i table log f x cs W u l A B c C D)) :
    Proof Δ (registration k driver g i (Physical.note (caller cs)) u l A B c C D) :=
  .conjLeft (.conjRight (.conjRight old))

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
