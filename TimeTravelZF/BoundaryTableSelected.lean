import TimeTravelZF.BoundaryTableFire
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

def reindexSlot (hit : Proof Δ (Travel.slot pool h (datum j f x t r W m u l A B c C D)))
    (eq : Proof Δ (.eq (z) (packet t r m))) :
    Proof Δ (Travel.slot pool h (datum j f x (noteAt z) (refAt z) W (Track.Batch.images z)
      u l A B c C D)) := by
  have same := mapTwo .pairCode (mapTwo .pairCode (leftField eq) (leftField (rightField eq)))
    (mapTwo .pairCode (.refl W) (rightField (rightField eq)))
  exact hit.eqTrans (mapOne .succ (mapTwo .pairCode
    (mapTwo .pairCode (.refl _) same.symmEq) (.refl _)))


def useSelection (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) j (SourceBudget.input k p)))
    (le : Proof Δ (Internal.lower j (two i)))
    (e : Proof Δ (.eq H (Travel.cat
      (extendedLog k driver (SourceBudget.input k p) i pc F l log w xs ctx ann kids) a)))
    (src : Proof Δ (newCall k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids))
    (saved : Proof Δ (archiveAt k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids cs))
    (all : Proof Δ (Mobile.live k driver (SourceBudget.input k p) j table H bound pool))
    (sel : Proof Δ (Control.Waiting.selected pool h (size log) F z))
    (cmd : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) j) (OrdinaryCall.request (noteAt z) F)))
    (grade : Proof Δ (Internal.lower (here k driver (SourceBudget.input k p) j).grade bound)) :
    let item := Env.get pool h
    Proof Δ (restoration k driver (SourceBudget.input k p) j table pc F l H xs ctx cs (noteAt z)
      (fst (snd (snd (fst item)))) (Track.Batch.images z) (fst (fst (snd item)))
      (fst (snd (fst (snd item)))) (snd (snd (fst (snd item)))) (fst (fst (snd (snd item))))
      (snd (fst (snd (snd item)))) (fst (snd (snd (snd item)))) (snd (snd (snd (snd item))))) := by
  have hit := reindexSlot (Control.Waiting.selectedHit sel) (Proof.conjRight (.conjRight sel))
  have idx := Control.Waiting.resolveTrack (Proof.conjLeft sel) hit
  have act := Mobile.read all hit
  exact fire ok le e idx src saved (.conjRight (.conjRight act)) cmd
    (withinPrev (extendBound grade (.conjLeft act)))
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
