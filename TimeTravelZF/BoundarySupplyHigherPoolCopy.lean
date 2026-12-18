import TimeTravelZF.BoundarySupplyHigherSelect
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

namespace Waiting

def copySelection (outer : Proof Δ (armed k driver g i table log F X T R W M v L I J E P Q))
    (inner : Proof Δ (Mobile.live k driver g i table log bound pool))
    (old : Proof Δ (selected pool h j f a))
    (tag : Proof Δ (.eq b (packet T R M))) :
    let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
    Proof Δ (selected (Mobile.image k pool v q) h j f (.binary (Copy.copyCode k) b a)) := by
  let z := Env.get pool h
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  have hit := Inputs.available (Proof.conjLeft (Proof.conjLeft old))
  have raw := hit.eqTrans (mapOne .succ (unpair z).symmEq)
  have data := Mobile.read inner raw
  have code := Copy.compute outer (.conjRight (.conjRight data))
  have copied := Mobile.atSlot k v q hit
  have result := (mapTwo (Copy.copyCode k) tag (Proof.conjRight (Proof.conjRight old))).eqTrans code
  exact selectDatum copied (.conjRight (.conjLeft old)) (.conjLeft (.conjRight old)) result

def addSelection (x : Term n) (old : Proof Δ (selected pool h j f a)) :
    Proof Δ (selected (Travel.snoc pool x) h j f a) := by
  have hit := Travel.Birth.keep x (selectedHit old)
  exact selectDatum hit (.conjRight (.conjLeft old)) (.refl _) (.conjRight (.conjRight old))

def activeSelection (active : Proof Δ (Mobile.live k driver g i table log bound pool))
    (old : Proof Δ (selected pool h j f (recordAt cs)))
    (room : Proof Δ (Internal.lower (here k driver g i).grade bound)) :
    let z := Env.get pool h
    Proof Δ (ready k driver g i table log f (snd (snd (fst (fst z)))) cs
      (fst (snd (snd (fst z)))) (fst (fst (snd z))) (fst (snd (fst (snd z))))
      (snd (snd (fst (snd z)))) (fst (fst (snd (snd z)))) (snd (fst (snd (snd z))))
      (fst (snd (snd (snd z)))) (snd (snd (snd (snd z))))) :=
  fromPool active (selectedHit old) (.conjRight (.conjRight old)) room

end Waiting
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
