import TimeTravelZF.BoundarySupplyHigherDelay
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

/-- An old reference still addresses the same note. Its slot itself proves the
    new bound, even when the suffix is empty. -/
def laterCaller (a : Term n)
    (ok : Proof Δ (Track.caller N q s log f x t r w m g y (Env.obj y))) :
    Proof Δ (Track.caller N q s (Travel.cat log a) f x t r w m g y (Env.obj y)) := by
  have old := Track.read (Proof.conjLeft ok)
  have index := Proof.conjRight old.acc.index
  have hit := Travel.Birth.old a (Proof.conjLeft index)
  exact .conjIntro (Track.pack ⟨⟨old.acc.value,
    .conjIntro (Grid.inside hit) (.conjIntro hit (.conjRight index))⟩,
    old.source,old.frame,old.rows⟩) (.conjRight ok)

def laterRows (e : Proof Δ (.eq H (Travel.cat log a)))
    (old : Proof Δ (aligned N q s log L w ctx xs cs)) :
    Proof Δ (aligned N q s H L w ctx xs cs) := by
  have change : Move.Raised N q s log s (Travel.cat log a) := by
    unfold Move.Raised
    have cat : rise (Travel.cat log a) = Travel.cat (rise log) (rise a) := by
      simp only [Travel.cat,rise,Term.rename_binary]
    rw [cat]
    exact ⟨fun h => h,fun h => laterCaller _ h⟩
  have base := mapTwo .pairCode (mapTwo .pairCode (.refl N) (mapTwo .pairCode (.refl q)
    (mapTwo .pairCode (.refl s) e))) (.refl w)
  exact .conjIntro (moveBase base (Move.rows change (.conjLeft old))) (.conjRight old)

def laterFork {Ξ : Aux.Ctx} (e : Proof Δ (.eq H (Travel.cat log a)))
    (old : Proof Δ (beforeFork k α υ Ξ driver g i q log L receiver u X Y)) :
    Proof Δ (beforeFork k α υ Ξ driver g i q H L receiver u X Y) :=
  .conjIntro (.conjLeft old) (laterRows e (.conjRight old))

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
