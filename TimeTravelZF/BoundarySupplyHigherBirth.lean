import TimeTravelZF.BoundarySupplyHigherCharge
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


def birthEdge (M c i f e : Term n) (old : Proof Δ (boundedEdge (snapshot k p b) x y)) :
    Proof Δ (boundedEdge (Preserve.current k M p b c i f e) x y) := by
  have data := unpackEdge old
  have hx := Proof.conjLeft data
  have hy := Proof.conjLeft (Proof.conjRight data)
  exact projectEdge _ (Preserve.live M p c i f e hx) (Preserve.live M p c i f e hy)
    (Permanent.preserve M p c i f e hx hy (.conjRight (.conjRight data)))

def birthRows (M c i f e h : Term n) (sync : Proof Δ (Ledger.Stay.synced L (snapshot k p b)))
    (old : Proof Δ (aligned N q (snapshot k p b) log L w ctx xs cs)) :
    Proof Δ (aligned N q (Preserve.current k M p b c i f e) log (savedPage L h) w ctx xs cs) := by
  refine growRows ?_ ?_ ?_ ?_ sync old (Preserve.birth M c i f e (.conjLeft old))
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact fun h => Preserve.dotSlot _ _ _ _ _ h
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact ⟨fun h => (Preserve.directed _ _ _ _ _ _ _ _).edge h,fun h => birthEdge _ _ _ _ _ h⟩
  · intro Γ
    rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact replaceBound (Prefix.Check.countEq _ _ _).symmEq (Prefix.Check.countEq _ _ _).symmEq
      (replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext (withinSelf _)))
  · rw [riseSaved]
    exact fun h => Travel.Birth.old (Source.cell _ .zero) h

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
