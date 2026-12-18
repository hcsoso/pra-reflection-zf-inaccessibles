import TimeTravelZF.BoundarySupplyHigherPoolEntry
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


def returned (k : Nat) (p u b a d v j z : Term n) :=
  snapshot k p (Merge.output k u b (Travel.fields a d v j z))

theorem riseReturned (k : Nat) (p u b a d v j z : Term n) :
    rise (returned k p u b a d v j z) =
      returned k (rise p) (rise u) (rise b) (rise a) (rise d) (rise v) (rise j) (rise z) := by
  unfold returned
  rw [Preserve.riseSnapshot]
  simp only [Merge.output,Travel.fields,pair,rise,Term.rename_binary,Term.rename_ternary]

def leftEdge (b q : Term n) (hit : Proof Δ (boundedEdge (snapshot k p u) x y)) :
    Proof Δ (boundedEdge (snapshot k p (Merge.output k u b q)) x y) := by
  have e := unpackEdge hit
  exact Paste.keepEdge (archive k p) b q (.conjLeft e) (.conjLeft (.conjRight e))
    (.conjRight (.conjRight e))

def leftGeometry (k : Nat) (p u b a d v j z : Term n) :
    Geometry.Moves (snapshot k p u) (returned k p u b a d v j z) where
  same := fun h => (Saved.directed k p u b a d v j z).edge h
  edge := fun h => leftEdge b (Travel.fields a d v j z) h

def leftInspect (k : Nat) (p u b a d v j z : Term n) :
    Travel.Agreement.ProofTree.Depth.Extension (snapshot k p u) (returned k p u b a d v j z) where
  room := by
    intro Γ
    let q := Travel.fields a d v j z
    exact replaceBound (Paste.sizeEq k (archive k p) u b q).symmEq
      (Prefix.Check.countEq (archive k p) k u).symmEq (fitOfGap (Merge.total k u b q).symmEq)
  roof := fun h => Travel.Agreement.ProofTree.Depth.Bank.certify
    (leftEdge b (Travel.fields a d v j z) (.conjLeft h))
    (Saved.dotSlot b (Travel.fields a d v j z) (.conjLeft (.conjRight h)))
    (.conjRight (.conjRight h))

def leftContext (b a d v j z : Term n)
    (old : Proof Δ (Context.checks N q (snapshot k p u) log w ctx xs cs)) :
    Proof Δ (Context.checks N q (returned k p u b a d v j z) log w ctx xs cs) := by
  refine Move.keep ?_ ?_ ?_ old
  · rw [Preserve.riseSnapshot,riseReturned]
    exact Saved.restoreLink _ _ _ _ _ _ _ _ _ _
  all_goals simp only [Preserve.riseSnapshot,riseReturned]; exact Saved.directed _ _ _ _ _ _ _ _ _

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
