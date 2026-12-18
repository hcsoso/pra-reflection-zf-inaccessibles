import TimeTravelZF.BoundaryTableSecond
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

def orderTree (a b y X : Term n) :=
  TreeScan.node (Cert.header (joinCode 2 a b) X y .zero) .zero .zero

def pairTree (a b f y X Y z : Term n) :=
  let F := joinCode 9 (joinCode 2 a b) (neg f)
  TreeScan.node (Cert.header F (evidencePair X Y) y .zero)
    (orderTree a b y X) (ByTable.leaf f Y y z)

def pairRecord (a b f y X Y z cs : Term n) :
    Proof Δ (.eq (Control.recordAt (TreeScan.push (pairTree a b f y X Y z) cs)) z) := by
  let F := joinCode 9 (joinCode 2 a b) (neg f)
  let root := Cert.header F (evidencePair X Y) y .zero
  let left := orderTree a b y X
  let right := ByTable.leaf f Y y z
  have head := Env.first (Δ := Δ) (pairTree a b f y X Y z) cs
  have e := (mapOne .rightCode (mapOne .rightCode (mapOne .pred head))).eqTrans
    ((mapOne .rightCode (Script.Scan.tailEq root (pair left right))).eqTrans (pairFields.right left right))
  exact (Context.pointerEq e).eqTrans (ProofTree.packetEq _ _ _ _ _ _)

def pairPhysical (X Y z f : Term n) (edge : Proof Δ (boundedEdge s (pt y a) (pt y b))) :
    Proof Δ (Ledger.Physical.ok s (pairTree a b f y X Y z)) :=
  Ledger.Physical.combine (Ledger.Physical.leaf (by decide) (Ledger.Physical.order edge))
    (Ledger.Physical.leaf (by decide) (Ledger.Physical.other (by decide) (by decide) (by decide)))

def orderValid (N table s log y a b X : Term n) :
    Proof Δ (Parametric.valid ByTable.testAt N table s log y (joinCode 2 a b) X (orderTree a b y X)) :=
  Parametric.make (.conjIntro (ByTable.positive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))

def pairValid (a b X : Term n)
    (right : Proof Δ (Parametric.valid ByTable.testAt N table s log y (neg f) Y (ByTable.leaf f Y y z))) :
    Proof Δ (Parametric.valid ByTable.testAt N table s log y (joinCode 9 (joinCode 2 a b) (neg f))
      (evidencePair X Y) (pairTree a b f y X Y z)) :=
  ByTable.combine .zero (orderValid _ _ _ _ _ _ _ _) right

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
