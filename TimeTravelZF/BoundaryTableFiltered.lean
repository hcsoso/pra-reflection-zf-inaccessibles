import TimeTravelZF.BoundaryTableCutState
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

open Control (cutPacket)

def filteredRows (k : Nat) (driver : Program 3)
    (g i table pc F l log w deps ctx ann kids row xs cs : Term n) :=
  let next := extendedLog k driver g i pc F l log w deps ctx ann kids
  let x := proofValue k driver g i pc l w deps
  let tag := cutPacket k driver g i pc F l log w deps ctx ann kids
  let cert := ByTable.leaf F x w tag
  rows k driver g (two i) table next w (TreeScan.push (neg F) row)
    (TreeScan.push x xs) (TreeScan.push cert cs)

def filterRight (call : Proof Δ (newCall k driver g i table pc F l log w deps ctx ann kids))
    (fit : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) F))
    (tail : Proof Δ (rows k driver g (two i) table log w row xs cs)) :
    Proof Δ (filteredRows k driver g i table pc F l log w deps ctx ann kids row xs cs) := by
  have data := ByTable.ordinary (Proof.conjLeft call)
  have root := ByTable.leafProof (ByTable.atBirth data fit)
  exact ByTable.extend (ByTable.append _ tail) root

def atKept (k : Nat) (driver : Program 3)
    (g i table pc F l R log w deps ctx ann kids row xs cs x z : Term n) :=
  let dst := here k driver g (two i)
  Formula.conj (Placement.part table (.binary skipLeft pc l) R)
    (.conj (SourceBudget.funds (header g).budget dst.board R)
    (.conj (WidthScan.valid R (size (Env.obj w)))
    (.conj (Env.live (width k dst.board) (Env.obj w))
    (.conj (.eq dst.grade (here k driver g i).grade)
    (.conj (edgeAt k driver g (two i) x z)
      (filteredRows k driver g i table pc F l log w deps ctx ann kids row xs cs))))))

def enterKept
    (step : Proof Δ (cutStep k driver g i table pc F l (unaryCell 1 h d R) ctx w x z))
    (call : Proof Δ (newCall k driver g i table pc F l log w deps ctx ann kids))
    (fit : Proof Δ (WidthScan.valid (cutCell F ctx l (unaryCell 1 h d R)) (size (Env.obj w))))
    (tail : Proof Δ (rows k driver g i table log w row xs cs)) :
    Proof Δ (atKept k driver g i table pc F l R log w deps ctx ann kids row xs cs x z) := by
  have pair := Proof.conjRight step
  have site := Proof.conjRight pair
  have paid := Proof.conjRight site
  have parts := WidthScan.cutParts fit
  have child := SourceBudget.unaryBounds (.refl _) (Proof.conjRight (Proof.conjLeft paid))
  have data := Proof.conjRight paid
  have edges := Proof.conjRight (Proof.conjRight data)
  have next := pairStep (Proof.conjLeft pair) (draw (Proof.conjLeft step) tail)
  exact .conjIntro (Placement.unary (.conjLeft site)) (.conjIntro
    (SourceBudget.savedChild (.conjLeft paid) child (.refl _)) (.conjIntro
    (WidthScan.keepPart (.conjRight (.conjRight parts))) (.conjIntro (.conjLeft data)
    (.conjIntro (.conjLeft (.conjRight data)) (.conjIntro (.conjLeft edges)
      (filterRight call (.conjLeft parts) next))))))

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
