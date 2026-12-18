import TimeTravelZF.BoundaryTableRestore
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

def restored (k : Nat) (driver : Program 3)
    (p i table pc f l o h log w ctx xs cs ann kids a b ann₁ kids₁ d m : Term n) :=
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let bctx := TreeScan.push atom row
  let fork := TreeScan.push (neg (neg f)) row
  let Y := proofValue k driver g i pc l w xs
  let root := Control.cutPacket k driver g i pc F l log w xs ctx ann kids
  let trees := TreeScan.push (ByTable.leaf F Y w root) cs
  let log₁ := extendedLog k driver g i pc F l log w xs ctx ann kids
  let j := two i
  let deps := branchDeps k driver g i pc f l w ctx xs a b
  let pc₁ := middlePC pc l
  let log₂ := extendedLog k driver g j pc₁ (neg f) o log₁ w deps bctx ann₁ kids₁
  let val₁ := proofValue k driver g j pc₁ o w deps
  let tag := Control.cutPacket k driver g j pc₁ (neg f) o log₁ w deps bctx ann₁ kids₁
  let book := TreeScan.push (ByTable.leaf (neg f) val₁ w tag) trees
  let pc₂ := finalPC pc l o
  let values := finalDeps k driver g i pc f l o w ctx xs a b
  let next := extendedLog k driver g (two j) pc₂ f h log₂ w values fork d m
  let dst := two (two (two (two j)))
  Formula.conj (Placement.part table (.unary .succ pc₂) h)
    (.conj (SourceBudget.funds (header g).budget (here k driver g dst).board h)
      (rows k driver g dst table next w fork values book))

set_option maxHeartbeats 1200000 in
def restoreFork {ann₁ kids₁ : Term n}
    (state : Proof Δ (flightResult k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X))
    (result : Proof Δ (arrivalAtGrade F k driver (SourceBudget.input k p) i table pc f l o h w ctx xs a b))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two (two i))) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (.unary .succ (two (two i)))) (askPair .zero))) :
    Proof Δ (restored k driver p i table pc f l o h log w ctx xs cs ann kids a b ann₁ kids₁ d m) := by
  have start := Proof.conjRight (Proof.conjLeft state)
  have ok := Proof.conjLeft (Proof.conjLeft start)
  have kept := Proof.conjRight (Proof.conjRight (Proof.conjRight start))
  have site := Proof.conjLeft kept
  have funds := Proof.conjLeft (Proof.conjRight kept)
  have rest := Proof.conjRight (Proof.conjRight kept)
  have fit := Proof.conjLeft rest
  have env := Proof.conjLeft (Proof.conjRight rest)
  have last := Proof.conjRight (Proof.conjRight rest)
  have old := Proof.conjRight (Proof.conjRight last)
  have page := restoreCut d m ok tick choose site funds env fit old result
  have paid := returnedFunds result (h := h) (.conjLeft (Support.Check.header _ _ _ _ _ _ _ _ _ _ _))
  exact .conjIntro (.conjLeft page) (.conjIntro paid (.conjRight page))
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
