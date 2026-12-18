import TimeTravelZF.BoundarySupplyRoofReplay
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
open Aux (Der)
open Aux.Boundary (higher localRoofs withHigher)

def instanceBody (υ : Nat) : Aux.F :=
  .conj (.prec 0 (υ+1)) (higher 0 (υ+1)).neg

def instanceForm (α υ : Nat) : Aux.F :=
  .conj (.prec α υ) (higher α υ).neg

def instanceSite (α υ depth nums : Nat) (Γ : Aux.Ctx) : Site :=
  ⟨.instanceAt (instanceBody υ) α (.clash (instanceForm α υ)),
    depth, nums, instanceForm α υ :: Γ⟩

def forkContext (α υ : Nat) (Γ : Aux.Ctx) :=
  (higher α υ).neg.neg :: (instanceForm α υ).neg :: Γ

def sourceContext (α υ : Nat) (Γ : Aux.Ctx) :=
  higher α υ :: forkContext α υ Γ

def nextContext (α υ : Nat) (Γ : Aux.Ctx) : Aux.Ctx :=
  .prec 0 (υ+1) :: .roof 0 :: .prec (α+1) 0 :: Γ.map Aux.F.lift

variable (hi : α < depth) (service : localRoofs υ ∈ Γ) (below : Aux.F.prec α υ ∈ Γ)
  (next : Der (depth+1) nums (nextContext α υ Γ))

def entrySite : Site :=
  ⟨Aux.Replay.lower (withHigher hi service below next).erase Γ,depth,nums,Γ⟩

def continuation (α υ : Nat) (Γ : Aux.Ctx) (next : Aux.Tree) : Aux.Tree :=
  let P := Aux.F.prec 0 (υ+1)
  let R := Aux.F.roof 0
  let Q := Aux.F.prec (α+1) 0
  let context := P :: R.conj Q :: (sourceContext α υ Γ).map Aux.F.lift
  .unpack P (R.conj Q) (.keep context (.unpack R Q
    (.keep (nextContext α υ Γ) (Aux.Replay.lower next (nextContext α υ Γ)))))

def keySite (α υ depth nums : Nat) (Γ : Aux.Ctx) (next : Aux.Tree) :=
  witnessSite α υ depth nums (continuation α υ Γ next) (sourceContext α υ Γ)

def receiverSite (α υ depth nums : Nat) (Γ : Aux.Ctx) : Site :=
  ⟨.clash (higher α υ).neg,depth,nums,(higher α υ).neg :: forkContext α υ Γ⟩

theorem instantiates (α υ : Nat) : (instanceBody υ).inst α = instanceForm α υ := rfl

theorem instancePath :
    Reach (entrySite hi service below next) [false] (instanceSite α υ depth nums Γ) :=
  .left .here

theorem keyPath :
    Reach (entrySite hi service below next) [true,false,true,false,false]
      (keySite α υ depth nums Γ next.erase) :=
  .right (.left (.right (.keep (.left .here))))

theorem receiverPath :
    Reach (entrySite hi service below next) [true,false,true,false,true]
      (receiverSite α υ depth nums Γ) :=
  .right (.left (.right (.keep (.right .here))))

theorem continuePath (α υ depth nums : Nat) (Γ : Aux.Ctx) (next : Aux.Tree) :
    Reach (keySite α υ depth nums Γ next) [false,false,false,false,false]
      ⟨Aux.Replay.lower next (nextContext α υ Γ),depth+1,nums,nextContext α υ Γ⟩ :=
  .obj (.unpack (.keep (.unpack (.keep .here))))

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
