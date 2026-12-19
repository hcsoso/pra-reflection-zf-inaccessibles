import TimeTravelZF.BoundaryTablePowerProof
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

namespace Fixed
open Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary (share Collects)
variable {A₀ B₀ C₀ : Aux.F} {target : Nat}

def siteOf (d : Aux.Bounded depth nums Γ) : Site :=
  ⟨Aux.Replay.lower d.val.erase Γ, depth, nums, Γ⟩

def Found (target nums : Nat) (route : List Bool) (s : Site) : Prop :=
  ∃ (γ : Aux.Ctx) (roof : Aux.F.roof 0 ∈ γ) (localH : localRoofs 0 ∈ γ)
    (no : (Aux.Boundary.image ZF.Boundary.fullPower).neg ∈ γ),
    Reach s route (powerBranch target nums roof localH no)

theorem viaUnpack {yes : A₀.conj B₀ ∈ Γ} {d : Aux.Bounded depth nums (A₀ :: B₀ :: Γ)}
    (ok : Found target nums bs (siteOf d)) :
    Found target nums (false :: bs) (siteOf (Aux.Bounded.unpack yes d)) := by
  obtain ⟨γ,r,H,bad,path⟩ := ok
  exact ⟨γ,r,H,bad,.unpack path⟩

theorem viaFirst {no : (A₀.conj B₀).neg ∈ Γ} {d : Aux.Bounded depth nums (A₀.neg :: Γ)}
    {e : Aux.Bounded depth nums (B₀.neg :: Γ)} (ok : Found target nums bs (siteOf d)) :
    Found target nums (true :: bs) (siteOf (Aux.Bounded.split no d e)) := by
  obtain ⟨γ,r,H,bad,path⟩ := ok
  exact ⟨γ,r,H,bad,.right path⟩

theorem viaSecond {no : (A₀.conj B₀).neg ∈ Γ} {d : Aux.Bounded depth nums (A₀.neg :: Γ)}
    {e : Aux.Bounded depth nums (B₀.neg :: Γ)} (ok : Found target nums bs (siteOf e)) :
    Found target nums (false :: true :: false :: bs) (siteOf (Aux.Bounded.split no d e)) := by
  obtain ⟨γ,r,H,bad,path⟩ := ok
  exact ⟨γ,r,H,bad,.left (.right (.keep path))⟩

theorem viaTransport {B' : Aux.F} (eq : B' = B₀)
    (d : Aux.Bounded depth nums (B₀.neg :: Γ))
    (ok : Found target nums bs (siteOf d)) :
    Found target nums bs (siteOf (show Aux.Bounded depth nums (B'.neg :: Γ) from by
      rw [eq]
      exact d)) := by
  cases eq
  exact ok

theorem viaShare {yes : A₀.ex ∈ Γ} {no : B₀.ex.neg ∈ Γ}
    {d : Aux.Bounded (depth+1) nums (B₀.neg :: A₀ :: Γ.map Aux.F.lift)}
    (ok : Found target nums bs (siteOf d)) :
    Found target nums (false :: true :: bs) (siteOf (share yes no d)) := by
  obtain ⟨γ,r,H,bad,path⟩ := viaTransport (Aux.Der.cancel B₀) d ok
  exact ⟨γ,r,H,bad,.obj (.right path)⟩

def closedRoute : List Bool :=
  [false,false,false, false,true,false, false,true,false, true]

theorem atFull {yes : Aux.F.roof 0 ∈ Γ} {hr : localRoofs 0 ∈ Γ}
    {no : (Aux.Boundary.image ZF.Boundary.fullPower).neg ∈ Γ} :
    Found depth nums [] (siteOf (Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary.fullPower (n := depth) (m := nums) yes hr no)) :=
  ⟨Γ,yes,hr,no,.here⟩

theorem atClosed (c₀ : Collects C₀) (yes : Aux.Boundary.node C₀ ∈ Γ)
    (no : (Aux.Boundary.image ZF.Boundary.closed).neg ∈ Γ) :
    Found depth nums closedRoute (siteOf (Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary.closed (n := depth) (m := nums) c₀ yes no)) := by
  unfold Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary.closed closedRoute
  apply viaUnpack
  apply viaUnpack
  apply viaUnpack
  apply viaSecond
  apply viaSecond
  apply viaFirst
  apply atFull

end Fixed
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
