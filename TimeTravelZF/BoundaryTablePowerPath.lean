import TimeTravelZF.BoundaryTablePermanent
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der Power Agreement
open TimeTravelZF.Aux.Union (tail)
variable {n m u : Nat} {Γ : Ctx}

def powerTail (_hu : u < n+1) (r : roof u ∈ Γ) (bad : (localPower 0 u).neg ∈ Γ) :
    Bounded (n+2) m (prec 0 (u+1) :: roof 0 :: prec 1 0 :: Γ.map lift) := by
  apply Bounded.Copy.TimeTravelZF.Aux.Boundary.withScreen (u := u+1) (by omega) (tail (List.mem_cons_of_mem _ (upMem r)))
    (List.mem_cons_self ..)
  have no : (localPower 2 (u+2)).neg ∈ (Γ.map lift).map lift := by
    have h := upMem (upMem bad)
    simp only [lift,rename,renameLocal] at h
    exact h
  exact Bounded.Copy.TimeTravelZF.Aux.Boundary.usePower (u := u+2) (by omega)
    (tail (tail (List.mem_cons_of_mem _ (upMem (upMem r)))))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (tail (tail (List.mem_cons_self ..)))
    (List.mem_cons_self ..) (tail (tail (List.mem_cons_of_mem _ no)))

def powerContext (Γ : Ctx) : Ctx :=
  let t := belongsAt 0 1
  let a := localPower 0 1
  let g := t :: a.neg :: (t.imp a).neg :: Γ.map lift
  (localPower 0 2).neg :: prec 0 2 :: sameAt 1 0 :: g.map lift

theorem atPower {A : F} (old : A ∈ Γ) : A.lift.lift ∈ powerContext Γ :=
  tail (tail (tail (upMem (upMem old))))

end TimeTravelZF.Aux.Boundary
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
open Aux.Boundary (powerTail powerContext atPower)
open Aux.Bounded.Copy.TimeTravelZF.Aux.Boundary (fullPower)

def powerBranch (depth nums : Nat) {Γ : Aux.Ctx} (r : Aux.F.roof 0 ∈ Γ)
    (hr : localRoofs 0 ∈ Γ) (bad : (Aux.Boundary.image ZF.Boundary.fullPower).neg ∈ Γ) : Site :=
  ⟨Aux.Replay.lower (fullPower (n := depth) (m := nums) r hr bad).val.erase Γ,depth+1,nums,Γ⟩

def powerPath : List Bool := List.replicate 11 false ++ [true]

def afterPower (depth nums : Nat) {Γ : Aux.Ctx} (r : Aux.F.roof 0 ∈ Γ) :
    Aux.Der (depth+4) nums (nextContext 0 2 (powerContext Γ)) :=
  (powerTail (n := depth+2) (u := 2) (by omega) (atPower r) (List.mem_cons_self ..)).val

theorem upper (hr : localRoofs 0 ∈ Γ) : localRoofs 2 ∈ powerContext Γ := atPower hr
theorem lower (Γ : Aux.Ctx) : Aux.F.prec 0 2 ∈ powerContext Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

set_option maxHeartbeats 1200000 in
theorem reachesService (depth nums : Nat) {Γ : Aux.Ctx} (r : Aux.F.roof 0 ∈ Γ)
    (hr : localRoofs 0 ∈ Γ) (bad : (Aux.Boundary.image ZF.Boundary.fullPower).neg ∈ Γ) :
    Reach (powerBranch depth nums r hr bad) powerPath
      (entrySite (Nat.succ_pos _) (upper hr) (lower Γ) (afterPower depth nums r)) :=
  .left (.obj (.keep (.left (.unpack (.keep (.obj (.unpack (.keep (.left (.keep (.right .here)))))))))))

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
