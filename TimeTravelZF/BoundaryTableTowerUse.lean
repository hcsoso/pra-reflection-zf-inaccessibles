import TimeTravelZF.BoundaryTableTowerBook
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
open Theory.Compile.TowerReplay (start)
open TreeScan.Library (advance)

/-- The address determines the context, without choosing an existential witness. -/
def powerFrameAt (k j : Nat) := ((route k j).foldl TreeScan.Library.advance (Theory.Compile.TowerReplay.start k)).gamma

theorem frameFacts {k j : Nat} (hj : j ≤ k) :
    Aux.F.roof 0 ∈ powerFrameAt k j ∧ localRoofs 0 ∈ powerFrameAt k j ∧
    (Aux.Boundary.image ZF.Boundary.fullPower).neg ∈ powerFrameAt k j := by
  obtain ⟨γ,r,H,bad,path⟩ := fromBook k j hj
  unfold powerFrameAt
  rw [path.read]
  exact ⟨r,H,bad⟩

theorem powerAt {k j : Nat} (hj : j ≤ k) :
    Reach (Theory.Compile.TowerReplay.start k) (route k j)
      (powerBranch j 0 (frameFacts hj).1 (frameFacts hj).2.1 (frameFacts hj).2.2) := by
  obtain ⟨γ,r,H,bad,path⟩ := fromBook k j hj
  have same : powerFrameAt k j = γ := congrArg Site.gamma path.read
  suffices ∀ (δ : Aux.Ctx) (a : Aux.F.roof 0 ∈ δ) (b : localRoofs 0 ∈ δ)
      (c : (Aux.Boundary.image ZF.Boundary.fullPower).neg ∈ δ), δ = γ →
      Reach (Theory.Compile.TowerReplay.start k) (route k j) (powerBranch j 0 a b c) from
    this _ _ _ _ same
  intro δ a b c eq
  subst δ
  exact path

def serviceRoute (k j : Nat) := route k j ++ powerPath

theorem serviceAt {k j : Nat} (hj : j ≤ k) :
    Reach (Theory.Compile.TowerReplay.start k) (serviceRoute k j)
      (entrySite (Nat.succ_pos _) (upper (frameFacts hj).2.1)
        (lower _) (afterPower j 0 (frameFacts hj).1)) :=
  (powerAt hj).append (reachesService _ _ _ _ _)

theorem differentLevels {k j l : Nat} (hj : j ≤ k) (hl : l ≤ k)
    (same : serviceRoute k j = serviceRoute k l) : j = l := by
  have a := (serviceAt hj).read
  rw [same, (serviceAt hl).read] at a
  have b := congrArg Site.objs a
  change l + 3 = j + 3 at b
  omega

def atLevelInPRA {k j : Nat} (hj : j ≤ k)
    (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (powerLaw (frameFacts hj).1 (frameFacts hj).2.1 (route k j) k j 0 init step rest
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) :=
  powerInContext _ _ _ (powerAt hj) init step rest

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
