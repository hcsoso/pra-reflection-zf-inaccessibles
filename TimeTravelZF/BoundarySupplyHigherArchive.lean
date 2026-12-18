import TimeTravelZF.BoundarySupplyHigherSaved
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


theorem riseSaved (p b : Term n) : rise (savedPage p b) = savedPage (rise p) (rise b) := by
  simp only [savedPage,rise,Term.rename_binary,Term.rename_zero]

def extendChecks (b : Term n) (old : Proof Δ (Context.checks N q (snapshot k p u) log w ctx xs cs)) :
    Proof Δ (Context.checks N q (snapshot k (savedPage p b) u) log w ctx xs cs) := by
  refine Move.keep ?_ ?_ ?_ old
  · simp only [Preserve.riseSnapshot,riseSaved]
    exact Saved.appendLink _ _ _ _ _
  all_goals simp only [Preserve.riseSnapshot,riseSaved]; exact Saved.unchanged _ _ _ _

def sameInspect (k : Nat) (p P u : Term n) :
    Travel.Agreement.ProofTree.Depth.Extension (snapshot k p u) (snapshot k P u) where
  room := replaceBound (mapOne Lists.size (Saved.sameDots k P p u)) (.refl _) (withinSelf _)
  roof := fun h => Travel.Agreement.ProofTree.Depth.Bank.project (Saved.sameDots k p P u)
    (mapOne .rightCode ((Prefix.Check.graphEq _ _ _).eqTrans (Prefix.Check.graphEq _ _ _).symmEq)) h

def appendAligned (b f : Term n) (sync : Proof Δ (Ledger.Stay.synced L (snapshot k p u)))
    (old : Proof Δ (aligned N q (snapshot k p u) log L w ctx xs cs)) :
    Proof Δ (aligned N q (snapshot k (savedPage p b) u) log (savedPage L f) w ctx xs cs) := by
  let s := snapshot k p u
  let t := snapshot k (savedPage p b) u
  have src := Proof.conjLeft old
  have r₁ := Proof.conjRight old
  have r₂ := Proof.conjRight r₁
  have r₃ := Proof.conjRight r₂
  have pre : Ledger.Stay.Prefix (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact fun h => (mapTwo Lists.lookup (Saved.sameDots _ _ _ _) (.refl _)).eqTrans h
  have move : Geometry.Moves (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact Geometry.Moves.board ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)
  have insp : Transport.Raised s t := by
    unfold Transport.Raised s t
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact sameInspect _ _ _ _
  have retain : Ledger.PhysicalRows.Raised s t :=
    fun h => Ledger.Physical.liftEntry move.same move.edge h
  have grow : Ledger.Extends (rise L) (rise (savedPage L f)) := by
    rw [riseSaved]
    exact fun h => Travel.Birth.old (Source.cell (rise f) .zero) h
  exact .conjIntro (extendChecks b src)
    (.conjIntro (Ledger.Stay.rows pre grow src sync (.conjLeft r₁))
    (.conjIntro (Transport.rows insp src (.conjLeft r₂))
    (.conjIntro (GeometryKeep.rows pre grow move src sync (.conjLeft r₁) (.conjLeft r₃))
      (Ledger.PhysicalRows.rows retain src (.conjRight r₃)))))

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
