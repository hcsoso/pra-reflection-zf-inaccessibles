import TimeTravelZF.BoundaryTableStableProof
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

/-- An ordinary point cannot represent a permanent point. Two permanent
points agree only at the same index. -/
def rigid (ok : Proof Δ (Identity.coherent k b)) (same : Proof Δ (Return.same b x j))
    (slot : Proof Δ (slotBound k j)) : Proof Δ (.eq x j) := by
  have facts := Identity.read ok same
  have hx := Proof.conjLeft facts
  have hj := Proof.conjLeft (Proof.conjRight facts)
  have link := Proof.conjRight (Proof.conjRight facts)
  have right := (Inputs.value (Identity.position hj)).eqTrans (Identity.boundary b slot)
  have left := Inputs.value (Identity.position hx)
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · let P := Internal.lower x (.numeral k)
    have le : Proof (P :: Δ) P := assumeEq
    have ordinary := Identity.raw (Merge.actualSlot (PRA.under P hx) le)
    have clash := (leftField ((PRA.under P left).eqTrans ordinary)).symmEq.eqTrans
      (PRA.under P ((Proof.conjLeft link).eqTrans (leftField right)))
    exact .absurd (.impElim (.succNotZero _) clash)
  · let P := upper x (.numeral k)
    have lt : Proof (P :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    have fixed₀ := (PRA.under P left).eqTrans (Identity.boundary b lt)
    exact (leftField (rightField fixed₀)).symmEq.eqTrans
      (PRA.under P ((Proof.conjRight link).eqTrans (leftField (rightField right))))

def throughRows (ok : Proof Δ (Identity.coherent k b))
    (rows : Proof Δ (Rows.done (snapshot k p b) h m (Env.obj w)))
    (pos : Proof Δ (Inputs.inRange h i))
    (slot : Proof Δ (slotBound k (pt w i))) :
    Proof Δ (.eq (Env.get m i) (pt w i)) := by
  have eq := Rows.decode (Inputs.atRow rows pos)
  have graph := mapOne .leftCode (Prefix.Check.graphEq (Δ := Δ) (archive k p) k b)
  exact rigid ok (changeMem graph.symmEq (.conjLeft (.conjRight (.conjRight eq)))) slot

def throughCopy (u : Term n)
    (pos : Proof Δ (Inputs.inRange m i))
    (slot : Proof Δ (slotBound k (Env.get m i))) :
    Proof Δ (.eq (Env.get (translated k u m) i) (Env.get m i)) :=
  (OrdinaryCall.Copy.slotEq k u (.refl _) pos).symmEq.eqTrans (Permanent.pinned _ slot)

def rigidInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.imp (Identity.coherent k (.var 2))
      (.imp (Return.same (.var 2) (.var 1) (.var 0))
        (.imp (slotBound k (.var 0)) (.eq (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact rigid (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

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
