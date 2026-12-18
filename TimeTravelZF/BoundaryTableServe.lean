import TimeTravelZF.BoundaryTableMeasurements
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

open OrdinaryCall.Copy (packetNote)
variable {t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ : Term n}

def served (k : Nat) (driver : Program 3)
    (g i table f t w u l A B c C D t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q : Term n) :=
  let q := ChoiceBatch.pasteData (header g).budget (markDot t₁) (Annotation.origin t₁) l₁ A₁ B₁ c₁ C₁ D₁
  let q' := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let note := packetNote k u₁ q t A B c C D
  let images := translated k u₁ (Env.obj w)
  let cost := remaining c q
  let left := translated k u₁ C
  let right := translated k u₁ D
  let finalNote := packetNote k v q' note A B cost left right
  delivered k driver g (.unary .succ (two i)) table f finalNote w (translated k v images) u l A B
    (remaining cost q') (translated k v left) (translated k v right)

set_option maxHeartbeats 800000 in
def serve (state : Proof Δ (twiceResult k driver (SourceBudget.input k p) i table log a b f t r w u l A B c C D
      t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q y X ctx xs cs))
    (grade : Proof Δ (.eq (here k driver (SourceBudget.input k p) (two i)).grade (required f)))
    (fit : Proof Δ (slotBound k (pt w b)))
    (outer : Proof Δ (.eq (Merge.count v) (savedCount k x)))
    (inner : Proof Δ (.eq (Merge.count u₁) (savedCount k (afterCutWidth x))))
    (old : Proof Δ (locations t (.unary .succ (afterCutWidth (afterCutWidth x)))
      (two (afterCutWidth (afterCutWidth x))) (.unary .succ (afterCutWidth (afterCutWidth x)))))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two i)) (askDraw (Permanent.roof (pt w b)))))
    (cmd : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (.unary .succ (two i))) (serviceCommand k x f))) :
    Proof Δ (served k driver (SourceBudget.input k p) i table f t w u l A B c C D t₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T v L I J E P Q) := by
  have back := Proof.conjLeft (Proof.conjLeft state)
  have ok := Proof.conjLeft back
  have funds := Proof.conjRight (Proof.conjRight (Proof.conjRight back))
  have fuel := Ordinary.live (Proof.conjLeft funds)
  have draw := RoofStep.atLevel (k := k) (driver := driver) (g := (SourceBudget.input k p)) (i := two i) (j := pt w b) (.conjLeft (Control.recover ok)) tick fuel fit
  have same := (Control.unchanged (k := k) (driver := driver) (g := (SourceBudget.input k p)) (i := two i) (j := pt w b) tick fuel fit).eqTrans grade
  have joined := Proof.conjLeft (Proof.conjRight state)
  have call := Proof.conjLeft (Proof.conjLeft joined)
  let q := ChoiceBatch.pasteData (header (SourceBudget.input k p)).budget (markDot t₁) (Annotation.origin t₁) l₁ A₁ B₁ c₁ C₁ D₁
  let q' := ChoiceBatch.pasteData (header (SourceBudget.input k p)).budget (markDot T) (Annotation.origin T) L I J E P Q
  have address := readService f old inner outer q q' A B c C D
  exact OrdinaryCall.fire (RoofStep.keep call draw) (RoofStep.passes ok draw)
    (.conjLeft (.conjRight draw)) (cmd.eqTrans address.symmEq)
    (replaceBound same.symmEq (.refl _) (withinPrev (withinSelf (required f))))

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
