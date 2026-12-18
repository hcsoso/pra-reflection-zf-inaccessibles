import TimeTravelZF.BoundaryTableReopenLaw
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

def readPhysical (tree : Proof Δ (Parametric.valid ByTable.testAt N table s log y f x c))
    (guard : Proof Δ (Ledger.Physical.ok s c)) :
    Proof Δ (Ledger.Physical.check s y f (Ledger.Physical.value s (TreeScan.lhs c))
      (Ledger.Physical.value s (TreeScan.rhs c))) := by
  have e := (mapTwo (paramCourse Ledger.Physical.step) (Proof.conjLeft tree).symmEq (.refl s)).eqTrans guard
  rw [← Ledger.Physical.inst]
  exact (Test.correct _ Ledger.Physical.free).take
    ((Ledger.Physical.equation _ _ _ _ _ _ _).symmEq.eqTrans e)

def lookupOrder (old : Proof Δ (checks N table s log w ctx xs cs))
    (good : Proof Δ (Ledger.Physical.aligned s ctx xs cs))
    (hit : Proof Δ (mem ctx (joinCode 2 a b))) :
    Proof Δ (boundedEdge s (pt w a) (pt w b)) := by
  have data := Parametric.Checked.take (op := ByTable.testAt)
    (Proof.conjRight (Proof.conjRight (Inputs.select old hit)))
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := readPhysical (Proof.conjLeft data) (Ledger.Physical.select good hit)
  have entry := Ledger.Physical.reindex (mapTwo getDefault eq (ProofTree.leftField 2 _ _))
    (mapTwo getDefault eq (ProofTree.rightField 2 _ _)) (Proof.conjLeft root)
  exact .impElim (.conjRight (.conjRight entry)) (headEq _ _)

def reuse (old : Proof Δ (checks N table s log w ctx xs cs))
    (good : Proof Δ (Ledger.Physical.aligned s ctx xs cs))
    (hit : Proof Δ (mem ctx f)) :
    let new := TreeScan.push f ctx
    let values := TreeScan.push (Inputs.pick ctx xs f) xs
    let trees := TreeScan.push (Inputs.pick ctx cs f) cs
    Proof Δ (.conj (checks N table s log w new values trees)
      (Ledger.Physical.aligned s new values trees)) :=
  .conjIntro (Inputs.extend old (.conjRight (.conjRight (Inputs.select old hit))))
    (Ledger.Physical.add good (Ledger.Physical.select good hit))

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
