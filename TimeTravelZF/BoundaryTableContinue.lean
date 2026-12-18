import TimeTravelZF.BoundaryTableHandler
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

namespace Feedback
variable {init : Program 1} {plan rest : Program 3}

/-- At tag one the command is supplied by the entry program. At tag
two it uses the environment recovered from the completed service. -/
def issue (k : Nat) (entry advance : Program 3) : Program 3 :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (Program.leftCode.apply₁ queuePart)) entry
    ((handle k advance).apply₃ (Program.pairCode.apply₂ (.proj 0) regPart) (.proj 1) (.proj 2))

def issueEntry (k : Nat) (entry advance : Program 3) (i v t x z g : Term n) :
    let s := pair v (request t x z)
    Proof Δ (.eq (.ternary (issue k entry advance) i s g) (.ternary entry i s g)) := by
  let ys := triple i (pair v (request t x z)) g
  have q := queueEq (Δ := Δ) (v := v) (y := request t x z) i g (.refl _)
  have tag := (unaryComp .pred _ ys (unaryComp .leftCode queuePart ys q)).eqTrans
    ((mapOne .pred (pairFields.left _ _)).eqTrans (predSucc _))
  unfold issue
  exact (ternaryComp .ifZero _ entry _ ys tag (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def issueExit (k : Nat) (entry advance : Program 3) (i v w z g : Term n) :
    Proof Δ (.eq (.ternary (issue k entry advance) i (pair v (continuationAt w z)) g)
      (.ternary advance (pair i v) (pair v (extendAt k v w z)) g)) := by
  let ys := triple i (pair v (continuationAt w z)) g
  have q := queueEq (Δ := Δ) (v := v) (y := continuationAt w z) i g (.refl _)
  have tag := (unaryComp .pred _ ys (unaryComp .leftCode queuePart ys q)).eqTrans
    ((mapOne .pred (pairFields.left _ _)).eqTrans (predSucc _))
  have reg := regEq (Δ := Δ) (v := v) (y := continuationAt w z) i g (.refl _)
  have out := ternaryComp (handle k advance) _ (.proj 1) (.proj 2) ys
    (binaryComp .pairCode (.proj 0) regPart ys (.equation (.proj 0 ys)) reg)
    (.equation (.proj 1 ys)) (.equation (.proj 2 ys))
  exact (ternaryComp .ifZero _ entry _ ys tag (.refl _) out).eqTrans
    ((succBranch _ _ _).eqTrans (handleEq _ _ _ _ _ _ _ _))

end Feedback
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
