import TimeTravelZF.BoundaryTableSimProof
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

/-- A positive tag selects the controller for this move. -/
def control (tag₀ payload : Term n) := pair (.unary .succ tag₀) payload

def runOutside (h : Proof Δ (.eq (pending k init plan rest g i) (control x y))) :
    Proof Δ (.eq (inputAt k (driverFor k init plan rest) g i)
      (.ternary rest i (pair (machine k init plan rest g i) (control x y)) g)) := by
  have eq := (synchronized (Δ := Δ) k init plan rest g i).eqTrans
    (mapTwo .pairCode (.refl _) h)
  exact (Queue.outside _ (callback k init plan rest rest) h).eqTrans (callbackEq rest _ eq)

def resumeOutside (h : Proof Δ (.eq (pending k init plan rest g i) (control x y))) :
    Proof Δ (.eq (pending k init plan rest g (.unary .succ i))
      (.ternary plan i (stateAt k init plan rest g i) g)) :=
  (Queue.resume h).eqTrans (callbackEq plan _ (.refl _))

/-- The decision procedure sees the registers after the command and
the queue before it. The first input pairs the clock with the old registers. This also works for a command that restores a page. -/
def afterCode (k : Nat) (rest decide : Program 3) : Program 3 :=
  decide.apply₃ (Program.pairCode.apply₂ (.proj 0) regPart) (Program.pairCode.apply₂ (physical k rest) queuePart) (.proj 2)

variable {decide : Program 3}

def post (h : Proof Δ (.eq (pending k init (afterCode k rest decide) rest g i) (control x y))) :
    let plan := afterCode k rest decide
    Proof Δ (.eq (pending k init plan rest g (.unary .succ i))
      (.ternary decide (pair i (machine k init plan rest g i)) (pair (machine k init plan rest g (.unary .succ i)) (control x y)) g)) := by
  let plan := afterCode k rest decide
  let ys := triple i (stateAt k init plan rest g i) g
  have eq := synchronized (Δ := Δ) k init plan rest g i
  have state := binaryComp .pairCode (physical k rest) queuePart ys
    (physicalEq eq) ((queueEq i g eq).eqTrans h)
  exact (resumeOutside h).eqTrans
    (ternaryComp decide _ _ (.proj 2) ys
      (binaryComp .pairCode (.proj 0) regPart ys (.equation (.proj 0 ys)) (regEq i g eq)) state (.equation (.proj 2 ys)))

def postInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    let plan := afterCode k rest decide
    let tag₀ := control (n := 4) (.var 1) (.var 0)
    Proof (n := 0) [] (.all (.all (.all (.all
      (.imp (.eq (pending k init plan rest (.var 3) (.var 2)) tag₀)
        (.conj (.eq (inputAt k (driverFor k init plan rest) (.var 3) (.var 2))
          (.ternary rest (.var 2) (pair (machine k init plan rest (.var 3) (.var 2)) tag₀) (.var 3)))
          (.eq (pending k init plan rest (.var 3) (.unary .succ (.var 2)))
            (.ternary decide (pair (.var 2) (machine k init plan rest (.var 3) (.var 2))) (pair (machine k init plan rest (.var 3) (.unary .succ (.var 2))) tag₀)
              (.var 3))))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  exact .conjIntro (runOutside assumeEq) (post assumeEq)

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
