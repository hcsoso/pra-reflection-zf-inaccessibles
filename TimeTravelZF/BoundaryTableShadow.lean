import TimeTravelZF.BoundaryTableExitFuel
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

/-- A controller receives the clock, the pair of current registers and
queue, and the original input. The two programs see the same pre-state. -/
def seedPair (k : Nat) (init : Program 1) :=
  Program.pairCode.apply₂ (Generate.beginCode k) init

def queuePart : Program 3 := Program.rightCode.apply₁ (.proj 1)
def regPart : Program 3 := Program.leftCode.apply₁ (.proj 1)

def action (rest : Program 3) : Program 3 :=
  Program.ifZero.apply₃ (Program.leftCode.apply₁ queuePart)
    (Program.leftCode.apply₁ (Program.rightCode.apply₁ queuePart)) rest

def tailOrPlan (plan : Program 3) : Program 3 :=
  Program.ifZero.apply₃ (Program.leftCode.apply₁ queuePart)
    (Program.rightCode.apply₁ (Program.rightCode.apply₁ queuePart)) plan

def physical (k : Nat) (rest : Program 3) : Program 3 :=
  (Generate.updateCode k).apply₃ (Program.leftCode.apply₁ (.proj 2)) regPart
    ((Command.expandCode k).apply₂ regPart (action rest))

def transition (k : Nat) (plan rest : Program 3) :=
  Program.pairCode.apply₂ (physical k rest) (tailOrPlan plan)

def simulate (k : Nat) (init : Program 1) (plan rest : Program 3) :=
  Program.recNat (seedPair k init) (transition k plan rest)

def stateAt (k : Nat) (init : Program 1) (plan rest : Program 3) (g i : Term n) :=
  Term.binary (simulate k init plan rest) i g

/-- The callback can reconstruct the pre-state without calling the driver. -/
def callback (k : Nat) (init : Program 1) (plan rest handler : Program 3) :=
  handler.apply₃ (.proj 0 : Program 3) ((simulate k init plan rest).apply₂ (.proj 0) (.proj 2)) (.proj 2)

def driverFor (k : Nat) (init : Program 1) (plan rest : Program 3) :=
  Queue.driverCode init (callback k init plan rest plan) (callback k init plan rest rest)

def pending (k : Nat) (init : Program 1) (plan rest : Program 3) (g i : Term n) :=
  Queue.event init (callback k init plan rest plan) g i

def machine (k : Nat) (init : Program 1) (plan rest : Program 3) (g i : Term n) :=
  regs k (driverFor k init plan rest) g i

def matching (k : Nat) (init : Program 1) (plan rest : Program 3) (g i : Term n) :=
  Formula.eq (stateAt k init plan rest g i)
    (pair (machine k init plan rest g i) (pending k init plan rest g i))

def start (k : Nat) (init : Program 1) (plan rest : Program 3) (g : Term n) :
    Proof Δ (matching k init plan rest g .zero) := by
  let args : Fin 1 → Term n := Fin.cases g Fin.elim0
  have reg := recBase (Δ := Δ) g (Generate.beginCode k)
    (Generate.stepCode k (compile k (driverFor k init plan rest)))
  have queue := Queue.initial (Δ := Δ) init (callback k init plan rest plan) g
  exact (recBase g _ _).eqTrans
    (binaryComp .pairCode (Generate.beginCode k) init args reg.symmEq queue.symmEq)

def callbackEq (handler : Program 3) (v : Term n)
    (e : Proof Δ (.eq (stateAt k init plan rest g i) x)) :
    Proof Δ (.eq (.ternary (callback k init plan rest handler) i v g) (.ternary handler i x g)) := by
  let ys := triple i v g
  exact ternaryComp handler (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    ((binaryComp (simulate k init plan rest) (.proj 0) (.proj 2) ys
      (.equation (.proj 0 ys)) (.equation (.proj 2 ys))).eqTrans e) (.equation (.proj 2 ys))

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
