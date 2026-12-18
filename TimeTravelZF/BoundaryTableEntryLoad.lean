import TimeTravelZF.BoundaryTableTrigger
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

def program (k : Nat) (rest fallback : Program 3) := afterCode k rest (choose k fallback)

def active (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  driverFor k init (program k rest fallback) rest

def cursor (k : Nat) (init : Program 1) (rest fallback : Program 3) (g i : Term n) :=
  pending k init (program k rest fallback) rest g i

def startLoad (h : Proof Δ (.eq (cursor k init rest fallback g i) (request t x z))) :
    let driver := active k init rest fallback
    let next := Term.unary .succ i
    Proof Δ (.eq (cursor k init rest fallback g next)
      (.ternary (Queue.loadCode k) t (width k (here k driver g next).board) (pair x z))) :=
  (post (decide := choose k fallback) h).eqTrans (chooseEq _ _ _ _ _ _ _ _)

def other (h : Proof Δ (.eq (cursor k init rest fallback g i) (control (.unary .succ a) y))) :
    let driver := active k init rest fallback
    let next := Term.unary .succ i
    Proof Δ (.eq (cursor k init rest fallback g next)
      (.ternary fallback (pair i (regs k driver g i)) (pair (regs k driver g next) (control (.unary .succ a) y)) g)) :=
  (post (decide := choose k fallback) h).eqTrans (fallbackEq _ _ _ _ _ _ _)

def startLoadInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    let driver := active k init rest fallback
    let next := Term.unary (n := 5) .succ (.var 3)
    Proof (n := 0) [] (.all (.all (.all (.all (.all
      (.imp (.eq (cursor k init rest fallback (.var 4) (.var 3)) (request (.var 2) (.var 1) (.var 0)))
        (.eq (cursor k init rest fallback (.var 4) next)
          (.ternary (Queue.loadCode k) (.var 2) (width k (here k driver (.var 4) next).board)
            (pair (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (startLoad assumeEq)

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
