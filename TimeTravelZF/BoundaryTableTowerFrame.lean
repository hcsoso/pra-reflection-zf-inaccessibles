import TimeTravelZF.BoundaryTableTowerUse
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

/-- Reading the nested witnesses in order puts k-j at slot zero. -/
def stackAt (k : Nat) : Nat → Term n
  | 0 => Positive.FirstCut.environment k
  | j+1 => Env.extended false (stackAt k j) (.numeral (k-(j+1)))

def stackName (k j : Nat) :
    Proof Δ (names (k+1) (stackAt k j) .zero (.numeral (k-j))) := by
  cases j with
  | zero => exact root k
  | succ j => exact openBoundary (stackAt k j) (by omega)

def stackLive (k j : Nat) (b : Term n) :
    Proof Δ (Env.live (width (k+1) b) (Env.obj (stackAt k j))) := by
  induction j with
  | zero => exact Positive.FirstCut.inFrame k b
  | succ j ih =>
    exact Env.objectLive ih (Permanent.within b (i := .numeral (k-(j+1)))
      (Raise.numeralLe (k-(j+1)+1) (k+1) (by omega)))

def lengthStep (w x : Term n) :
    Proof Δ (.eq (size (Env.obj (Env.extended false w x))) (.unary .succ (size (Env.obj w)))) :=
  (mapOne Lists.size (Proof.conjLeft (Env.extendEq false w x))).eqTrans (sizeCons _ _)

def stackLength (k j : Nat) :
    Proof Δ (.eq (size (Env.obj (stackAt k j))) (.numeral (j+1))) := by
  induction j with
  | zero =>
    exact (lengthStep Reindex.emptyFrame (.numeral k)).eqTrans
      (mapOne .succ ((mapOne Lists.size Ledger.emptyObjects).eqTrans sizeNil))
  | succ j ih =>
    exact (lengthStep (stackAt k j) (.numeral (k-(j+1)))).eqTrans (mapOne .succ ih)

def towerReceiver (k j : Nat) (x y : Term n) :=
  Env.extended false (Env.extended false (stackAt k j) x) y

def receiverLength (k j : Nat) (x y : Term n) :
    Proof Δ (.eq (size (Env.obj (towerReceiver k j x y))) (.numeral (j+3))) :=
  (lengthStep _ y).eqTrans (mapOne .succ
    ((lengthStep _ x).eqTrans (mapOne .succ (stackLength k j))))

def receiverLive (j : Nat)
    (hx : Proof Δ (Internal.lower (width (k+1) b) (.unary .succ x)))
    (hy : Proof Δ (Internal.lower (width (k+1) b) (.unary .succ y))) :
    Proof Δ (Env.live (width (k+1) b) (Env.obj (towerReceiver k j x y))) :=
  Env.objectLive (Env.objectLive (stackLive k j b) hx) hy

def receiverName (k j : Nat) (x y : Term n) :
    Proof Δ (names (k+1) (towerReceiver k j x y) (.numeral 2) (.numeral (k-j))) :=
  extend y (extend x (stackName k j))

def receiverInPRA (k j : Nat) : Proof (n := 0) []
    (.all (.all (.conj (names (k+1) (towerReceiver k j (.var 1) (.var 0)) (.numeral 2) (.numeral (k-j)))
      (.eq (size (Env.obj (towerReceiver k j (.var 1) (.var 0)))) (.numeral (j+3)))))) :=
  .allIntro (.allIntro (.conjIntro (receiverName _ _ _ _) (receiverLength _ _ _ _)))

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
