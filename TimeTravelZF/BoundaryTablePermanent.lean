import TimeTravelZF.BoundaryTableFixed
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

def names (k : Nat) (w i j : Term n) :=
  Formula.conj (slotBound k j) (.eq (pt w i) j)

def inSlot (old : Proof Δ (names k w i j)) : Proof Δ (slotBound k (pt w i)) :=
  replaceBound (.refl _) (mapOne .succ (Proof.conjRight old).symmEq) (.conjLeft old)

def openBoundary {r : Nat} (w : Term n) (lt : r < k) :
    Proof Δ (names k (Env.extended false w (.numeral r)) .zero (.numeral r)) :=
  .conjIntro (Raise.numeralLe (r+1) k lt)
    ((mapTwo getDefault (Proof.conjLeft (Env.extendEq false _ _)) (.refl .zero)).eqTrans (Env.first _ _))

def root (k : Nat) :
    Proof Δ (names (k+1) (Positive.FirstCut.environment k) .zero (.numeral k)) :=
  openBoundary _ (Nat.lt_succ_self k)

def rebind (env : Proof Δ (Context.equalEnv y w)) (old : Proof Δ (names k w i j)) :
    Proof Δ (names k y i j) :=
  .conjIntro (.conjLeft old) ((mapTwo getDefault (Proof.conjLeft env) (.refl i)).eqTrans (.conjRight old))

def extend (x : Term n) (old : Proof Δ (names k w i j)) :
    Proof Δ (names k (Env.extended false w x) (.unary .succ i) j) := by
  have eq := Proof.conjLeft (Env.extendEq (Δ := Δ) false w x)
  exact .conjIntro (.conjLeft old)
    ((mapTwo getDefault eq (.refl _)).eqTrans ((Env.next _ _ i).eqTrans (.conjRight old)))

def viaCopy (u : Term n) (pos : Proof Δ (Inputs.inRange (Env.obj w) i))
    (old : Proof Δ (names k w i j)) :
    Proof Δ (.eq (Env.get (translated k u (Env.obj w)) i) j) :=
  (throughCopy u pos (inSlot old)).eqTrans (.conjRight old)

def viaRows (ok : Proof Δ (Identity.coherent k b))
    (rows : Proof Δ (Rows.done (snapshot k p b) h m (Env.obj w)))
    (pos : Proof Δ (Inputs.inRange h i))
    (old : Proof Δ (names k w i j)) :
    Proof Δ (.eq (Env.get m i) j) :=
  (throughRows ok rows pos (inSlot old)).eqTrans (.conjRight old)

/-- The two object extensions in fullPower are the challenged set and
its representative. Neither is required to be permanent. -/
def power (old : Proof Δ (names k w .zero j))
    (first : Proof Δ (Context.equalEnv v (Env.extended false w x)))
    (second : Proof Δ (Context.equalEnv y (Env.extended false v z))) :
    Proof Δ (names k y (.numeral 2) j) :=
  rebind second (extend z (rebind first (extend x old)))

def powerInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all
      (.imp (names k (.var 5) .zero (.var 4))
        (.imp (Context.equalEnv (.var 3) (Env.extended false (.var 5) (.var 2)))
          (.imp (Context.equalEnv (.var 1) (Env.extended false (.var 3) (.var 0)))
            (slotBound k (pt (.var 1) (.numeral 2)))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact inSlot (power (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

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
