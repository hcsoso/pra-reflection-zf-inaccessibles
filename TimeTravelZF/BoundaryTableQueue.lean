import TimeTravelZF.BoundaryTableOffsets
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

namespace Queue
variable {init : Program 1} {step rest : Program 3}

def cons (cmd tail : Term n) := pair .zero (pair cmd tail)

def advanceCode (step : Program 3) : Program 3 :=
  Program.ifZero.apply₃ (Program.leftCode.apply₁ (.proj 1))
    (Program.rightCode.apply₁ (Program.rightCode.apply₁ (.proj 1))) step

def stream (init : Program 1) (step : Program 3) := Program.recNat init (advanceCode step)
def event (init : Program 1) (step : Program 3) (g i : Term n) := Term.binary (stream init step) i g

def initial (init : Program 1) (step : Program 3) (g : Term n) :
    Proof Δ (.eq (event init step g .zero) (.unary init g)) := recBase g _ _

def advance (init : Program 1) (step : Program 3) (g i : Term n) :
    let v := event init step g i
    Proof Δ (.eq (event init step g (.unary .succ i))
      (.ternary .ifZero (fst v) (snd (snd v)) (.ternary step i v g))) := by
  let ys := triple i (event init step g i) g
  exact (recStep i g init (advanceCode step)).eqTrans
    (ternaryComp .ifZero _ _ step ys
      (unaryComp .leftCode (.proj 1) ys (.equation (.proj 1 ys)))
      (unaryComp .rightCode _ ys (unaryComp .rightCode (.proj 1) ys (.equation (.proj 1 ys))))
      (.refl _))

def pop (h : Proof Δ (.eq (event init step g i) (cons x y))) :
    Proof Δ (.eq (event init step g (.unary .succ i)) y) :=
  (advance init step g i).eqTrans ((mapThree .ifZero (leftField h)
    (rightField (rightField h)) (.refl _)).eqTrans (zeroBranch _ _))

def resume (h : Proof Δ (.eq (event init step g i) (pair (.unary .succ x) y))) :
    Proof Δ (.eq (event init step g (.unary .succ i)) (.ternary step i (pair (.unary .succ x) y) g)) :=
  (advance init step g i).eqTrans ((mapThree .ifZero (leftField h)
    (.refl _) (mapThree step (.refl _) h (.refl _))).eqTrans (succBranch _ _ _))

def driverCode (init : Program 1) (step rest : Program 3) : Program 3 :=
  let state := (stream init step).apply₂ (.proj 0 : Program 3) (.proj 2)
  Program.ifZero.apply₃ (Program.leftCode.apply₁ state)
    (Program.leftCode.apply₁ (Program.rightCode.apply₁ state)) rest

def read (v : Term n) (rest : Program 3) (h : Proof Δ (.eq (event init step g i) x)) :
    Proof Δ (.eq (.ternary (driverCode init step rest) i v g)
      (.ternary .ifZero (fst x) (fst (snd x)) (.ternary rest i v g))) := by
  let ys := triple i v g
  have ev := (binaryComp (Δ := Δ) (stream init step) (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))).eqTrans h
  exact ternaryComp .ifZero _ _ rest ys (unaryComp .leftCode _ ys ev)
    (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys ev)) (.refl _)

def emit (k : Nat) (rest : Program 3) (h : Proof Δ (.eq (event init step g i) (cons x y))) :
    Proof Δ (.eq (inputAt k (driverCode init step rest) g i) x) :=
  (read _ rest h).eqTrans ((mapThree .ifZero (pairFields.left _ _)
    (leftField (pairFields.right _ _)) (.refl _)).eqTrans (zeroBranch _ _))

def outside (v : Term n) (rest : Program 3)
    (h : Proof Δ (.eq (event init step g i) (pair (.unary .succ x) y))) :
    Proof Δ (.eq (.ternary (driverCode init step rest) i v g) (.ternary rest i v g)) :=
  (read _ rest h).eqTrans ((mapThree .ifZero (pairFields.left _ _) (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _))
end Queue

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
