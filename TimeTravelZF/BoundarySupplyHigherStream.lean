import TimeTravelZF.BoundarySupplyHigherPrefix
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

namespace Control
variable {init : Program 1} {step rest : Program 3}

/-- The payload is retained across the draw, including the control data
needed by the continuation. The ordinary transition resumes after the trip. -/
def payload (w j cs a : Term n) := pair w (pair j (pair cs a))
def scanning (w j cs a : Term n) := pair .zero (payload w j cs a)
def returning (w j cs a : Term n) := pair .one (payload w j cs a)

def latch : Program 1 := Inputs.Test.term (pair .one (snd (.var 0)))

def latchEq (x : Term n) :
    Proof Δ (.eq (.unary latch x) (pair .one (snd x))) := by
  have eq := Inputs.Test.termEq (Δ := Δ) (Fin.cases x Fin.elim0) (pair .one (snd (.var 0)))
  simp only [pair,snd,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst] at eq
  exact eq

def change (step : Program 3) :=
  Program.ifZero.apply₃ (Program.leftCode.apply₁ (.proj 1)) (latch.apply₁ (.proj 1)) step

def stream (init : Program 1) (step : Program 3) : Program 2 :=
  Program.recNat init (change step)

def event (init : Program 1) (step : Program 3) (g i : Term n) :=
  Term.binary (stream init step) i g

def initial (init : Program 1) (step : Program 3) (g : Term n) :
    Proof Δ (.eq (event init step g .zero) (.unary init g)) :=
  recBase g _ _

def next (init : Program 1) (step : Program 3) (g i : Term n) :
    let v := event init step g i
    Proof Δ (.eq (event init step g (.unary .succ i))
      (.ternary .ifZero (fst v) (pair .one (snd v)) (.ternary step i v g))) := by
  let ys := triple i (event init step g i) g
  exact (recStep i g init (change step)).eqTrans
    (ternaryComp .ifZero _ _ step ys
      (unaryComp .leftCode (.proj 1) ys (.equation (.proj 1 ys)))
      ((unaryComp latch (.proj 1) ys (.equation (.proj 1 ys))).eqTrans (latchEq _))
      (.refl _))

def retain (h : Proof Δ (.eq (event init step g i) (scanning w j cs a))) :
    Proof Δ (.eq (event init step g (.unary .succ i)) (returning w j cs a)) :=
  (next init step g i).eqTrans ((mapThree .ifZero (leftField h)
    (mapTwo .pairCode (.refl _) (rightField h)) (.refl _)).eqTrans (zeroBranch _ _))

def resume (h : Proof Δ (.eq (event init step g i) (pair (.unary .succ x) y))) :
    Proof Δ (.eq (event init step g (.unary .succ i)) (.ternary step i (pair (.unary .succ x) y) g)) :=
  (next init step g i).eqTrans ((mapThree .ifZero (leftField h) (.refl _)
    (mapThree step (.refl _) h (.refl _))).eqTrans (succBranch _ _ _))

def after (h : Proof Δ (.eq (event init step g i) (scanning w j cs a))) :
    Proof Δ (.eq (event init step g (two i))
      (.ternary step (.unary .succ i) (returning w j cs a) g)) :=
  resume (retain h)

end Control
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
