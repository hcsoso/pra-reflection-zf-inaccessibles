import TimeTravelZF.BoundarySupplyHigherStream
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

def mode (x : Term n) :=
  let data := snd x
  let frame := fst data
  let slot := fst (snd data)
  let certs := fst (snd (snd data))
  pair (fst x) (.ternary .ifZero (fst x) (pt frame slot) (Env.get certs .zero))

def modeCode : Program 1 := Inputs.Test.term (mode (.var 0))

def modeEq (x : Term n) : Proof Δ (.eq (.unary modeCode x) (mode x)) := by
  have eq := Inputs.Test.termEq (Δ := Δ) (Fin.cases x Fin.elim0) (mode (.var 0))
  simp only [mode,pair,fst,snd,pt,Env.get,Env.obj,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst_zero,Term.subst] at eq
  exact eq

def readFields (tag w j cs a : Term n) :
    Proof Δ (.eq (mode (pair tag (payload w j cs a)))
      (pair tag (.ternary .ifZero tag (pt w j) (Env.get cs .zero)))) := by
  have code : Proof Δ (.eq (fst (pair tag (payload w j cs a))) tag) := pairFields.left _ _
  have data : Proof Δ (.eq (snd (pair tag (payload w j cs a))) (payload w j cs a)) := pairFields.right _ _
  have frame := leftField data
  have slot := leftField (rightField data)
  have certs := leftField (rightField (rightField data))
  exact mapTwo .pairCode code (mapThree .ifZero code
    (mapTwo getDefault (mapOne .leftCode (mapOne bindings frame)) slot)
    (mapTwo getDefault certs (.refl _)))

def reader (init : Program 1) (step : Program 3) :=
  modeCode.apply₁ ((stream init step).apply₂ (.proj 0 : Program 3) (.proj 2))

def read (v : Term n) (eq : Proof Δ (.eq (event init step g i) x)) :
    Proof Δ (.eq (.ternary (reader init step) i v g) (mode x)) := by
  let ys := triple i v g
  have cur := binaryComp (Δ := Δ) (stream init step) (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))
  exact (unaryComp modeCode _ ys (cur.eqTrans eq)).eqTrans (modeEq _)

def drawMode (v : Term n) (h : Proof Δ (.eq (event init step g i) (scanning w j cs a))) :
    Proof Δ (.eq (.ternary (reader init step) i v g) (pair .zero (pt w j))) :=
  (read v h).eqTrans ((readFields .zero w j cs a).eqTrans
    (mapTwo .pairCode (.refl _) (zeroBranch _ _)))

def tripMode (v : Term n) (h : Proof Δ (.eq (event init step g i) (scanning w j cs a))) :
    Proof Δ (.eq (.ternary (reader init step) (.unary .succ i) v g) (pair .one (Env.get cs .zero))) :=
  (read v (retain h)).eqTrans ((readFields .one w j cs a).eqTrans
    (mapTwo .pairCode (.refl _) (succBranch _ _ _)))

def ordinaryMode (v : Term n)
    (h : Proof Δ (.eq (event init step g i) (pair (.unary .succ (.unary .succ x)) y))) :
    Proof Δ (.eq (fst (.ternary (reader init step) i v g)) (.unary .succ (.unary .succ x))) :=
  (mapOne .leftCode (read v h)).eqTrans ((pairFields.left _ _).eqTrans (pairFields.left _ _))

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
