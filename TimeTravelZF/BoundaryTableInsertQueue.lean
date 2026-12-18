import TimeTravelZF.BoundaryTableInsertSite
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

/-- Begin the second cut as soon as the first pair has been drawn. -/
def nextCut (z : Term n) :=
  Queue.cons (askDraw (Permanent.roof .zero)) (Queue.cons (askPair .zero) z)

def cutCode : Program 1 := Inputs.Test.term (nextCut (.var 0))

def cutCodeEq (z : Term n) :
    Proof Δ (.eq (.unary cutCode z) (nextCut z)) := by
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have eq := Inputs.Test.termEq (Δ := Δ) ys (nextCut (.var 0))
  simp only [nextCut,Queue.cons,askDraw,Permanent.roof,Source.cell,askPair,Command.ticket,
    pair,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst,ys,Fin.cases_zero] at eq
  exact eq

def insertPlan (tail : Program 3) := cutCode.apply₁ tail

def insertPlanEq (tail : Program 3) (a v g : Term n) :
    Proof Δ (.eq (.ternary (insertPlan tail) a v g) (nextCut (.ternary tail a v g))) :=
  (unaryComp cutCode tail (triple a v g) (.refl _)).eqTrans (cutCodeEq _)

variable {init : Program 1} {entry tail : Program 3}

def insertCommands
    (start : Proof Δ (.eq (screenQueue k init entry (insertPlan tail) g i)
      (.ternary (insertPlan tail) a v g))) :
    let driver := screenDriver k init entry (insertPlan tail)
    Proof Δ (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
      (.conj (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
        (.eq (screenQueue k init entry (insertPlan tail) g (two i)) (.ternary tail a v g)))) := by
  let rest := issue k entry Ordinary.tick
  let fallback := handle k (pairPlan (insertPlan tail))
  let out := callback k init (program k rest fallback) rest rest
  have one := start.eqTrans (insertPlanEq tail a v g)
  have second := Queue.pop one
  exact .conjIntro (Queue.emit k out one)
    (.conjIntro (Queue.emit k out second) (Queue.pop second))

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
