import TimeTravelZF.BoundaryTableShadow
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

def queueEq (i g : Term n) (e : Proof Δ (.eq z (pair v y))) :
    Proof Δ (.eq (.ternary queuePart i z g) y) :=
  (unaryComp .rightCode (.proj 1) (triple i z g) (.equation (.proj 1 _))).eqTrans (rightField e)

def regEq (i g : Term n) (e : Proof Δ (.eq z (pair v y))) :
    Proof Δ (.eq (.ternary regPart i z g) v) :=
  (unaryComp .leftCode (.proj 1) (triple i z g) (.equation (.proj 1 _))).eqTrans (leftField e)

def actionEq (rest : Program 3) (i g : Term n) (e : Proof Δ (.eq z (pair v y))) :
    Proof Δ (.eq (.ternary (action rest) i z g)
      (.ternary .ifZero (fst y) (fst (snd y)) (.ternary rest i z g))) := by
  let ys := triple i z g
  have q := queueEq i g e
  exact ternaryComp .ifZero _ _ rest ys (unaryComp .leftCode queuePart ys q)
    (unaryComp .leftCode _ ys (unaryComp .rightCode queuePart ys q)) (.refl _)

def planEq (plan : Program 3) (i g : Term n) (e : Proof Δ (.eq z (pair v y))) :
    Proof Δ (.eq (.ternary (tailOrPlan plan) i z g)
      (.ternary .ifZero (fst y) (snd (snd y)) (.ternary plan i z g))) := by
  let ys := triple i z g
  have q := queueEq i g e
  exact ternaryComp .ifZero _ _ plan ys (unaryComp .leftCode queuePart ys q)
    (unaryComp .rightCode _ ys (unaryComp .rightCode queuePart ys q)) (.refl _)

def issued (e : Proof Δ (matching k init plan rest g i)) :
    Proof Δ (.eq (.ternary (action rest) i (stateAt k init plan rest g i) g)
      (inputAt k (driverFor k init plan rest) g i)) := by
  let v := machine k init plan rest g i
  have actual := Queue.read (Δ := Δ) v (callback k init plan rest rest)
    (init := init) (step := callback k init plan rest plan) (i := i) (g := g) (.refl _)
  have call := callbackEq (Δ := Δ) rest v (k := k) (init := init) (plan := plan)
    (rest := rest) (g := g) (i := i) (.refl _)
  exact (actionEq rest i g e).eqTrans
    ((mapThree .ifZero (.refl _) (.refl _) call.symmEq).eqTrans actual.symmEq)

def planned (e : Proof Δ (matching k init plan rest g i)) :
    Proof Δ (.eq (.ternary (tailOrPlan plan) i (stateAt k init plan rest g i) g)
      (pending k init plan rest g (.unary .succ i))) := by
  have actual := Queue.advance (Δ := Δ) init (callback k init plan rest plan) g i
  have call := callbackEq (Δ := Δ) plan (pending k init plan rest g i)
    (k := k) (init := init) (plan := plan) (rest := rest) (g := g) (i := i) (.refl _)
  exact (planEq plan i g e).eqTrans
    ((mapThree .ifZero (.refl _) (.refl _) call.symmEq).eqTrans actual.symmEq)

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
