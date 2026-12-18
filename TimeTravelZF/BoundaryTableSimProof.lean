import TimeTravelZF.BoundaryTableSimStep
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

def physicalEq (e : Proof Δ (matching k init plan rest g i)) :
    Proof Δ (.eq (.ternary (physical k rest) i (stateAt k init plan rest g i) g)
      (machine k init plan rest g (.unary .succ i))) := by
  let driver := driverFor k init plan rest
  let ys := triple i (stateAt k init plan rest g i) g
  have reg := regEq i g e
  have choice := binaryComp (Command.expandCode k) regPart (action rest) ys reg (issued e)
  let actual := triple i (machine k init plan rest g i) g
  have expanded := binaryComp (Δ := Δ) (Command.expandCode k) (.proj 1) driver actual
    (.equation (.proj 1 actual)) (.refl _)
  exact (ternaryComp (Generate.updateCode k) _ regPart _ ys
    (unaryComp .leftCode (.proj 2) ys (.equation (.proj 2 ys))) reg
    (choice.eqTrans expanded.symmEq)).eqTrans (Generate.nextEq k (compile k driver) g i).symmEq

def step (e : Proof Δ (matching k init plan rest g i)) :
    Proof Δ (matching k init plan rest g (.unary .succ i)) :=
  (recStep i g (seedPair k init) (transition k plan rest)).eqTrans
    (binaryComp .pairCode (physical k rest) (tailOrPlan plan)
      (triple i (stateAt k init plan rest g i) g) (physicalEq e) (planned e))

theorem matchingSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (plan rest : Program 3) (g i : Term n) :
    (matching k init plan rest g i).subst σ =
      matching k init plan rest (g.subst σ) (i.subst σ) := by
  simp only [matching,stateAt,machine,regs,Generate.word,pending,Queue.event,pair,
    Formula.subst,Term.subst_binary]

def synchronized (k : Nat) (init : Program 1) (plan rest : Program 3) (g i : Term n) :
    Proof Δ (matching k init plan rest g i) := by
  let claim := matching k init plan rest (rise g) (.var 0)
  have all : Proof Δ (.all claim) := by
    refine .induction claim (.eq _ _) ?_ ?_
    · simp only [claim,Formula.instantiate,matchingSubst,dropRise,Term.subst,Fin.cases_zero]
      exact start k init plan rest g
    · simp only [claim,atSuccessor,matchingSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [claim,Formula.instantiate,matchingSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def synchronizedInPRA (k : Nat) (init : Program 1) (plan rest : Program 3) :
    Proof (n := 0) [] (.all (.all (matching k init plan rest (.var 1) (.var 0)))) :=
  .allIntro (.allIntro (synchronized _ _ _ _ _ _))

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
