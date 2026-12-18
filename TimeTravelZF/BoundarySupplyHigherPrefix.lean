import TimeTravelZF.BoundarySupplyHigherLaw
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

def invariant (k : Nat) (policy : Program 3) (g i : Term n) :=
  Formula.imp (current k policy g .zero)
    (.imp (Inputs.passes (checkCode k policy) i g) (current k policy g i))

theorem invariantSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (g i : Term n) :
    (invariant k policy g i).subst σ = invariant k policy (g.subst σ) (i.subst σ) := by
  simp only [invariant,Formula.subst,currentSubst,Inputs.passes,Inputs.bad,
    Term.subst_binary,Term.subst_zero]

def advance (ih : Proof Δ (invariant k policy g i)) :
    Proof Δ (invariant k policy g (.unary .succ i)) := by
  let A := current k policy g .zero
  let B := Inputs.passes (checkCode k policy) (.unary .succ i) g
  have ok : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have prev := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous ok)
  exact .impIntro (.impIntro (nextCurrent prev (readGuard (Inputs.lastTest ok))))

def iterate (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (invariant k policy g i) := by
  let A := invariant k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (currentFree _ _ _ _) (.imp (.eq _ _) (currentFree _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,invariantSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,invariantSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,invariantSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def recover (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i (SourceBudget.input k p))) :
    Proof Δ (.conj (current k (compile k driver) (SourceBudget.input k p) i)
      (identityAt k driver (SourceBudget.input k p) i)) :=
  .conjIntro (.impElim (.impElim (iterate _ _ _ _) (Generate.base _ (Launch.incomingRoot _ _ _))) ok)
    (Identity.checked (Launch.validRoot _ _ _) ok)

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
