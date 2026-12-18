import TimeTravelZF.BoundarySupplyHigherWaitLaw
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

open Travel.Birth (boundedEdge)

namespace Waiting

def sizeTable (L d : Term n) :
    Proof Δ (.eq (size (Prefix.table L d)) (.binary .add (size L) d)) := by
  let A := Formula.eq (size (Prefix.table (rise L) (.var 0))) (.binary .add (size (rise L)) (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,size,Prefix.table,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (Prefix.empty L)).eqTrans (addZero _).symmEq
    · simp only [A,size,Prefix.table,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((mapOne Lists.size (Prefix.append (rise L) (.var 0))).eqTrans
        ((Target.appendSize _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (addSucc _ _).symmEq)))
  simpa only [A,size,Prefix.table,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim d h

def tableExtends (L d : Term n) : Ledger.Extends L (Prefix.table L d) := by
  intro Γ i x old
  let A := Travel.slot (rise L) (rise i) (rise x)
  let B := Travel.slot (Prefix.table (rise L) (.var 0)) (rise i) (rise x)
  have h : Proof Γ (.all (.imp A B)) := by
    refine .induction (.imp A B) (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,B,Travel.slot,Prefix.table,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((mapTwo Lists.lookup (Prefix.empty L) (.refl i)).eqTrans assumeEq)
    · simp only [A,B,Travel.slot,Prefix.table,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      exact (mapTwo Lists.lookup (Prefix.append (rise L) (.var 0)) (.refl (rise i))).eqTrans
        (Travel.Birth.old (Source.cell (Ledger.row (.var 0)) .zero) (.impElim (.logical (.premise (.succ .zero))) assumeEq))
  have r := Proof.allElim d h
  simp only [A,B,Travel.slot,Prefix.table,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at r
  exact .impElim r old

def sizeGrowth (ok : Proof Δ (Inputs.passes (checkCode k policy) j g))
    (le : Proof Δ (Internal.lower j i))
    (pos : Proof Δ (Inputs.inRange (Saved.Pages.pages k policy g i) .zero)) :
    Proof Δ (Internal.lower (size (Saved.Pages.pages k policy g j)) (size (Saved.Pages.pages k policy g i))) := by
  let d := Term.binary .sub (size (Saved.Pages.pages k policy g i)) (.unary .succ .zero)
  have eq := ((succAdd (Δ := Δ) .zero d).eqTrans (mapOne .succ (zeroAdd _))).symmEq.eqTrans pos
  have last : Proof Δ (Inputs.inRange (Saved.Pages.pages k policy g i) d) :=
    replaceBound eq (.refl _) (withinSelf _)
  exact replaceBound (.refl _) eq (Grid.inside (Saved.Pages.keep ok le (Inputs.available last)))

end Waiting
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
