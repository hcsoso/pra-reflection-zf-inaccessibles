import TimeTravelZF.BoundaryRegionCheck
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

namespace Region
open Travel.Agreement.ProofTree.Depth

open Inputs.Archive Inputs.Archive.Links


def advance (d t : Term n) (old : Proof Δ (valid k b (Grid.stages d g t))) :
    Proof Δ (valid k b (Grid.stages d g (.unary .succ t))) := by
  refine build ?_
  intro A i j hit
  have prev := PRA.under A old
  refine casesOf (Ledger.Floyd.expand hit) ?_ ?_
  · exact read (PRA.under _ prev) assumeEq
  · have edges := branchAssumption (Δ := A :: Δ)
      (Formula.conj (Ledger.Floyd.link (Grid.stages d g t) i t) (Ledger.Floyd.link (Grid.stages d g t) t j))
    exact compose (read (PRA.under _ prev) (.conjLeft edges)) (read (PRA.under _ prev) (.conjRight edges))

def stages (d t : Term n) (old : Proof Δ (valid k b g)) :
    Proof Δ (valid k b (Grid.stages d g t)) := by
  let A := valid k (rise b) (Grid.stages (rise d) (rise g) (.var 0))
  have law : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,valid,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact change (Grid.start _ _) old
    · simp only [A,valid,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance _ _ assumeEq)
  simpa only [A,valid,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim t law


end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
