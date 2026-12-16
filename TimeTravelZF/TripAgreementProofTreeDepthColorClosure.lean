import TimeTravelZF.TripAgreementProofTreeDepthColorGlue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Color
open Ledger (related)

/-- The intermediate vertices need not be enumerated externally.
Induct over the actual number of closure stages in PRA. -/
def stages (d k : Term n) (old : Proof Δ (valid s g)) :
    Proof Δ (valid s (Grid.stages d g k)) := by
  let A := valid (rise s) (Grid.stages (rise d) (rise g) (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,valid,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact change (Grid.start _ _) old
    · simp only [A,valid,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (change (Grid.advance _ _ _) (advance _ assumeEq))
  simpa only [A,valid,Entries.allAt,Inputs.passes,Inputs.bad,size,Grid.stages,pair,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k h

def saturate (down : Term n) (old : Proof Δ (valid s g)) :
    Proof Δ (valid s (fst (sat (count s) g down))) :=
  change ((satEq _ _ _).eqTrans (closeEq _ _)) (stages _ _ (initial old))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
