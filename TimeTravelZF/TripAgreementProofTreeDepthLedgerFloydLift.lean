import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydAction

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
namespace Ledger
variable {labels next flag mark : Term n}

namespace Floyd

namespace Action

def stepAt (old : Proof Δ (valid d g (Grid.stages d h k))) (pivot : Proof Δ (validAt d k))
    (l : Proof Δ (validAt d a)) (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c))
    (eq : Proof Δ (link g a b)) :
    let z := Grid.stages d h (.unary .succ k)
    Proof Δ (.conj (.imp (link z b c) (link z a c)) (.imp (link z c a) (link z c b))) := by
  let y := Grid.stages d h k
  let z := Grid.stages d h (.unary .succ k)
  have outer := Proof.impElim (read old l m r) eq
  have inner := Proof.impElim (read old l m pivot) eq
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · let A := link z b c
    have hit := branchAssumption (Δ := Δ) A
    refine casesOf (expand hit) ?_ ?_
    · exact carry (PRA.under _ (PRA.under A l)) (PRA.under _ (PRA.under A r))
        (.impElim (PRA.under _ (PRA.under A (.conjLeft outer))) assumeEq)
    · have pairHit := branchAssumption (Δ := A :: Δ) (Formula.conj (link y b k) (link y k c))
      exact bridge (PRA.under _ (PRA.under A l)) (PRA.under _ (PRA.under A r))
        (.impElim (PRA.under _ (PRA.under A (.conjLeft inner))) (.conjLeft pairHit)) (.conjRight pairHit)
  · let A := link z c a
    have hit := branchAssumption (Δ := Δ) A
    refine casesOf (expand hit) ?_ ?_
    · exact carry (PRA.under _ (PRA.under A r)) (PRA.under _ (PRA.under A m))
        (.impElim (PRA.under _ (PRA.under A (.conjRight outer))) assumeEq)
    · have pairHit := branchAssumption (Δ := A :: Δ) (Formula.conj (link y c k) (link y k a))
      exact bridge (PRA.under _ (PRA.under A r)) (PRA.under _ (PRA.under A m))
        (.conjLeft pairHit) (.impElim (PRA.under _ (PRA.under A (.conjRight inner))) (.conjRight pairHit))

def claim (d g h k : Term n) := Formula.imp (Internal.lower d k) (valid d g (Grid.stages d h k))

def advance (prev : Proof Δ (claim d g h k)) : Proof Δ (claim d g h (.unary .succ k)) := by
  have pivot := branchAssumption (Δ := Δ) (validAt d k)
  have old := Proof.impElim (PRA.under _ prev) (withinPrev pivot)
  refine .impIntro (build ?_)
  intro P Q R a b c l m r
  have earlier := PRA.under R (PRA.under Q (PRA.under P old))
  have bound := PRA.under R (PRA.under Q (PRA.under P pivot))
  exact .impIntro (stepAt (PRA.under _ earlier) (PRA.under _ bound)
    (PRA.under _ l) (PRA.under _ m) (PRA.under _ r) assumeEq)

def close (old : Proof Δ (valid d g h)) :
    Proof Δ (valid d g (.binary Diagram.closeEdges d h)) := by
  let A := claim (rise d) (rise g) (rise h) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,claim,valid,Internal.lower,Inputs.passes,Inputs.bad,Grid.stages,pair,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (PRA.under _ (change (Grid.start _ _) old))
    · simp only [A,claim,valid,Internal.lower,Inputs.passes,Inputs.bad,Grid.stages,pair,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (branchAssumption _))
  have endAt : Proof Δ (claim d g h d) := by
    simpa only [A,claim,valid,Internal.lower,Inputs.passes,Inputs.bad,Grid.stages,pair,
      Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      using Proof.allElim d law
  exact change (Grid.closeEq d h) (.impElim endAt (withinSelf d))

end Action

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
