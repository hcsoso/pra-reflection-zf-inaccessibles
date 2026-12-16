import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydSplice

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

def splice (old : Proof Δ (valid d (Grid.stages d g k) k)) (pivot : Proof Δ (validAt d k))
    (l : Proof Δ (validAt d a)) (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c))
    (lt : Proof Δ (validAt (.unary .succ k) b))
    (x : Proof Δ (link (Grid.stages d g (.unary .succ k)) a b))
    (y : Proof Δ (link (Grid.stages d g (.unary .succ k)) b c)) :
    Proof Δ (link (Grid.stages d g (.unary .succ k)) a c) := by
  refine casesOf (Internal.compare b k) ?_ ?_
  · have le := replaceBound (predSucc _) (.refl _) (Birth.predLower lt)
    have e := PairRange.antisymm (PRA.under (Internal.lower b k) le) assumeEq
    have left := (mapTwo Lists.member (Proof.refl _) (mapTwo .pairCode (.refl _) e)).eqTrans (PRA.under _ x)
    have right := (mapTwo Lists.member (Proof.refl _) (mapTwo .pairCode e (.refl _))).eqTrans (PRA.under _ y)
    exact atPivot (PRA.under _ l) (PRA.under _ r) left right
  · exact earlier (PRA.under _ old) (PRA.under _ pivot) (PRA.under _ l)
      (PRA.under _ m) (PRA.under _ r) (PairRange.strictBound assumeEq) (PRA.under _ x) (PRA.under _ y)

def nextRule (old : Proof Δ (valid d (Grid.stages d g k) k)) (pivot : Proof Δ (validAt d k))
    (l : Proof Δ (validAt d a)) (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c)) :
    Proof Δ (rule (Grid.stages d g (.unary .succ k)) (.unary .succ k) a b c) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  exact splice (PRA.under _ (PRA.under _ (PRA.under _ old))) (PRA.under _ (PRA.under _ (PRA.under _ pivot)))
    (PRA.under _ (PRA.under _ (PRA.under _ l))) (PRA.under _ (PRA.under _ (PRA.under _ m)))
    (PRA.under _ (PRA.under _ (PRA.under _ r))) (PRA.under _ (PRA.under _ assumeEq))
    (PRA.under _ assumeEq) assumeEq

def claim (d g k : Term n) := Formula.imp (Internal.lower d k) (valid d (Grid.stages d g k) k)

def advance (h : Proof Δ (claim d g k)) : Proof Δ (claim d g (.unary .succ k)) := by
  have pivot := branchAssumption (Δ := Δ) (validAt d k)
  have prior := Proof.impElim (PRA.under _ h) (withinPrev pivot)
  refine .impIntro (build ?_)
  intro P Q R a b c l m r
  exact nextRule (PRA.under R (PRA.under Q (PRA.under P prior)))
    (PRA.under R (PRA.under Q (PRA.under P pivot))) l m r

def all (d g k : Term n) : Proof Δ (claim d g k) := by
  let A := claim (rise d) (rise g) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,claim,valid,Internal.lower,Inputs.passes,Inputs.bad,Grid.stages,pair,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (base _ _)
    · simp only [A,claim,valid,Internal.lower,Inputs.passes,Inputs.bad,Grid.stages,pair,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (branchAssumption _))
  simpa only [A,claim,valid,Internal.lower,Inputs.passes,Inputs.bad,Grid.stages,pair,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim k law

def transitive (l : Proof Δ (validAt d a)) (m : Proof Δ (validAt d b)) (r : Proof Δ (validAt d c))
    (x : Proof Δ (link (.binary Diagram.closeEdges d g) a b))
    (y : Proof Δ (link (.binary Diagram.closeEdges d g) b c)) :
    Proof Δ (link (.binary Diagram.closeEdges d g) a c) := by
  have e := Grid.closeEq (Δ := Δ) d g
  have complete := Proof.impElim (all (Δ := Δ) d g d) (withinSelf d)
  exact changeMem e (compose complete l m r m (changeMem e.symmEq x) (changeMem e.symmEq y))

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
