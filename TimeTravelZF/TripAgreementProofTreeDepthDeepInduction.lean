import TimeTravelZF.TripAgreementProofTreeDepthDeepStep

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
namespace Deep
open Cert.Vault.Correspondence (agreement)
variable {dst : Term n}

namespace CompareTrees
open Context (owner)
open Move (proofAt)
variable {send : Bool}

def advance (ih : Proof Δ (below send N p s log dst k i)) :
    Proof Δ (below send N p s log dst k (.unary .succ i)) := by
  let P := premise send N p s log dst k (fst i) (snd i)
  have h := branchAssumption (Δ := Δ) P
  have a := Proof.conjRight h
  have b := Proof.conjRight a
  have l := Proof.conjRight b
  have e := Proof.conjRight l
  have old : Proof Δ (below send N p s log dst k (pair (fst i) (snd i))) :=
    (mapTwo (Inputs.check (test send)) (PairRange.allPairs i) (.refl _)).eqTrans ih
  have law : Proof Δ (claim send N p s log dst k i) :=
    .impIntro (next (PRA.under P old) (.conjLeft h) (.conjLeft a) (.conjLeft b) (.conjLeft l)
      (.conjLeft e) (.conjRight e))
  rw [← inst] at law
  exact (Inputs.yes ((testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free send)).give law))).eqTrans ih

def all (i : Term n) : Proof Δ (below send N p s log dst k i) := by
  let e := Move.params N p s log dst k
  let A := Inputs.passes (test send) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test send) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = Move.params (rise N) (rise p) (rise s) (rise log) (rise dst) (rise k) := by
        simp only [e,Move.params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (src : Proof Δ (valid N p s log y f x c)) (dstTree : Proof Δ (valid N p dst log w g z d))
    (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y w f g))
    (eq : Proof Δ (.eq z (image send k x))) (h : Proof Δ (ok c)) : Proof Δ (ok d) :=
  earlier (all (.unary .succ (pair c d))) (withinSelf _) src dstTree same link eq h

end CompareTrees
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
