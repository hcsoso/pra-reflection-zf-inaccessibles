import TimeTravelZF.TripAgreementProofTreeDepthLedgerAll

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

open Bank (trace)

def trailLength (a k : Term n) :
    Proof Δ (.eq (size (.binary trailCode k a)) k) := by
  let l := size (.binary trailCode (.var 0) (rise a))
  let r := Term.var (n := n+1) 0
  have h : Proof Δ ((Formula.eq l r).instantiate k) := by
    refine eqInd l r k ?_ ?_
    · simp only [l,r,size,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
        dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (trailZero a)).eqTrans sizeNil
    · simp only [l,r,size,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,
        stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (trailNext _ _)).eqTrans
        ((sizeCons _ _).eqTrans (mapOne .succ assumeEq))
  simpa only [l,r,size,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
    dropRise,Term.subst,Fin.cases_zero] using h

def traceLength (a k : Term n) :
    Proof Δ (.eq (size (trace a k)) (.unary .succ k)) :=
  (sizeCons _ _).eqTrans (mapOne .succ (trailLength a k))

def traceEq (a : Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (trace a i) (trace a j)) :=
  mapTwo .nodeCode (mapTwo .add (.refl _) e) (mapTwo trailCode e (.refl _))

def dropTrace (a k d : Term n) :
    Proof Δ (.eq (.binary Lists.drop d (trace a (plus k d))) (trace a k)) := by
  let l := Term.binary Lists.drop (.var 0) (trace (rise a) (plus (rise k) (.var 0)))
  let r := rise (trace a k)
  have h : Proof Δ ((Formula.eq l r).instantiate d) := by
    refine eqInd l r d ?_ ?_
    · simp only [l,r,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Bank.trace,push,plus,Term.subst,Fin.cases_zero]
      exact (dropZero _).eqTrans (traceEq a (addZero k))
    · simp only [l,r,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Bank.trace,push,plus,Term.subst,Fin.cases_zero]
      exact (dropCons _ _ _).eqTrans ((mapTwo Lists.drop (.refl _)
        ((mapTwo trailCode (addSucc (rise k) (.var 0)) (.refl (rise a))).eqTrans
          (trailNext _ _))).eqTrans assumeEq)
  simpa only [l,r,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Bank.trace,push,plus,Term.subst,Fin.cases_zero] using h

def suffixOf (e : Proof Δ (.eq (Row.tail x) (trace a j))) (le : Proof Δ (Internal.lower j k)) :
    Proof Δ (.eq (Row.suffix k x) (trace a k)) := by
  let d := Term.binary .sub j k
  have len := (mapOne Lists.size e).eqTrans (traceLength _ _)
  have sum : Proof Δ (.eq (plus k (.unary .succ d)) (.unary .succ j)) :=
    (addSucc k d).eqTrans (mapOne .succ le)
  have idx := (mapOne .pred ((mapTwo .sub (len.eqTrans sum.symmEq) (.refl _)).eqTrans
    (cancelFirst k _))).eqTrans (predSucc _)
  exact (mapTwo Lists.drop idx (e.eqTrans (traceEq _ le.symmEq))).eqTrans (dropTrace _ _ _)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
