import TimeTravelZF.TripAgreementProofTreeDepthLedgerSuffix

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
def shiftTrail (a k m : Term n) :
    Proof Δ (.eq (shift (.binary trailCode k a) m) (.binary trailCode k (plus m a))) := by
  let l := shift (.binary trailCode (.var 0) (rise a)) (rise m)
  let r := Term.binary trailCode (.var 0) (rise (plus m a))
  have h : Proof Δ ((Formula.eq l r).instantiate k) := by
    refine eqInd l r k ?_ ?_
    · simp only [l,r,shift,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo shiftSlots (trailZero _) (.refl _)).eqTrans
        ((shiftNil _).eqTrans (trailZero _).symmEq)
    · simp only [l,r,shift,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      have dist : rise (plus m a) = plus (rise m) (rise a) := by simp only [rise,plus,Term.rename_binary]
      rw [dist]
      exact (mapTwo shiftSlots (trailNext _ _) (.refl _)).eqTrans ((shiftCons _ _ _).eqTrans
        ((mapTwo .nodeCode (addAssoc _ _ _).symmEq assumeEq).eqTrans (trailNext _ _).symmEq))
  simpa only [l,r,shift,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using h

def shiftTrace (a k m : Term n) :
    Proof Δ (.eq (shift (trace a k) m) (trace (plus m a) k)) :=
  (shiftCons _ _ _).eqTrans (mapTwo .nodeCode (addAssoc _ _ _).symmEq (shiftTrail _ _ _))

def sendTrace (m : Term n) (tag : Proof Δ (listTag x)) (e : Proof Δ (.eq (tl x) (trace a j))) :
    Proof Δ (.eq (tl (.binary sendCode x m)) (trace (plus m a) j)) := by
  have src := Cert.Vault.Dynamic.reveal (j := 0) tag
  have sent := (mapTwo sendCode src (.refl m)).eqTrans (Multi.sendRow _ _)
  exact (tailEqOf sent).eqTrans ((tailEq _ _).eqTrans
    ((mapTwo shiftSlots e (.refl _)).eqTrans (shiftTrace _ _ _)))

def sendSuffix (m : Term n) (tag : Proof Δ (listTag x)) (e : Proof Δ (.eq (tl x) (trace a j)))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (.eq (Row.suffix k (.binary sendCode x m)) (shift (Row.suffix k x) m)) :=
  (exactSuffix (sendTrace m tag e) lt).eqTrans
    ((shiftTrace _ _ _).symmEq.eqTrans (mapTwo shiftSlots (exactSuffix e lt).symmEq (.refl _)))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
