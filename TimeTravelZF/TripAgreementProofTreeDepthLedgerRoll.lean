import TimeTravelZF.TripAgreementProofTreeDepthLedgerMove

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

open Support (clock startPair)
open Support.Check.Origin (pad padKeep padSize timeRun timeDraw)

/-- Append one row label per nonroof birth. The second half of the
draw contributes only padding, since those dots carry roof flags. -/
def step : Program 3 := Birth.appendOne.apply₂ (.proj 1) (fixed 3 (.proj 0))
def roll (g k : Term n) := Term.binary (.recNat (.proj 0) step) k g
def rollZero (g : Term n) : Proof Δ (.eq (roll g .zero) g) :=
  (recBase g (.proj 0) step).eqTrans (.equation (.proj 0 _))

def rollNext (g k : Term n) :
    Proof Δ (.eq (roll g (.unary .succ k)) (snoc (roll g k) (row k))) := by
  let ys := input k (roll g k) g
  have a : Proof Δ (.eq (.app (.proj 0) ys) k) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (roll g k)) := .equation (.proj 1 ys)
  exact (recStep k g (.proj 0) step).eqTrans ((binaryComp Birth.appendOne _ _ ys b
    (fixedEq 3 a)).eqTrans (Birth.appendEq _ _))

def rollKeep (k : Term n) (h : Proof Δ (Travel.slot g i x)) :
    Proof Δ (Travel.slot (roll g k) i x) := by
  let a := Term.binary Lists.lookup (roll (rise g) (.var 0)) (rise i)
  let b := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,roll,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (rollZero g) (.refl _)).eqTrans h
    · simp only [a,b,roll,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (rollNext (rise g) (.var 0)) (.refl _)).eqTrans
        (Birth.keep _ assumeEq)
  simpa only [a,b,roll,Travel.slot,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def rollSize (g k : Term n) : Proof Δ (.eq (size (roll g k)) (plus (size g) k)) := by
  let a := size (roll (rise g) (.var 0))
  let b := plus (rise (size g)) (.var 0)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,roll,size,plus,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (rollZero g)).eqTrans (addZero _).symmEq
    · simp only [a,b,roll,size,plus,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (rollNext (rise g) (.var 0))).eqTrans
        ((Birth.length _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (addSucc _ _).symmEq))
  simpa only [a,b,roll,size,plus,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e


def supplyLabels (labels k : Term n) := pad (roll labels k) k

def supplyExtends (labels k : Term n) : Extends labels (supplyLabels labels k) :=
  fun h => padKeep _ (rollKeep _ h)

def supplySize (N x k : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (.eq (size (supplyLabels labels k)) (clock (output N s x k))) :=
  (padSize _ _).eqTrans ((mapTwo .add ((rollSize _ _).eqTrans (mapTwo .add sync (.refl _)))
    (.refl _)).eqTrans (timeDraw _ _ _ _).symmEq)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
