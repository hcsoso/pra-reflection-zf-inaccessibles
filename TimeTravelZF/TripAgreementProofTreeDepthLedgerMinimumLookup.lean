import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumStack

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

namespace Minimum
def sizeStack (d b w j : Term n) :
    Proof Δ (.eq (size (stackAt d b w j)) (.unary .succ j)) := by
  let a := size (stackAt (rise d) (rise b) (rise w) (.var 0))
  let v := Term.unary .succ (.var (n := n+1) 0)
  have e : Proof Δ ((Formula.eq a v).instantiate j) := by
    refine eqInd a v j ?_ ?_
    · simp only [a,v,stackAt,data,pair,size,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (startStack d b w)).eqTrans
        ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))
    · simp only [a,v,stackAt,data,pair,size,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (appendStack (rise d) (rise b) (rise w) (.var 0))).eqTrans
        ((Birth.length _ _).eqTrans (mapOne .succ assumeEq))
  simpa only [a,v,stackAt,data,pair,size,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def retain (k : Term n) (h : Proof Δ (Travel.slot (stackAt d b w j) i x)) :
    Proof Δ (Travel.slot (stackAt d b w (plus j k)) i x) := by
  let a := Term.binary Lists.lookup (stackAt (rise d) (rise b) (rise w) (plus (rise j) (.var 0))) (rise i)
  let v := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a v).instantiate k) := by
    refine eqInd a v k ?_ ?_
    · simp only [a,v,stackAt,data,pair,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (mapTwo MinPlan.stackCode (addZero j) (.refl (data d b w))) (.refl _)).eqTrans h
    · simp only [a,v,stackAt,data,pair,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup ((mapTwo MinPlan.stackCode (addSucc (rise j) (.var 0))
        (.refl (data (rise d) (rise b) (rise w)))).eqTrans
          (appendStack (rise d) (rise b) (rise w) _)) (.refl _)).eqTrans (Birth.keep _ assumeEq)
  simpa only [a,v,stackAt,data,pair,plus,Travel.slot,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def read (d b w : Term n) (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (Travel.slot (stackAt d b w j) (.unary .succ i) (recordAt d b w i)) := by
  have last : Proof Δ (Travel.slot (stackAt d b w (.unary .succ i)) (.unary .succ i) (recordAt d b w i)) :=
    (mapTwo Lists.lookup (appendStack d b w i) (sizeStack d b w i).symmEq).eqTrans (Birth.last _ _)
  exact (mapTwo Lists.lookup (mapTwo MinPlan.stackCode lt.symmEq (.refl (data d b w))) (.refl _)).eqTrans
    (retain _ last)

def head (d b w j : Term n) : Proof Δ (.eq (hd (stackAt d b w j)) d) := by
  have atZero := Color.Boards.first (startStack (Δ := Δ) d b w)
  have move := retain j atZero
  have eq := mapTwo MinPlan.stackCode (zeroAdd (Δ := Δ) j) (Proof.refl (data d b w))
  exact (Row.headSlot _).symmEq.eqTrans ((mapTwo getDefault eq.symmEq (.refl _)).eqTrans
    (Inputs.value move))

def selectRecord (d b w x : Term n) (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (.eq (.ternary ReturnPlan.selectPlan (stackAt d b w j) i x)
      (pair d (argument i x (recordAt d b w i)))) :=
  (selectEq _ _ _).eqTrans (mapTwo .pairCode (head _ _ _ _) (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (.refl _) (Inputs.value (read d b w lt)))))))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
