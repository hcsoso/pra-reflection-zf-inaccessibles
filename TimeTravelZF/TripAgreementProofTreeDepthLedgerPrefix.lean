import TimeTravelZF.TripAgreementProofTreeDepthLedgerRoll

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

def rollMore (g j k : Term n) (h : Proof Δ (Travel.slot (roll g j) i x)) :
    Proof Δ (Travel.slot (roll g (plus j k)) i x) := by
  let a := Term.binary Lists.lookup (roll (rise g) (plus (rise j) (.var 0))) (rise i)
  let b := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,roll,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (mapTwo (.recNat (.proj 0) step) (addZero j) (.refl g)) (.refl _)).eqTrans h
    · simp only [a,b,roll,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup ((mapTwo (.recNat (.proj 0) step) (addSucc (rise j) (.var 0)) (.refl (rise g))).eqTrans (rollNext _ _)) (.refl _)).eqTrans
        (Birth.keep _ assumeEq)
  simpa only [a,b,roll,plus,Travel.slot,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e


def rollSlot (sync : Proof Δ (.eq (size labels) (clock s)))
    (lt : Proof Δ (Internal.lower l (.unary .succ k))) :
    Proof Δ (Travel.slot (roll labels l) (plus (clock s) k) (row k)) := by
  have idx := (rollSize (Δ := Δ) labels k).eqTrans (mapTwo .add sync (.refl _))
  have fresh : Proof Δ (Travel.slot (roll labels (.unary .succ k)) (plus (clock s) k) (row k)) :=
    (mapTwo Lists.lookup (rollNext labels k) idx.symmEq).eqTrans (Birth.last _ _)
  exact (mapTwo Lists.lookup (mapTwo (.recNat (.proj 0) step) lt.symmEq (.refl labels)) (.refl _)).eqTrans
    (rollMore _ _ _ fresh)

def morePoints (N st j k : Term n) (h : Proof Δ (Travel.slot (dots (Birth.ins N st j)) i x)) :
    Proof Δ (Travel.slot (dots (Birth.ins N st (plus j k))) i x) := by
  let a := Term.binary Lists.lookup (dots (Birth.ins (rise N) (rise st) (plus (rise j) (.var 0)))) (rise i)
  let b := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,dots,fst,snd,Birth.ins,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      have eq : Proof Δ (.eq (Birth.ins N st (plus j .zero)) (Birth.ins N st j)) := mapThree Draw.insertRun (addZero j) (.refl st) (.refl N)
      exact (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode eq)) (.refl _)).eqTrans h
    · simp only [a,b,dots,fst,snd,Birth.ins,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode
        ((mapThree Draw.insertRun (addSucc (rise j) (.var 0)) (.refl (rise st)) (.refl (rise N))).eqTrans
          (insNext _ _ _)))) (.refl _)).eqTrans (Birth.oldSlot _ _ assumeEq)
  simpa only [a,b,Travel.slot,dots,fst,snd,Birth.ins,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
