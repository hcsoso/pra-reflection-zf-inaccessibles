import TimeTravelZF.TripAgreementProofTreeDepthDeepBound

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

def tailEqOf (e : Proof Δ (.eq x y)) : Proof Δ (.eq (tl x) (tl y)) :=
  mapOne .rightCode (mapOne .pred e)

def emptyTail : Proof Δ (.eq (tl .zero) .zero) := by
  have base := (PairRange.low (Δ := Δ) (withinSelf .zero)).eqTrans
    ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
  exact (mapOne .rightCode (predZero.eqTrans base.symmEq)).eqTrans (pairFields.right _ _)

/-- Include empty lists. A length computation must not assume that
membership evidence has already been inverted. -/
def tailShift (t k : Term n) : Proof Δ (.eq (tl (shift t k)) (shift (tl t) k)) := by
  refine Env.onList t ?_ ?_
  · have e : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    have a := (mapTwo shiftSlots e (.refl k)).eqTrans (shiftNil k)
    have b := (mapTwo shiftSlots ((tailEqOf e).eqTrans emptyTail) (.refl k)).eqTrans (shiftNil k)
    exact (tailEqOf a).eqTrans (emptyTail.eqTrans b.symmEq)
  · have e := PairRange.nonempty (Δ := nonzeroTerm t :: Δ) (x := t) (branchAssumption _)
    exact (tailEqOf ((mapTwo shiftSlots e.symmEq (.refl k)).eqTrans (shiftCons _ _ _))).eqTrans
      (tailEq _ _)

def levelEq (e : Proof Δ (.eq x y)) : Proof Δ (.eq (Row.level x) (Row.level y)) :=
  mapOne Lists.size (tailEqOf (tailEqOf (tailEqOf e)))

def sendLevel (k : Term n) (h : Proof Δ (.eq (hd x) (.numeral 1))) :
    Proof Δ (.eq (Row.level (.binary sendCode x k)) (Row.level x)) := by
  have shape := Cert.Vault.Dynamic.reveal (j := 0) h
  have e := (mapTwo sendCode shape (.refl k)).eqTrans (Multi.sendRow _ _)
  have a := (tailEqOf e).eqTrans (tailEq _ _)
  have b := (tailEqOf a).eqTrans (tailShift _ _)
  exact (mapOne Lists.size ((tailEqOf b).eqTrans (tailShift _ _))).eqTrans
    (Proof.conjLeft (shiftedHistory _ .zero _))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
