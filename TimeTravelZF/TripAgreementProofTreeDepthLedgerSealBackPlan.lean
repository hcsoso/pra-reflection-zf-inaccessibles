import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullSetReturns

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

def move (q : Term n) :=
  let i := Term.unary .succ q
  let j := Term.unary .succ i
  tagTerm 1 (pair i (pair j (pair i (pair j i))))

def moveEq {ys : Fin 3 → Term n} {op : Program 3}
    (e : Proof Δ (.eq (.app op ys) q)) :
    Proof Δ (.eq (.app (ReturnPlan.backMove op) ys) (move q)) := by
  have first := (addSucc (Δ := Δ) q .zero).eqTrans (mapOne .succ (addZero _))
  have a := (binaryComp .add _ _ ys e (numeralEquation ys 1)).eqTrans first
  have b := (binaryComp .add _ _ ys e (numeralEquation ys 2)).eqTrans
    ((addSucc q .one).eqTrans (mapOne .succ first))
  exact fixedEq 1 (binaryComp .pairCode _ _ ys a (binaryComp .pairCode _ _ ys b
    (binaryComp .pairCode _ _ ys a (binaryComp .pairCode _ _ ys b a))))

def plan (reply : Program 3) (g x xs : Term n)
    (run : Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s) (push (move (rep w)) .zero))
      (.unary .succ t))) :
    Proof Δ (.eq (.ternary (ReturnPlan.backPlan reply) N (pair g s) (pair w (push x xs)))
      (.ternary reply (rep w) (count t) (pair (Anchor.index t (push (move (rep w)) g)) x))) := by
  let ys := input N (pair g s) (pair w (push x xs))
  have a : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (pair g s)) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (pair w (push x xs))) := .equation (.proj 2 ys)
  have first := (binaryComp objectAt _ _ ys (firstField c) (numeralEquation ys 0)).eqTrans
    ((Env.objectEq _ _).eqTrans (Row.headSlot _))
  have inc := (binaryComp .add _ _ ys (secondField b) (numeralEquation ys 1)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  have m := moveEq first
  have board := Travel.value ((ternaryComp Batch.runBlock _ _ _ ys a inc
    (binaryComp .nodeCode _ _ ys m (numeralEquation ys 0))).eqTrans run)
  have width := (unaryComp boardWidth _ ys board).eqTrans (Anchor.widthEq _)
  have base := binaryComp retainedBase _ _ ys board (binaryComp .nodeCode _ _ ys m (firstField b))
  have head := (unaryComp .leftCode _ ys (unaryComp .pred _ ys (secondField c))).eqTrans (headEq _ _)
  exact ternaryComp reply _ _ _ ys first width (binaryComp .pairCode _ _ ys base head)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
