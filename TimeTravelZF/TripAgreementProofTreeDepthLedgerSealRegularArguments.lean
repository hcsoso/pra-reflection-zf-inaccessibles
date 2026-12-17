import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularOffer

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

namespace Seal.Regular
open TriggerDraw

def overlap (a : Term n) :=
  tagTerm 10 (joinCode 9 (joinCode 1 .zero (plus (plus a .one) .one)) (joinCode 1 .zero .one))

def target (a : Term n) :=
  tagTerm 10 (joinCode 9 (joinCode 1 .zero (plus a .one)) (neg (overlap a)))

def targetEq (a : Nat) : Builds Δ (form (Aux.minimal a)) (target (.numeral a)) := by
  have i := numeralEquation (Δ := Δ) Encode.args (a+1)
  have j := numeralEquation (Δ := Δ) Encode.args (a+1+1)
  have e := i.eqTrans (numeralSum a 1).symmEq
  have e' := j.eqTrans ((numeralSum (a+1) 1).symmEq.eqTrans
    (mapTwo .add (numeralSum a 1).symmEq (.refl _)))
  exact Encode.tag 10 (Encode.tag 9 (Encode.join (Encode.tag 1 (Encode.join Encode.zero e))
    (Encode.tag 8 (Encode.tag 10 (Encode.tag 9 (Encode.join
      (Encode.tag 1 (Encode.join Encode.zero e'))
      (Encode.tag 1 (Encode.join Encode.zero (numeralEquation Encode.args 1)))))))))

def bundle (a x d m : Term n) := pair (pair a x) (pair d m)

def leftOne {ys : Fin 1 → Term n} {op : Program 1} (e : Proof Δ (.eq (.app op ys) (pair a b))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) a) :=
  (unaryComp .leftCode _ ys e).eqTrans (pairFields.left _ _)

def rightOne {ys : Fin 1 → Term n} {op : Program 1} (e : Proof Δ (.eq (.app op ys) (pair a b))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) b) :=
  (unaryComp .rightCode _ ys e).eqTrans (pairFields.right _ _)

def initialArgs (i a ctx pc w xs : Term n) :
    let c := Multi.leaf 20 (pair i a) ctx pc w xs
    Proof Δ (.eq (.unary RegularPlan.initialArgs c)
      (bundle (Facts.pt w a) (Facts.pt w i) (Exit.get ctx xs (neg (target a)))
        (Exit.get ctx xs (joinCode 1 i a)))) := by
  let c := Multi.leaf 20 (pair i a) ctx pc w xs
  let ys := Exit.env c
  have h := Exit.project (Δ := Δ) .zero 20 (pair i a) ctx .zero .zero pc w xs
  have body : Proof Δ (.eq (.app Exit.operand ys) (pair i a)) := h.data
  have fr : Proof Δ (.eq (.app Exit.frameP ys) w) := h.frameEq
  have rows : Proof Δ (.eq (.app Exit.slotsP ys) xs) := h.slots
  have key : Proof Δ (.eq (.app Exit.ctxP ys) ctx) := h.ctxEq
  have z := numeralEquation (Δ := Δ) ys 0
  have o := numeralEquation (Δ := Δ) ys 1
  have u := binaryComp .add _ _ ys (rightOne body) o
  have v := binaryComp .add _ _ ys u o
  have both := fixedEq 10 (fixedEq 9 (binaryComp .pairCode _ _ ys
    (fixedEq 1 (binaryComp .pairCode _ _ ys z v)) (fixedEq 1 (binaryComp .pairCode _ _ ys z o))))
  have goal := fixedEq 10 (fixedEq 9 (binaryComp .pairCode _ _ ys
    (fixedEq 1 (binaryComp .pairCode _ _ ys z u)) (fixedEq 8 both)))
  exact binaryComp .pairCode _ _ ys (binaryComp .pairCode _ _ ys
    ((binaryComp objectAt _ _ ys fr (rightOne body)).eqTrans (Env.objectEq _ _))
    ((binaryComp objectAt _ _ ys fr (leftOne body)).eqTrans (Env.objectEq _ _)))
    (binaryComp .pairCode _ _ ys (ternaryComp readSlot _ _ _ ys key rows (fixedEq 8 goal))
      (ternaryComp readSlot _ _ _ ys key rows (fixedEq 1 body)))

def renewedArgs (w x xs : Term n) :
    Proof Δ (.eq (.unary RegularPlan.renewedArgs (LeftPlan.control w x xs))
      (bundle (Facts.pt w .zero) (lhs x) (hd xs) (lhs (rhs x)))) := by
  let ys := Exit.env (LeftPlan.control w x xs)
  have z : Proof Δ (.eq (.app .rightCode ys) (pair w (push x xs))) := pairFields.right _ _
  have row := rightOne z
  have val := moreEq ((firstEq row).eqTrans (headEq _ _))
  have tail := (moreEq row).eqTrans (tailEq _ _)
  exact binaryComp .pairCode _ _ ys (binaryComp .pairCode _ _ ys
    ((binaryComp objectAt _ _ ys (leftOne z) (numeralEquation ys 0)).eqTrans (Env.objectEq _ _))
    (unaryComp .leftCode _ ys val))
    (binaryComp .pairCode _ _ ys (firstEq tail)
      (unaryComp .leftCode _ ys (moreEq (unaryComp .rightCode _ ys val))))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
