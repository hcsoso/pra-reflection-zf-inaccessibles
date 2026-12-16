import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumReply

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

def savedFrame (j w : Term n) := Env.packed (.numeral 2) .zero .zero
  (pair (Env.obj w) (push j (Env.nums w)))

def savedEq (j w : Term n) : Proof Δ (.eq (.binary MinPlan.nextFrame j w) (savedFrame j w)) := by
  let ts := Path.binaryArgs j w
  have a : Proof Δ (.eq (.app (.proj 0) ts) j) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) w) := .equation (.proj 1 ts)
  have env := unaryComp bindings _ ts b
  have data := binaryComp .pairCode _ _ ts (unaryComp .leftCode _ ts env)
    (binaryComp .nodeCode _ _ ts a (unaryComp .rightCode _ ts env))
  exact binaryComp .pairCode _ _ ts (numeralEquation ts 2)
    (binaryComp .pairCode _ _ ts (numeralEquation ts 0)
      (binaryComp .pairCode _ _ ts (numeralEquation ts 0) data))

def savedEnv (j w : Term n) : Proof Δ (Context.equalEnv (savedFrame j w) (frame w j)) := by
  have a := Env.unpack (Proof.refl (Δ := Δ) (savedFrame j w))
  have b := Env.extendEq (Δ := Δ) true w j
  exact .conjIntro ((Proof.conjLeft a).eqTrans (Proof.conjLeft b).symmEq)
    ((Proof.conjRight a).eqTrans (Proof.conjRight b).symmEq)

def data (d b w : Term n) := pair d (pair b w)
def stackAt (d b w j : Term n) := Term.binary MinPlan.stackCode j (data d b w)

def recordAt (d b w j : Term n) :=
  Travel.denial (plus b j) (.unary .succ (plus b j)) (savedFrame j w) (stackAt d b w j)

def startStack (d b w : Term n) : Proof Δ (.eq (stackAt d b w .zero) (push d .zero)) := by
  let ts : Fin 1 → Term n := Fin.cases (data d b w) Fin.elim0
  exact (Proof.equation (.recZero MinPlan.initial MinPlan.push ts)).eqTrans
    (binaryComp .nodeCode _ _ ts (pairFields.left _ _) (numeralEquation ts 0))

def appendStack (d b w j : Term n) : Proof Δ (.eq (stackAt d b w (.unary .succ j))
    (snoc (stackAt d b w j) (recordAt d b w j))) := by
  let ts : Fin 1 → Term n := Fin.cases (data d b w) Fin.elim0
  let prev := stackAt d b w j
  let ys : Fin 3 → Term n := Fin.cases j (Fin.cases prev ts)
  have i : Proof Δ (.eq (.app (.proj 0) ys) j) := .equation (.proj 0 ys)
  have a : Proof Δ (.eq (.app (.proj 1) ys) prev) := .equation (.proj 1 ys)
  have z : Proof Δ (.eq (.app (.proj 2) ys) (data d b w)) := .equation (.proj 2 ys)
  have e := (unaryComp .rightCode _ ys z).eqTrans (pairFields.right _ _)
  have y := binaryComp .add _ _ ys ((unaryComp .leftCode _ ys e).eqTrans (pairFields.left _ _)) i
  have t := (binaryComp .add _ _ ys y (numeralEquation ys 1)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  have u := (binaryComp MinPlan.nextFrame _ _ ys i
    ((unaryComp .rightCode _ ys e).eqTrans (pairFields.right _ _))).eqTrans (savedEq j w)
  have record := binaryComp .nodeCode _ _ ys (numeralEquation ys 6)
    (binaryComp .pairCode _ _ ys y (binaryComp .pairCode _ _ ys t (binaryComp .pairCode _ _ ys u a)))
  exact (Proof.equation (.recSucc MinPlan.initial MinPlan.push ts j)).eqTrans
    ((binaryComp Lists.append _ _ ys a (binaryComp .nodeCode _ _ ys record (numeralEquation ys 0))).eqTrans
      (extendEq _ _).symmEq)
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
