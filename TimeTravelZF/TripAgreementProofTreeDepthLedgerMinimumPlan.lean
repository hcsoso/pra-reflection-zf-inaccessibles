import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumInvoke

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

namespace Minimum.Build

def operands (A : F) (t : Num) (a : Term n) :=
  pair (pair a (val (num t))) (pair (val (form (A.instN t))) (neg (goal A)))

def inputsEq (A : F) (t : Num) (s g a w : Term n)
    (positive : Proof Δ (Exit.selected ctx xs (val (form (A.instN t))) y))
    (negative : Proof Δ (Exit.selected ctx xs (neg (goal A)) d)) :
    Proof Δ (.eq (.app MinPlan.readInputs (Multi.args s g 26 (operands A t a) ctx w xs))
      (pair (pair (Truth.value w t) w) (pair y d))) := by
  let ys := Multi.args s g 26 (operands A t a) ctx w xs
  have info := Multi.info (Δ := Δ) s g 26 (operands A t a) ctx w xs
  have keys := secondField info.body
  have term := secondField (firstField info.body)
  have k := binaryComp numberAt _ _ ys info.frame term
  exact binaryComp .pairCode _ _ ys (binaryComp .pairCode _ _ ys k info.frame)
    (binaryComp .pairCode _ _ ys (info.read (firstField keys) positive)
      (info.read (secondField keys) negative))

def widthEq (N s x k : Term n) :
    Proof Δ (.eq (count (mid N s x k)) (plus (count s) k)) :=
  (growIns.widthEq k (beginIns N s x k)).eqTrans
    (mapTwo .add (mapOne Lists.size (prepareDots N s x k)) (.refl _))

def prepareStack (N s x k w y d : Term n) :
    let n := lengthTwo k
    let b := mid N s x n
    let stack := stackAt d (count b) w (.unary .succ k)
    Proof Δ (.eq (.ternary (MinPlan.buildWith MinPlan.stackCode ReturnPlan.selectPlan)
        (pair x (count s)) (pair k w) (pair y d))
      (pair (Birth.tape x n) (.ternary ReturnPlan.selectPlan stack k y))) := by
  let ys := input (pair x (count s)) (pair k w) (pair y d)
  have a : Proof Δ (.eq (.app (.proj 0) ys) (pair x (count s))) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (pair k w)) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (pair y d)) := .equation (.proj 2 ys)
  have v := firstField b
  have inc := (binaryComp .add _ _ ys v (numeralEquation ys 1)).eqTrans
    ((addSucc k .zero).eqTrans (mapOne .succ (addZero k)))
  have amount := (binaryComp .add _ _ ys v (numeralEquation ys 2)).eqTrans
    ((addSucc k .one).eqTrans (mapOne .succ ((addSucc k .zero).eqTrans (mapOne .succ (addZero k)))))
  have width := (binaryComp .add _ _ ys (secondField a) amount).eqTrans
    (widthEq N s x (lengthTwo k)).symmEq
  have env := binaryComp .pairCode _ _ ys (secondField c)
    (binaryComp .pairCode _ _ ys width (secondField b))
  have deps := binaryComp MinPlan.stackCode _ _ ys inc env
  have action := fixedEq 0 (binaryComp .pairCode _ _ ys (firstField a) amount)
  exact binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys action (numeralEquation ys 0))
    (ternaryComp ReturnPlan.selectPlan _ _ _ ys deps v (firstField c))

def planEq (A : F) (t : Num) (N s g a w : Term n)
    (positive : Proof Δ (Exit.selected ctx xs (val (form (A.instN t))) y))
    (negative : Proof Δ (Exit.selected ctx xs (neg (goal A)) d)) :
    let k := Truth.value w t
    let x := Anchor.index s g
    let b := mid N s x (lengthTwo k)
    let stack := stackAt d (count b) w (.unary .succ k)
    Proof Δ (.eq (.app MinPlan.plan (Multi.args s g 26 (operands A t a) ctx w xs))
      (pair (Birth.tape x (lengthTwo k)) (.ternary ReturnPlan.selectPlan stack k y))) := by
  have e := inputsEq A t s g a w positive negative
  exact (MinPlan.joinEquation MinPlan.readInputs
    (MinPlan.buildWith MinPlan.stackCode ReturnPlan.selectPlan)
    (Multi.data s g) (Multi.metaData 26 (operands A t a) ctx) (pair w xs)).eqTrans
    ((mapThree _ (.refl _) (Annotation.head e) (Annotation.tail e)).eqTrans
      (prepareStack N s _ _ _ _ _))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
