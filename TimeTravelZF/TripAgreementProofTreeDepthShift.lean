import TimeTravelZF.TripAgreementProofTreeDepthDrawCases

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

namespace Shift
def step : Program 2 :=
  let i : Program 2 := .proj 0
  let k := tagP i
  let p := bodyP i
  let get := fun x => readTable.apply₃ i (.proj 1) x
  let test := fun j => ifLt k (constNat 2 j)
  nodeCode.apply₂ k (test 1 (add.apply₂ p (constNat 2 1))
    (test 2 p (test 3 (get p)
      (pairCode.apply₂ (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p))))))

def inputs (x : Term n) : Fin 2 → Term n :=
  Fin.cases x (Fin.cases (.unary (table step) x) Fin.elim0)

def first (x : Term n) : Proof Δ (.eq (.app (.proj 0) (inputs x)) x) :=
  .equation (.proj 0 _)
def index (j : Nat) (a : Term n) :
    Proof Δ (.eq (.app (tagP (.proj 0)) (inputs (tagTerm j a))) (.numeral j)) :=
  (firstEq (first _)).eqTrans (headEq _ _)
def data (j : Nat) (a : Term n) :
    Proof Δ (.eq (.app (bodyP (.proj 0)) (inputs (tagTerm j a))) a) :=
  (moreEq (first _)).eqTrans (tailEq _ _)

def varEq (a : Term n) :
    Proof Δ (.eq (.unary liftNumber (tagTerm 0 a)) (tagTerm 0 (plus a .one))) :=
  (Unary.courseEq step _).eqTrans (binaryComp .nodeCode _ _ _ (index 0 a)
    (takeLt 0 _ (index 0 a) (binaryComp .add _ _ _ (data 0 a) (numeralEquation _ 1))))

def zeroEq (a : Term n) :
    Proof Δ (.eq (.unary liftNumber (tagTerm 1 a)) (tagTerm 1 a)) :=
  (Unary.courseEq step _).eqTrans (binaryComp .nodeCode _ _ _ (index 1 a)
    (skipLt 1 0 _ (index 1 a) (takeLt 1 _ (index 1 a) (data 1 a))))

def succEq (a : Term n) :
    Proof Δ (.eq (.unary liftNumber (tagTerm 2 a)) (tagTerm 2 (.unary liftNumber a))) := by
  have k := index (Δ := Δ) 2 a
  have u := (ternaryComp .readTable _ (.proj 1) _ _ (first (Δ := Δ) (tagTerm 2 a))
    (.equation (.proj 1 _)) (data 2 a)).eqTrans (readBelow step (nodeRightGap _ _))
  exact (Unary.courseEq step _).eqTrans (binaryComp .nodeCode _ _ _ k
    (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k u))))

def pairEq (j : Nat) (a b : Term n) :
    let k := 3 + j
    Proof Δ (.eq (.unary liftNumber (joinCode k a b))
      (joinCode k (.unary liftNumber a) (.unary liftNumber b))) := by
  have k := index (Δ := Δ) (3+j) (pair a b)
  have d := data (Δ := Δ) (3+j) (pair a b)
  have e := first (Δ := Δ) (joinCode (3+j) a b)
  have l := (ternaryComp .readTable _ (.proj 1) _ _ e (.equation (.proj 1 _))
    ((unaryComp .leftCode _ _ d).eqTrans (pairFields.left _ _))).eqTrans (leftRead step _ _ _)
  have r := (ternaryComp .readTable _ (.proj 1) _ _ e (.equation (.proj 1 _))
    ((unaryComp .rightCode _ _ d).eqTrans (pairFields.right _ _))).eqTrans (rightRead step _ _ _)
  have k1 : Proof Δ (.eq (.app (tagP (.proj 0)) (inputs (joinCode (3+j) a b))) (.numeral (1+(2+j)))) := by
    rw [show 1+(2+j) = 3+j by omega]; exact k
  have k2 : Proof Δ (.eq (.app (tagP (.proj 0)) (inputs (joinCode (3+j) a b))) (.numeral (2+(1+j)))) := by
    rw [show 2+(1+j) = 3+j by omega]; exact k
  exact (Unary.courseEq step _).eqTrans (binaryComp .nodeCode _ _ _ k
    (skipLt 1 (2+j) _ k1 (skipLt 2 (1+j) _ k2 (skipLt 3 j _ k
      (binaryComp .pairCode _ _ _ l r)))))

def quoted (t : Num) :
    Proof Δ (.eq (.unary liftNumber (val (num t))) (val (num (subTerm nextVar t)))) := by
  match t with
  | .var j =>
    have e := Encode.tag (Δ := Δ) 0 (numeralEquation Encode.args j)
    exact (mapOne liftNumber e).eqTrans ((varEq _).eqTrans
      (Encode.tag 0 ((numeralEquation Encode.args (j+1)).eqTrans (numeralSum j 1).symmEq)).symmEq)
  | .zero =>
    have e := Encode.tag (Δ := Δ) 1 Encode.zero
    exact (mapOne liftNumber e).eqTrans ((zeroEq _).eqTrans e.symmEq)
  | .succ t =>
    have ih := quoted t
    exact (mapOne liftNumber (Encode.tag 2 (Encode.ident (num t)))).eqTrans
      ((succEq _).eqTrans (Encode.tag 2 ih.symmEq).symmEq)
  | .add t u =>
    have ih := quoted t
    have jh := quoted u
    exact (mapOne liftNumber (Encode.tag 3 (Encode.join (Encode.ident (num t)) (Encode.ident (num u))))).eqTrans
      ((pairEq 0 _ _).eqTrans (Encode.tag 3 (Encode.join ih.symmEq jh.symmEq)).symmEq)
  | .mul t u =>
    have ih := quoted t
    have jh := quoted u
    exact (mapOne liftNumber (Encode.tag 4 (Encode.join (Encode.ident (num t)) (Encode.ident (num u))))).eqTrans
      ((pairEq 1 _ _).eqTrans (Encode.tag 4 (Encode.join ih.symmEq jh.symmEq)).symmEq)
end Shift
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
