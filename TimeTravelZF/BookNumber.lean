import TimeTravelZF.BookArithmetic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Eval
open Source.Quote Library.Encode
variable {w a b c d : Term n}
open Rename
def step : Program 3 :=
  let i : Program 3 := .proj 0
  let k := tagP i
  let p := bodyP i
  let get := fun x => readTable.apply₃ i (.proj 1) x
  let a := get (leftCode.apply₁ p)
  let b := get (rightCode.apply₁ p)
  let test := fun j => ifLt k (constNat 3 j)
  test 1 (getDefault.apply₂ (.proj 2) p)
    (test 2 (constNat 3 0) (test 3 (add.apply₂ (get p) (constNat 3 1))
      (test 4 (add.apply₂ a b) (mul.apply₂ a b))))


def atCode (x w : Term n) := Term.binary numberValue x w
def inputs (x w : Term n) := input x (.binary (paramTable step) x w) w
def first (x w : Term n) : Proof Δ (.eq (.app (.proj 0) (inputs x w)) x) :=
  .equation (.proj 0 _)
def index (j : Nat) (a w : Term n) :
    Proof Δ (.eq (.app (tagP (.proj 0)) (inputs (tagTerm j a) w)) (.numeral j)) :=
  (firstEq (first _ _)).eqTrans (headEq _ _)
def data (j : Nat) (a w : Term n) :
    Proof Δ (.eq (.app (bodyP (.proj 0)) (inputs (tagTerm j a) w)) a) :=
  (moreEq (first _ _)).eqTrans (tailEq _ _)
def get {p : Program 3} (arg : Proof Δ (.eq (.app p (inputs x w)) a))
    (lt : Proof Δ (Internal.lower x (.unary .succ a))) :
    Proof Δ (.eq (.app (readTable.apply₃ (.proj 0) (.proj 1) p) (inputs x w)) (atCode a w)) :=
  (ternaryComp .readTable _ (.proj 1) _ (inputs x w) (first x w)
    (.equation (.proj 1 _)) arg).eqTrans (paramRead step w lt)

def variableEq (a w : Term n) :
    Proof Δ (.eq (atCode (tagTerm 0 a) w) (Env.get w a)) :=
  (courseEquation step (tagTerm 0 a) w).eqTrans (takeLt 0 _ (index 0 a w)
    (binaryComp getDefault (.proj 2) _ (inputs _ w) (.equation (.proj 2 _)) (data 0 a w)))

def zeroEq (a w : Term n) :
    Proof Δ (.eq (atCode (tagTerm 1 a) w) .zero) := by
  have k := index (Δ := Δ) 1 a w
  exact (courseEquation step _ w).eqTrans (skipLt 1 0 _ k (takeLt 1 _ k (numeralEquation _ 0)))

def succEq (a w : Term n) :
    Proof Δ (.eq (atCode (tagTerm 2 a) w) (.unary .succ (atCode a w))) := by
  have k := index (Δ := Δ) 2 a w
  have u := get (data (Δ := Δ) 2 a w) (bodySmaller _ _)
  have out := (binaryComp .add _ _ _ u (numeralEquation _ 1)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  exact (courseEquation step _ w).eqTrans (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k out)))
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
