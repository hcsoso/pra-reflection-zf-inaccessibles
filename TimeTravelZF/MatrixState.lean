import TimeTravelZF.MatrixReads

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def envP : Program 3 := .proj 2
def coords := leftCode.apply₁ envP
def offset := sub.apply₂ (rightCode.apply₁ envP) Rename.remaining
def current := pairCode.apply₂ (add.apply₂ (leftCode.apply₁ coords) offset)
  (add.apply₂ (rightCode.apply₁ coords) offset)
def stateP := pairCode.apply₂ current Rename.original

structure Position (Δ : List (Formula n)) (x y m r i j : Term n) where
  cap : Proof Δ (Internal.lower m r)
  left : Proof Δ (.eq (shift x m r) i)
  right : Proof Δ (.eq (shift y m r) j)

variable {m i j : Term n}

def stateEq (pos : Position Δ x y m r i j) (a b : Term n) :
    Proof Δ (.eq (.app stateP (args a b r (key x y m))) (state i j a b)) := by
  let xs := args a b r (key x y m)
  have e : Proof Δ (.eq (.app envP xs) (key x y m)) := .equation (.proj 2 xs)
  have c := (unaryComp .leftCode _ xs e).eqTrans (pairFields.left _ _)
  have u := (unaryComp .leftCode _ xs c).eqTrans (pairFields.left _ _)
  have v := (unaryComp .rightCode _ xs c).eqTrans (pairFields.right _ _)
  have bound := (unaryComp .rightCode _ xs e).eqTrans (pairFields.right _ _)
  have d := binaryComp .sub _ _ xs bound (allowance _ _ _ _)
  exact binaryComp .pairCode _ _ xs (binaryComp .pairCode _ _ xs
    ((binaryComp .add _ _ xs u d).eqTrans pos.left)
    ((binaryComp .add _ _ xs v d).eqTrans pos.right)) (src _ _ _ _)

def initial (x y m : Term n) : Position Δ x y m m x y := by
  have z := (mapTwo .sub (Δ := Δ) (.refl m) (addZero m).symmEq).eqTrans (subBound _ _)
  exact ⟨withinSelf _,(mapTwo .add (.refl x) z).eqTrans (addZero x),
    (mapTwo .add (.refl y) z).eqTrans (addZero y)⟩

def descend (pos : Position Δ x y m r i j) (live : Proof Δ (nonzeroTerm r)) :
    Position Δ x y m (.unary .pred r) (.unary .succ i) (.unary .succ j) := by
  have diff := Rename.descendDepth pos.cap live
  have e := Proof.impElim (zeroCases r) live
  have gap := (addSucc (.unary .pred r) .zero).eqTrans
    ((mapOne .succ (addZero _)).eqTrans e.symmEq)
  exact ⟨extendBound pos.cap (fitOfGap gap),
    (mapTwo .add (.refl x) diff).eqTrans ((addSucc _ _).eqTrans (mapOne .succ pos.left)),
    (mapTwo .add (.refl y) diff).eqTrans ((addSucc _ _).eqTrans (mapOne .succ pos.right))⟩

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
