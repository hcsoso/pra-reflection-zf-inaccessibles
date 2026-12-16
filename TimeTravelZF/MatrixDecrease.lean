import TimeTravelZF.MatrixRow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

open PairRange

def squareBound (h : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (sq x) (sq y)) :=
  fitOfGap ((squareSum y (.binary .sub x y)).symmEq.eqTrans (mapTwo .mul h h))

def floors (a b : Term n) : Proof Δ (.conj
    (Internal.lower (.binary .pairCode a b) (sq a))
    (Internal.lower (.binary .pairCode a b) (sq b))) := by
  refine casesOf (P := Internal.lower a b) (Q := upper a b) (Internal.compare a b) ?_ ?_
  · have h : Proof (Internal.lower a b :: Δ) (Internal.lower a b) := assumeEq
    have f := fitOfGap ((addAssoc (sq a) a b).symmEq.eqTrans (low h).symmEq)
    exact .conjIntro f (extendBound f (squareBound h))
  · have h : Proof (upper a b :: Δ) (upper a b) := assumeEq
    have f := fitOfGap (high h).symmEq
    exact .conjIntro (extendBound f (squareBound (fitOfGap h))) f

def ceilingLeft (h : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (sq (.unary .succ x)) (.unary .succ (.binary .pairCode x y))) := by
  let d := Term.binary .sub x y
  have gap := (mapTwo .add (low h) (.refl d)).eqTrans
    ((addAssoc _ _ _).eqTrans ((mapTwo .add (.refl _) h).eqTrans (addAssoc _ _ _)))
  exact fitOfGap ((succAdd _ _).eqTrans ((mapOne .succ gap).eqTrans (squareNext x).symmEq))

/-- Both coordinates may use either projection of the parent. This lets
negation reverse the children without reversing the designated indices. -/
def belowPair (hx : Proof Δ (Internal.lower (.binary .pairCode a b) (sq (.unary .succ x))))
    (hy : Proof Δ (Internal.lower (.binary .pairCode a b) (sq (.unary .succ y)))) :
    Proof Δ (Internal.lower (.binary .pairCode a b) (.unary .succ (.binary .pairCode x y))) := by
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) ?_ ?_
  · exact extendBound (PRA.under _ hx) (ceilingLeft assumeEq)
  · have h : Proof (upper x y :: Δ) (upper x y) := assumeEq
    exact extendBound (PRA.under _ hy) (keyCeiling (fitOfGap h))

def smaller (hx : Proof Δ (Internal.lower a (.unary .succ x)))
    (hy : Proof Δ (Internal.lower b (.unary .succ y))) :
    Proof Δ (Internal.lower (.binary .pairCode a b) (.unary .succ (.binary .pairCode x y))) :=
  belowPair (extendBound (.conjLeft (floors a b)) (squareBound hx))
    (extendBound (.conjRight (floors a b)) (squareBound hy))

def reversed (hx : Proof Δ (Internal.lower a (.unary .succ x)))
    (hy : Proof Δ (Internal.lower b (.unary .succ y))) :
    Proof Δ (Internal.lower (.binary .pairCode a b) (.unary .succ (.binary .pairCode y x))) :=
  belowPair (extendBound (.conjRight (floors a b)) (squareBound hy))
    (extendBound (.conjLeft (floors a b)) (squareBound hx))

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
