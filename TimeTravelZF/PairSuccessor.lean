import TimeTravelZF.ReverseInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace PairRange

def low {x y : Term n} (le : Proof Δ (lower x y)) :
    Proof Δ (.eq (.binary .pairCode x y) (.binary .add (.binary .add (sq x) x) y)) := by
  have e := (mapTwo .sub (.refl y) le.symmEq).eqTrans (subBound _ _)
  exact (pairOpen _ _).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def high {x y : Term n} (lt : Proof Δ (upper x y)) :
    Proof Δ (.eq (.binary .pairCode x y) (.binary .add (sq y) x)) := by
  have e := (mapTwo .sub lt.symmEq (.refl x)).eqTrans (cancelFirst _ _)
  exact (pairOpen _ _).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans (succBranch _ _ _))

def antisymm {x y : Term n} (a : Proof Δ (lower x y)) (b : Proof Δ (lower y x)) :
    Proof Δ (.eq x y) :=
  bothSubZero ((mapTwo .sub (.refl x) b.symmEq).eqTrans (subBound _ _))
    ((mapTwo .sub (.refl y) a.symmEq).eqTrans (subBound _ _))

def strictBound {x y : Term n} (a : Proof Δ (upper x y)) :
    Proof Δ (lower y (.unary .succ x)) :=
  withinOf ((succAdd x (.unary .pred (.binary .sub y x))).eqTrans
    ((addSucc _ _).symmEq.eqTrans a))

def diagonal (x : Term n) : Proof Δ (.eq (.binary .pairCode .zero (.unary .succ x))
    (.unary .succ (.binary .pairCode x x))) := by
  have lt := upperOf (Δ := Δ) (zeroAdd (.unary .succ x))
  have e := (low (Δ := Δ) (withinSelf x)).eqTrans (addAssoc _ _ _)
  exact (high lt).eqTrans ((addZero _).eqTrans ((squareNext x).eqTrans (mapOne .succ e.symmEq)))

def edge {x y : Term n} (a : Proof Δ (upper x y)) (b : Proof Δ (lower (.unary .succ x) y)) :
    Proof Δ (.eq (.binary .pairCode y .zero) (.unary .succ (.binary .pairCode x y))) := by
  have e := atBoundary b a
  have lowY := low (Δ := Δ) (withinOf (zeroAdd y))
  exact lowY.eqTrans ((addZero _).eqTrans ((mapTwo .add (.refl _) e).eqTrans
    ((addSucc _ _).eqTrans (mapOne .succ (high a).symmEq))))

def across {x y : Term n} (a : Proof Δ (upper x y)) (b : Proof Δ (upper (.unary .succ x) y)) :
    Proof Δ (.eq (.binary .pairCode (.unary .succ x) y) (.unary .succ (.binary .pairCode x y))) :=
  (high b).eqTrans ((addSucc _ _).eqTrans (mapOne .succ (high a).symmEq))

def up {x y : Term n} (a : Proof Δ (lower x y)) (b : Proof Δ (upper y x)) :
    Proof Δ (.eq (.binary .pairCode x (.unary .succ y)) (.unary .succ (.binary .pairCode x y))) :=
  (low (strictBound b)).eqTrans ((addSucc _ _).eqTrans (mapOne .succ (low a).symmEq))

def reconstruct (p : Term n) :=
  Formula.eq (.binary .pairCode (.unary .leftCode p) (.unary .rightCode p)) p

def ofPair {x y p : Term n} (e : Proof Δ (.eq (.binary .pairCode x y) p)) :
    Proof Δ (reconstruct p) :=
  (mapTwo .pairCode ((mapOne .leftCode e.symmEq).eqTrans (pairFields.left x y))
    ((mapOne .rightCode e.symmEq).eqTrans (pairFields.right x y))).eqTrans e

def nextLow {x y p : Term n} (e : Proof Δ (.eq (.binary .pairCode x y) p))
    (a : Proof Δ (lower x y)) : Proof Δ (reconstruct (.unary .succ p)) := by
  refine casesOf (P := lower y x) (Q := upper y x) (Internal.compare y x) ?_ ?_
  · have eq := antisymm (PRA.under (lower y x) a) assumeEq
    have d := (mapTwo .pairCode (.refl x) eq).eqTrans (PRA.under _ e)
    exact ofPair ((diagonal x).eqTrans (mapOne .succ d))
  · exact ofPair ((up (PRA.under (upper y x) a) assumeEq).eqTrans (mapOne .succ (PRA.under _ e)))

def nextHigh {x y p : Term n} (e : Proof Δ (.eq (.binary .pairCode x y) p))
    (a : Proof Δ (upper x y)) : Proof Δ (reconstruct (.unary .succ p)) := by
  refine casesOf (P := lower (.unary .succ x) y) (Q := upper (.unary .succ x) y)
    (Internal.compare (.unary .succ x) y) ?_ ?_
  · exact ofPair ((edge (PRA.under _ a) assumeEq).eqTrans (mapOne .succ (PRA.under _ e)))
  · exact ofPair ((across (PRA.under _ a) assumeEq).eqTrans (mapOne .succ (PRA.under _ e)))

end PairRange

end TimeTravelZF.Aux.Replay.Numeric.Internal
