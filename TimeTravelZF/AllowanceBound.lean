import TimeTravelZF.RequestDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open PairRange

/-- Use the invariant formula ≤ allowance. On this half of the square
pairing the only exceptional case is the diagonal. -/
def keyFloor {a r : Term n} (h : Proof Δ (Internal.lower r a)) :
    Proof Δ (Internal.lower (.binary .pairCode a r) (.binary .add (sq r) a)) := by
  refine casesOf (P := Internal.lower a r) (Q := upper a r) (Internal.compare a r) ?_ ?_
  · have same := antisymm (PRA.under (Internal.lower a r) h) assumeEq
    have p := (mapTwo .pairCode (.refl a) same).eqTrans (low (withinSelf a))
    have s := mapTwo .mul same same
    exact fitOfGap ((mapTwo .add (mapTwo .add s (.refl a)) (.refl a)).eqTrans p.symmEq)
  · have p : Proof (upper a r :: Δ) (.eq (.binary .pairCode a r) (.binary .add (sq r) a)) :=
      high assumeEq
    exact fitOfGap ((addZero _).eqTrans p.symmEq)

def keyCeiling {a r : Term n} (h : Proof Δ (Internal.lower r a)) :
    Proof Δ (Internal.lower (sq (.unary .succ r)) (.unary .succ (.binary .pairCode a r))) := by
  refine casesOf (P := Internal.lower a r) (Q := upper a r) (Internal.compare a r) ?_ ?_
  · have same := antisymm assumeEq (PRA.under (Internal.lower a r) h)
    have p := (mapTwo .pairCode same (.refl r)).eqTrans
      ((low (withinSelf r)).eqTrans (addAssoc _ _ _))
    exact fitOfGap ((addZero _).eqTrans ((mapOne .succ p).eqTrans (squareNext _).symmEq))
  · have p : Proof (upper a r :: Δ) (.eq (.binary .pairCode a r) (.binary .add (sq r) a)) :=
      high assumeEq
    let d := Term.binary .sub r a
    have s := (addAssoc (sq r) a d).eqTrans (mapTwo .add (.refl _) (PRA.under (upper a r) h))
    have eq := (mapTwo .add p (.refl (.binary .add d r))).eqTrans
      ((addAssoc _ _ _).symmEq.eqTrans ((mapTwo .add s (.refl r)).eqTrans (addAssoc _ _ _)))
    exact fitOfGap ((succAdd _ _).eqTrans ((mapOne .succ eq).eqTrans (squareNext _).symmEq))

def toUpper {x y : Term n} (h : Proof Δ (Internal.lower y (.unary .succ x))) :
    Proof Δ (upper x y) :=
  upperOf ((addSucc x (.binary .sub y (.unary .succ x))).eqTrans ((succAdd _ _).symmEq.eqTrans h))

def sameLevel {a b r : Term n} (h : Proof Δ (Internal.lower r a))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower (.binary .pairCode a r) (.unary .succ (.binary .pairCode b r))) := by
  have p := high (toUpper (extendBound h lt))
  let d := Term.binary .sub a (.unary .succ b)
  have eq := (mapTwo .add ((mapOne .succ p).eqTrans (addSucc _ _).symmEq) (.refl d)).eqTrans
    ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) lt))
  exact extendBound (keyFloor h) (fitOfGap eq)

def prevAllowance {b r : Term n} (h : Proof Δ (Internal.lower r (.unary .succ b))) :
    Proof Δ (Internal.lower (.unary .pred r) b) := by
  let d := Term.binary .sub r (.unary .succ b)
  exact fitOfGap ((predSucc (.binary .add b d)).symmEq.eqTrans
    (mapOne .pred ((succAdd _ _).symmEq.eqTrans h)))

def underBinder {a b r : Term n} (h : Proof Δ (Internal.lower r a))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower (.binary .pairCode a r)
      (.unary .succ (.binary .pairCode b (.unary .pred r)))) := by
  have hr := extendBound h lt
  have pred := prevAllowance hr
  have live : Proof Δ (Script.Scan.nonzeroTerm r) := by
    refine .impIntro (.impElim (.succNotZero b) ?_)
    have z : Proof (.eq r .zero :: Δ) (.eq r .zero) := assumeEq
    exact endFit ((mapTwo .add (.refl _) (mapTwo .sub z.symmEq (.refl _))).eqTrans
      ((PRA.under _ hr).eqTrans z))
  have e := Proof.impElim (zeroCases _) live
  have sqEq := mapTwo .mul e e
  have mid := fitOfGap (mapTwo .add sqEq.symmEq (.refl a))
  exact extendBound (keyFloor h) (extendBound mid (keyCeiling pred))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
