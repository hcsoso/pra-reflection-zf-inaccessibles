import TimeTravelZF.CertificateSessionMinimumBodyClosed
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BodyInduction
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b i r m : Term n}
set_option maxHeartbeats 260000
set_option maxRecDepth 6000

variable {P : Program 2}

def twice (x : Term n) := Term.binary .add x x
def minusTwo (r : Term n) := Term.binary .sub r (.numeral 2)

def baseFit (x : Term n) : Proof Δ (Internal.lower (twice x) x) :=
  fitOfGap (.refl (twice x))

def doubleLe (h : Proof Δ (Internal.lower a b)) :
    Proof Δ (Internal.lower (twice a) (twice b)) := by
  let d := Term.binary .sub a b
  have e : Proof Δ (Internal.lower (.binary .add a b) (twice b)) :=
    fitOfGap (((addAssoc b b d).eqTrans (mapTwo .add (.refl _) h)).eqTrans (addComm b a))
  exact extendBound (fitOfGap ((addAssoc a b d).eqTrans (mapTwo .add (.refl _) h))) e

def doubleStep (h : Proof Δ (Internal.lower r (twice a)))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower r (.unary .succ (.unary .succ (twice b)))) :=
  replaceBound (.refl _) ((succAdd _ _).eqTrans (mapOne .succ (addSucc _ _)))
    (extendBound h (doubleLe lt))

def reduced (r : Term n) :
    Proof Δ (.eq (minusTwo r) (.unary .pred (.unary .pred r))) :=
  (subSucc r .one).eqTrans (mapOne .pred ((subSucc r .zero).eqTrans (mapOne .pred (subZero r))))

def backTwo (h : Proof Δ (Internal.lower r (twice a)))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower (minusTwo r) (twice b)) :=
  replaceBound (reduced r).symmEq (.refl _) (prevAllowance (prevAllowance (doubleStep h lt)))

def backOne (h : Proof Δ (Internal.lower r (twice a)))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower (.unary .pred r) (twice b)) :=
  withinPrev (prevAllowance (doubleStep h lt))

def downKey (h : Proof Δ (Internal.lower r (.unary .succ b))) :
    Proof Δ (Internal.lower (Travel.pair b r)
      (.unary .succ (Travel.pair b (.unary .pred r)))) := by
  have live : Proof Δ (nonzeroTerm r) := by
    refine .impIntro (.impElim (.succNotZero b) ?_)
    have z : Proof (.eq r .zero :: Δ) (.eq r .zero) := assumeEq
    exact endFit ((mapTwo .add (.refl _) (mapTwo .sub z.symmEq (.refl _))).eqTrans
      ((PRA.under _ h).eqTrans z))
  have e := Proof.impElim (zeroCases r) live
  have q := keyCeiling (prevAllowance h)
  have s := mapTwo .mul e e
  exact extendBound (keyFloor (withinPrev h))
    (extendBound (fitOfGap (mapTwo .add s.symmEq (.refl b))) q)

def binaryKey (h : Proof Δ (Internal.lower r (twice a)))
    (lt : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower (Travel.pair a r) (.unary .succ (Travel.pair b (minusTwo r)))) := by
  have first := underBinder (extendBound h (baseFit a)) lt
  have le := extendBound (prevAllowance (doubleStep h lt)) (incBound (baseFit b))
  exact replaceBound (.refl _) (mapOne .succ (mapTwo .pairCode (.refl _) (reduced r).symmEq))
    (extendBound (withinPrev first) (downKey le))

def twiceEq (x : Term n) : Proof Δ (.eq (.binary .mul (.numeral 2) x) (twice x)) :=
  (succMul .one x).eqTrans (mapTwo .add
    ((succMul .zero x).eqTrans ((mapTwo .add (zeroMul x) (.refl _)).eqTrans (zeroAdd x))) (.refl _))

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
