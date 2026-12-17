import TimeTravelZF.CounterCut
import TimeTravelZF.JoinBound
import TimeTravelZF.ScopeBounds
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

open PairRange

/-- A branch can reserve both scripts' full lengths even on the high
half of square pairing. -/
def pairBudget (x y : Term n) :
    Proof Δ (Internal.lower (.binary .pairCode x y) (.binary .add x y)) := by
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) ?_ ?_
  · have h : Proof (Internal.lower x y :: Δ) (Internal.lower x y) := assumeEq
    exact fitOfGap ((addComm _ (sq x)).eqTrans
      ((addAssoc _ _ _).symmEq.eqTrans (low h).symmEq))
  · have h : Proof (upper x y :: Δ) (upper x y) := assumeEq
    let r := Term.binary .add x (.unary .pred (.binary .sub y x))
    have e := h.symmEq.eqTrans (addSucc _ _)
    have s := (mapTwo .mul e (.refl y)).eqTrans (succMul r y)
    exact fitOfGap ((addComm _ (.binary .mul r y)).eqTrans
      ((mapTwo .add (.refl _) (addComm x y)).eqTrans
        ((addAssoc _ _ _).symmEq.eqTrans ((mapTwo .add s.symmEq (.refl x)).eqTrans
          (high h).symmEq))))

def rightBudget (x y : Term n) :
    Proof Δ (Internal.lower (.binary .pairCode x y) y) :=
  extendBound (pairBudget x y) (fitOfGap (addComm y x))

def addBudget (p : Term n) (ok : Proof Δ (Internal.lower l t)) :
    Proof Δ (Internal.lower (.binary .add l p) (.binary .add t p)) := by
  have e := (addAssoc t p (.binary .sub l t)).eqTrans
    ((mapTwo .add (.refl _) (addComm _ _)).eqTrans ((addAssoc _ _ _).symmEq.eqTrans
      (mapTwo .add ok (.refl p))))
  exact fitOfGap e

def joinBudget (a p : Term n) (ok : Proof Δ (Internal.lower l t)) :
    Proof Δ (Internal.lower (join a l p) (.unary .succ (.binary .add t p))) := by
  have b := extendBound (pairBudget l p) (addBudget p ok)
  have c := extendBound (rightBudget a _) b
  exact replaceBound (nodeEq (.numeral 10) (args a l p)).symmEq (.refl _)
    (incBound (extendBound (rightBudget _ _) c))

/-- An empty stack is absorbing. Only after it is reached may a
proof be padded to the checker's fuel bound. -/
def doneRun (d : Term n) : Proof Δ (.eq (.binary (scriptRun rules) d .one) .one) := by
  let a := Term.binary (scriptRun rules) (.var 0 : Term (n+1)) .one
  have h : Proof Δ ((Formula.eq a .one).instantiate d) := by
    refine eqInd a .one d ?_ ?_
    · simp only [a,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst,Fin.cases_zero]
      exact runZero _ _
    · simp only [a,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst,
        Fin.cases_zero]
      exact (runNext rules _ _).eqTrans ((mapOne (scriptStep rules) assumeEq).eqTrans
        (idle rules .one (predSucc _)))
  simpa only [a,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst,Fin.cases_zero] using h

def pad (ok : Proof Δ (Internal.lower p t))
    (h : Proof Δ (.eq (.binary (scriptRun rules) t s) .one)) :
    Proof Δ (.eq (.binary (scriptRun rules) p s) .one) :=
  (mapTwo (scriptRun rules) ok.symmEq (.refl s)).eqTrans
    ((runAdd rules _ _ _).eqTrans ((mapTwo (scriptRun rules) (.refl _) h).eqTrans (doneRun _)))

def acceptEnd (h : Proof Δ (.eq (.binary (scriptRun rules) p (firstState p .zero)) .one)) :
    Proof Δ (.eq (.unary refuteZF p) .one) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e : Proof Δ (.eq (.unary refuteZF p) (.binary (scriptAccept rules) p .zero)) :=
    binaryComp (scriptAccept rules) (.proj 0) (.zero 1) xs
      (.equation (.proj 0 xs)) (.equation (.zero xs))
  refine e.eqTrans ((acceptEquation _ _ _).eqTrans ((mapOne finalProgram h).eqTrans
    ((finalEquation _).eqTrans ((succBranch _ _ _).eqTrans ?_))))
  exact (mapThree .ifZero (predSucc _) (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

/-- Only the generated left script needs an exact length.
The right script can use the original checker's full budget. -/
def joinAccepted (ok : Proof Δ (.eq (.binary checkZF p a) .one))
    (bound : Proof Δ (Internal.lower l t))
    (left : Proof Δ (.eq (.binary (scriptRun rules) t (entering l a p))
      (firstState p (denied a)))) :
    Proof Δ (.eq (.unary refuteZF (join a l p)) .one) := by
  have facts := proofEnd p a ok
  refine acceptEnd (pad (joinBudget a p bound) ?_)
  exact (runFirst _ _ _).eqTrans
    ((mapTwo (scriptRun rules) (.refl _) (cutStart l p (.conjLeft facts))).eqTrans
      ((runAdd rules _ _ _).eqTrans ((mapTwo (scriptRun rules) (.refl p) left).eqTrans
        (.conjRight facts))))

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
