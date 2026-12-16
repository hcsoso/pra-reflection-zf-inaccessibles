import TimeTravelZF.ScopeBounds

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan ArityProgram

def arity (a : Term n) := Term.unary setArity a
def fitsAt (d a : Term n) := nonzeroTerm (.binary scopedZF d a)

def toValue {d a : Term n} (h : Proof Δ (fitsAt d a)) :
    Proof Δ (nonzeroTerm (scopeValue d (arity a))) :=
  liveEq (scopeOpen d a _ (.refl _)) h

def formJoin {d a b : Term n} (x : Proof Δ (fitsAt d a)) (y : Proof Δ (fitsAt d b)) :
    Proof Δ (fitsAt d (sourceJoin a b)) := by
  have l := toValue x
  have r := toValue y
  have h := needLive l
  have k := needLive r
  have e := (passLive (y := .ternary .ifZero (arity b) .zero (larger (arity a) (arity b))) h).eqTrans
    (passLive k)
  have live := positiveOf (extendBound (Proof.conjLeft (maxBounds _ (arity b))) (atLeastOne h))
  have le := capMax (slotBound l) (slotBound r)
  exact liveEq (scopeOpen d _ _ ((joinArity a b).eqTrans e)).symmEq (scopedBy live le)

def bindHigh {d x : Term n} (h : Proof Δ (nonzeroTerm (scopeValue (.unary .succ d) x)))
    (le : Proof Δ (Internal.lower x (.unary .succ .one))) :
    Proof Δ (nonzeroTerm (scopeValue d (boundArity x))) := by
  have z := (mapTwo .sub (.refl (.unary .succ .one)) le.symmEq).eqTrans (subBound _ _)
  have e := (mapThree .ifZero z (.refl (.unary .pred x)) (.refl x)).eqTrans (zeroBranch _ _)
  have eq := Proof.impElim (zeroCases _) (needLive h)
  have pos := positiveOf (prevAllowance le)
  have fit := prevAllowance (replaceBound (.refl _) eq (slotBound h))
  have fit' := replaceBound (predSucc _) e.symmEq fit
  exact scopedBy (liveEq e.symmEq pos) fit'

def bindLow {d x : Term n} (h : Proof Δ (nonzeroTerm (scopeValue (.unary .succ d) x)))
    (lt : Proof Δ (upper x (.unary .succ .one))) :
    Proof Δ (nonzeroTerm (scopeValue d (boundArity x))) := by
  have s := (mapTwo .sub lt.symmEq (.refl x)).eqTrans (cancelFirst _ _)
  have e := (mapThree .ifZero s (.refl (.unary .pred x)) (.refl x)).eqTrans (succBranch _ _ _)
  have le := replaceBound (predSucc _) (.refl _) (prevAllowance (PairRange.strictBound lt))
  have limit := atLeastOne (Proof.succNotZero (Δ := Δ) d)
  exact scopedBy (liveEq e.symmEq (needLive h))
    (replaceBound (.refl _) e.symmEq (extendBound limit le))

def formExists {d a : Term n} (h : Proof Δ (fitsAt (.unary .succ d) a)) :
    Proof Δ (fitsAt d (existsCode a)) := by
  have v := toValue h
  refine liveEq (scopeOpen d _ _ (existsArity a)).symmEq ?_
  exact casesOf (P := Internal.lower (arity a) (.unary .succ .one))
    (Q := upper (arity a) (.unary .succ .one)) (Internal.compare _ _)
    (bindHigh (PRA.under _ v) assumeEq) (bindLow (PRA.under _ v) assumeEq)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
