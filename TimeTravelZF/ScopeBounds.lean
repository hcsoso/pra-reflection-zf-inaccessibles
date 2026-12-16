import TimeTravelZF.RenameAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def bigger {x y : Term n} (h : Proof Δ (nonzeroTerm (.binary .sub x y))) :
    Proof Δ (Internal.lower x (.unary .succ y)) := by
  refine casesOf (P := Internal.lower y x) (Q := upper y x) (Internal.compare y x) ?_ ?_
  · have le : Proof (Internal.lower y x :: Δ) (Internal.lower y x) := assumeEq
    exact .absurd (.impElim (PRA.under _ h)
      ((mapTwo .sub (.refl x) le.symmEq).eqTrans (subBound _ _)))
  · exact PairRange.strictBound assumeEq

def diffLive {x y : Term n} (h : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (nonzeroTerm (.binary .sub x y)) := by
  have pos := (mapTwo .sub (toUpper h).symmEq (.refl y)).eqTrans (cancelFirst _ _)
  exact liveEq pos.symmEq (.succNotZero _)

def incBound {x y : Term n} (h : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (.unary .succ x) (.unary .succ y)) :=
  fitOfGap ((succAdd y (.binary .sub x y)).eqTrans (mapOne .succ h))

def replaceBound {x y a b : Term n} (hx : Proof Δ (.eq x a)) (hy : Proof Δ (.eq y b))
    (h : Proof Δ (Internal.lower x y)) : Proof Δ (Internal.lower a b) :=
  fitOfGap ((mapTwo .add hy.symmEq (.refl (.binary .sub x y))).eqTrans (h.eqTrans hx))

def capMax {t x y : Term n} (a : Proof Δ (Internal.lower t x))
    (b : Proof Δ (Internal.lower t y)) : Proof Δ (Internal.lower t (larger x y)) := by
  let z := Term.binary .sub y x
  refine casesOf (P := .eq z .zero) (Q := .eq z (.unary .succ (.unary .pred z))) (zeroCases z) ?_ ?_
  · have e : Proof (.eq z .zero :: Δ) (.eq z .zero) := assumeEq
    exact replaceBound (.refl _) ((mapThree .ifZero e (.refl x) (.refl y)).eqTrans
      (zeroBranch _ _)).symmEq (PRA.under _ a)
  · have e : Proof (.eq z (.unary .succ (.unary .pred z)) :: Δ)
        (.eq z (.unary .succ (.unary .pred z))) := assumeEq
    exact replaceBound (.refl _) ((mapThree .ifZero e (.refl x) (.refl y)).eqTrans
      (succBranch _ _ _)).symmEq (PRA.under _ b)

def atLeastOne {x : Term n} (h : Proof Δ (nonzeroTerm x)) :
    Proof Δ (Internal.lower x .one) :=
  fitOfGap ((succAdd .zero (.unary .pred x)).eqTrans
    ((mapOne .succ (zeroAdd _)).eqTrans (Proof.impElim (zeroCases _) h).symmEq))

def positiveOf {x : Term n} (h : Proof Δ (Internal.lower x .one)) : Proof Δ (nonzeroTerm x) :=
  liveEq (subZero _) (diffLive (y := .zero) h)

def slotBound {d x : Term n} (h : Proof Δ (nonzeroTerm (scopeValue d x))) :
    Proof Δ (Internal.lower (.unary .succ d) x) := by
  let t := Term.unary .succ (.unary .succ d)
  have lt := needLive (liveEq (passLive (y := .ternary .ifZero
    (.binary .sub t x) .zero .one) (needLive h)) h)
  exact withinFromSub ((subBoth x (.unary .succ d)).symmEq.eqTrans
    ((mapTwo .sub (.refl _) (bigger lt).symmEq).eqTrans (subBound _ _)))

def scopedBy {d x : Term n} (live : Proof Δ (nonzeroTerm x))
    (le : Proof Δ (Internal.lower (.unary .succ d) x)) :
    Proof Δ (nonzeroTerm (scopeValue d x)) :=
  scopeMake live (diffLive (incBound le))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
