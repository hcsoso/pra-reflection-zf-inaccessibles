import TimeTravelZF.NormalizedRoot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def extendBound {x y z : Term n} (a : Proof Δ (Internal.lower x y))
    (b : Proof Δ (Internal.lower y z)) : Proof Δ (Internal.lower x z) :=
  fitOfGap ((addAssoc z (.binary .sub y z) (.binary .sub x y)).symmEq.eqTrans
    ((mapTwo .add b (.refl _)).eqTrans a))

def withinFromSub {x y : Term n} (h : Proof Δ (.eq (.binary .sub y x) .zero)) :
    Proof Δ (Internal.lower x y) := by
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) assumeEq ?_
  have gt : Proof (upper x y :: Δ) (upper x y) := assumeEq
  have pos := (mapTwo .sub gt.symmEq (.refl x)).eqTrans (cancelFirst _ _)
  exact .absurd (.impElim (.succNotZero _) (pos.symmEq.eqTrans (PRA.under _ h)))

def shrinkBound {x y t : Term n} (le : Proof Δ (Internal.lower x y))
    (lt : Proof Δ (nonzeroTerm (.binary .sub t x))) :
    Proof Δ (nonzeroTerm (.binary .sub t y)) := by
  refine .impIntro ?_
  have h := extendBound (PRA.under (.eq (.binary .sub t y) .zero) le) (withinFromSub assumeEq)
  exact .impElim (PRA.under _ lt) ((mapTwo .sub (.refl t) h.symmEq).eqTrans (subBound _ _))

def larger (x y : Term n) := Term.ternary .ifZero (.binary .sub y x) x y
def joinValue (x y : Term n) :=
  Term.ternary .ifZero x .zero (.ternary .ifZero y .zero (larger x y))

def maxBounds (x y : Term n) : Proof Δ (.conj (Internal.lower (larger x y) x)
    (Internal.lower (larger x y) y)) := by
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) ?_ ?_
  · have le : Proof (Internal.lower x y :: Δ) (Internal.lower x y) := assumeEq
    have z := (mapTwo .sub (.refl y) le.symmEq).eqTrans (subBound _ _)
    have e := (mapThree .ifZero z (.refl x) (.refl y)).eqTrans (zeroBranch _ _)
    exact .conjIntro (fitOfGap ((addZero x).eqTrans e.symmEq)) (fitOfGap (le.eqTrans e.symmEq))
  · have gt : Proof (upper x y :: Δ) (upper x y) := assumeEq
    have pos := (mapTwo .sub gt.symmEq (.refl x)).eqTrans (cancelFirst _ _)
    have e := (mapThree .ifZero pos (.refl x) (.refl y)).eqTrans (succBranch _ _ _)
    exact .conjIntro (fitOfGap (gt.eqTrans e.symmEq)) (fitOfGap ((addZero y).eqTrans e.symmEq))

def scopeMake {d x : Term n} (live : Proof Δ (nonzeroTerm x))
    (lt : Proof Δ (nonzeroTerm (.binary .sub (.unary .succ (.unary .succ d)) x))) :
    Proof Δ (nonzeroTerm (scopeValue d x)) :=
  liveEq ((passLive live).eqTrans (passLive (y := .one) lt)).symmEq (.succNotZero .zero)

def splitBound {d x y : Term n} (h : Proof Δ (nonzeroTerm (scopeValue d (joinValue x y)))) :
    Proof Δ (.conj (nonzeroTerm (scopeValue d x)) (nonzeroTerm (scopeValue d y))) := by
  have join := needLive h
  have first := needLive join
  have firstPass := passLive (y := .ternary .ifZero y .zero (larger x y)) first
  have second := needLive (liveEq firstPass join)
  have eq := firstPass.eqTrans (passLive second)
  let top := Term.unary .succ (.unary .succ d)
  have test := needLive (liveEq (passLive (y := .ternary .ifZero
    (.binary .sub top (joinValue x y)) .zero .one) join) h)
  have lt := liveEq (mapTwo .sub (.refl top) eq) test
  have both := maxBounds (Δ := Δ) x y
  exact .conjIntro (scopeMake first (shrinkBound (.conjLeft both) lt))
    (scopeMake second (shrinkBound (.conjRight both) lt))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
