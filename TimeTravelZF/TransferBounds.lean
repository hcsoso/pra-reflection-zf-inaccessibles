import TimeTravelZF.MatchLaunch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Transfer
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (prepend offset selectP relationP atSlots compareWith)
open Raise (Bound plus)

variable {s t p c : Program 2} {extra : Program 3} {m i j : Nat}
variable {xs : Fin 2 → Term n} {x y a b g d : Term n}

def predBound (x : Term n) : Proof Δ (Internal.lower x (.unary .pred x)) := by
  refine Match.byFlag x ?_ ?_
  · have e : Proof (.eq x .zero :: Δ) (.eq x .zero) := assumeEq
    exact replaceBound e.symmEq ((mapOne .pred e).eqTrans predZero).symmEq (withinSelf _)
  · have e : Proof (.eq x (.unary .succ (.unary .pred x)) :: Δ)
        (.eq x (.unary .succ (.unary .pred x))) := assumeEq
    exact withinPrev (replaceBound e.symmEq (.refl _) (withinSelf _))

def offsetBound (m : Nat) : Bound (offset m) m := by
  intro n Γ x b
  exact replaceBound (.refl _) (Align.offsetEq m x b).symmEq (withinSelf _)

def prependBound (hi : i ≤ m) (h : Bound s m) : Bound (prepend i s) m := by
  intro n Γ x b
  have l := extendBound (Raise.pad (Δ := Γ) x m) (Raise.numeralLe _ _ hi)
  have r := extendBound (Raise.addRight m (predBound (Δ := Γ) x)) (h _ b)
  exact replaceBound (.refl _) (Align.prependEq i s x b).symmEq (Raise.choiceBound x l r)

def selectBound (hi : i ≤ m) : Bound (selectP i m) m :=
  prependBound hi (offsetBound m)

def relationBound (hi : i ≤ m) (hj : j ≤ m) : Bound (relationP i j m) m :=
  prependBound hi (selectBound hj)

def atMap (s : Program 2) (a : Term n) := Term.binary (formulaRename s) a .zero

def slotsEq (s : Program 2) (e : Proof Δ (.eq (.app p xs) a)) :
    Proof Δ (.eq (.app (atSlots s p) xs) (atMap s a)) :=
  binaryComp (formulaRename s) _ _ xs e (numeralEquation xs 0)

def coords (xs : Fin 2 → Term n) :
    Proof Δ (.eq (.app (constNat 2 (Coding.pair 1 0)) xs) (.binary .pairCode .one .zero)) := by
  have sq := (mulSucc (Δ := Δ) .one .zero).eqTrans
    ((mapTwo .add (mulZero _) (.refl _)).eqTrans (zeroAdd _))
  have e := (PairRange.low (Δ := Δ) (fitOfGap (zeroAdd .one))).eqTrans
    ((addZero _).eqTrans ((mapTwo .add sq (.refl .one)).eqTrans (numeralSum 1 1)))
  exact (numeralEquation xs 2).eqTrans e.symmEq

end TreeScan.Transfer
end TimeTravelZF.Aux.Replay.Numeric.Internal
