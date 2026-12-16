import TimeTravelZF.TripAgreementRenameMap

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open TriggerKeys (keepFirst swapFirst)
open Joint (valid mask maskPush)

def swapZero : Proof Δ (.eq (.binary swapFirst .zero .zero) .one) := by
  let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  unfold swapFirst
  exact takeZero (.proj 0) _ _ ys (.equation (.proj 0 ys)) (numeralEquation ys 1)

def swapOne : Proof Δ (.eq (.binary swapFirst .one .zero) .zero) := by
  let ys : Fin 2 → Term n := Fin.cases .one (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) .one) := .equation (.proj 0 ys)
  unfold swapFirst
  exact takeSucc (.proj 0) _ _ ys (i := .zero) e (takeLt 1 _ e (numeralEquation ys 0))

def swapRest (x : Term n) :
    let z := Term.unary .succ (.unary .succ x)
    Proof Δ (.eq (.binary swapFirst z .zero) (.unary .succ z)) := by
  let z := Term.unary .succ (.unary .succ x)
  let ys : Fin 2 → Term n := Fin.cases z (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) z) := .equation (.proj 0 ys)
  have le := incBound (incBound (fitOfGap (zeroAdd (Δ := Δ) x)))
  have diff := (binaryComp .sub _ _ ys (numeralEquation ys 2) e).eqTrans (Commute.boundZero le)
  unfold swapFirst
  exact takeSucc (.proj 0) _ _ ys (i := .unary .succ x) e
    (takeZero _ _ _ ys diff (unaryComp .succ _ ys e))

def swapReads (a b c y : Term n) :
    Reads swapFirst (push a (push b y)) (push b (push a (push c y))) := by
  intro Γ i
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · exact atIndex assumeEq swapZero ((Env.first _ _).eqTrans
      ((Env.first _ _).symmEq.eqTrans (Env.next _ _ _).symmEq))
  · let j := Term.unary .pred i
    have h : Proof (.eq i (.unary .succ j) :: Γ) (.eq i (.unary .succ j)) := assumeEq
    refine casesOf (P := .eq j .zero) (Q := .eq j (.unary .succ (.unary .pred j))) (zeroCases j) ?_ ?_
    · exact atIndex ((PRA.under _ h).eqTrans (mapOne .succ assumeEq)) swapOne
        ((Env.next _ _ _).eqTrans ((Env.first _ _).eqTrans (Env.first _ _).symmEq))
    · exact atIndex ((PRA.under _ h).eqTrans (mapOne .succ assumeEq)) (swapRest (.unary .pred j))
        ((Env.next _ _ _).eqTrans ((Env.next _ _ _).eqTrans
          ((Env.next _ _ _).symmEq.eqTrans ((Env.next _ _ _).symmEq.eqTrans (Env.next _ _ _).symmEq))))
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
