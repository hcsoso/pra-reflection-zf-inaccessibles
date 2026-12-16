import TimeTravelZF.TripAgreementJointInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
/-- A synthetic test input. The only accepted graph edge is (1,1).
An absent binding reads zero, whereas a present binding is marked 1. -/
def dots2 {n : Nat} : Term n := push .zero (push .zero .zero)
def edges {n : Nat} : Term n := push (pair .one .one) .zero
def probe {n : Nat} : Term n := pair .zero (pair dots2 (pair (pair edges .zero) .zero))
def mask (x : Term n) := mapped (.proj 1) x .one
def inScope (f g x y : Term n) := ObjectWalk.compare f g probe (mask x) (mask y)

def graphEq : Proof Δ (.eq (graph probe) edges) := by
  have e := pairFields.right (Γ := Δ) (Term.zero (n := n)) (pair dots2 (pair (pair edges .zero) .zero))
  have b := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have c := (mapOne .leftCode b).eqTrans (pairFields.left _ _)
  exact (mapOne .leftCode c).eqTrans (pairFields.left _ _)

def probeOne : Proof Δ (agrees probe .one .one) := by
  have e := pairFields.right (Γ := Δ) (Term.zero (n := n)) (pair dots2 (pair (pair edges .zero) .zero))
  have ds := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have len := (mapOne Lists.size ds).eqTrans ((sizeCons _ _).eqTrans
    (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))))
  have bound := replaceBound len.symmEq (.refl _) (withinSelf _)
  have edge := changeMem (graphEq (Δ := Δ)) (memHead _ _)
  exact .conjIntro bound (.conjIntro bound (.conjIntro edge edge))

def forced (h : Proof Δ (agrees probe x y)) :
    Proof Δ (.conj (.eq x .one) (.eq y .one)) := by
  have edge := changeMem (graphEq (Δ := Δ)).symmEq (.conjLeft (.conjRight (.conjRight h)))
  have eq : Proof Δ (.eq (pair .one .one) (pair x y)) :=
    splitMem edge (.impIntro assumeEq) (.impIntro (.absurd (.impElim (nilFalse _) assumeEq)))
  exact .conjIntro ((pairFields.left _ _).symmEq.eqTrans
    ((mapOne .leftCode eq.symmEq).eqTrans (pairFields.left _ _)))
    ((pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode eq.symmEq).eqTrans (pairFields.right _ _)))

def marked (h : Proof Δ (inRange x i)) : Proof Δ (.eq (Env.get (mask x) i) .one) :=
  (Inputs.value (mappedSlot (.proj 1) .one (available h))).eqTrans (.equation (.proj 1 _))

def present (h : Proof Δ (.eq (Env.get (mask x) i) .one)) : Proof Δ (inRange x i) := by
  have live : Proof Δ (nonzeroTerm (drop i x)) := by
    refine .impIntro (.impElim (.succNotZero .zero) ?_)
    have e : Proof (.eq (drop i x) .zero :: Δ) (.eq (drop i x) .zero) := assumeEq
    have empty := (dropMapped (.proj 1) x .one i).eqTrans
      ((mapTwo (Lists.transform (.proj 1)) e (.refl .one)).eqTrans (mappedNil _ _))
    exact (PRA.under _ h.symmEq).eqTrans (Env.atSuffix empty)
  exact Grid.inside (cellSlot (PairRange.nonempty live).symmEq)
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
