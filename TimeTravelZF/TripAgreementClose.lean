import TimeTravelZF.TripAgreementBridge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def closePath (l : Proof Δ (Internal.lower d (.unary .succ i)))
    (mid : Proof Δ (Internal.lower d (.unary .succ k)))
    (r : Proof Δ (Internal.lower d (.unary .succ j)))
    (a : Proof Δ (mem g (pair i k))) (b : Proof Δ (mem g (pair k j))) :
    Proof Δ (mem (.binary Diagram.closeEdges d g) (pair i j)) := by
  have via := connect (through l mid a k) (through mid r b k)
  have next : Proof Δ (invariant d g i j (.unary .succ k)) :=
    .conjIntro l (.conjIntro r (changeMem (Grid.advance _ _ _) (edge l r via)))
  have done := continueAt next (.binary .sub d (.unary .succ k))
  exact changeMem ((closeEq _ _).eqTrans
    (mapTwo (.recNat Grid.base Grid.step) mid.symmEq (.refl _))) (.conjRight (.conjRight done))

def satPath (down : Term n) (l : Proof Δ (Internal.lower d (.unary .succ i)))
    (mid : Proof Δ (Internal.lower d (.unary .succ k)))
    (r : Proof Δ (Internal.lower d (.unary .succ j)))
    (a : Proof Δ (passes glue (pair i k) g)) (b : Proof Δ (passes glue (pair k j) g)) :
    Proof Δ (mem (fst (sat d g down)) (pair i j)) :=
  changeMem (satEq _ _ _) (closePath l mid r (edge l mid a) (edge mid r b))

def satSingle (down : Term n) (l : Proof Δ (Internal.lower d (.unary .succ i)))
    (r : Proof Δ (Internal.lower d (.unary .succ j))) (a : Proof Δ (passes glue (pair i j) g)) :
    Proof Δ (mem (fst (sat d g down)) (pair i j)) :=
  changeMem ((satEq _ _ _).eqTrans (closeEq _ _)) (through l r (edge l r a) d)

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
