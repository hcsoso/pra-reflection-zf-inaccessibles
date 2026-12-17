import TimeTravelZF.TripAgreementDiagonalCompile

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

/-- The increase of the width under a witness is paid for by one of
the two copies of the physical address. Both pair coordinates decrease. -/
def reserve (x d : Term n) := plus x (plus x d)
def key (x d : Term n) := pair x (reserve x d)

def addRight (a : Term n) (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (Internal.lower (plus x a) (.unary .succ (plus y a))) :=
  replaceBound (addComm a x) (mapOne .succ (addComm a y)) (Grid.offset a lt)

def less (d : Term n) (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (Internal.lower (key x d) (.unary .succ (key y d))) :=
  Compare.smaller lt (extendBound (withinPrev (addRight (plus x d) lt))
    (Grid.offset y (addRight d lt)))

def deeper (d : Term n) (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (Internal.lower (key x d) (.unary .succ (key y (.unary .succ d)))) :=
  Compare.smaller lt (extendBound (addRight (plus x d) lt)
    (replaceBound (.refl _) (mapOne .succ ((addSucc y (plus y d)).symmEq.eqTrans
      (mapTwo .add (.refl y) (addSucc y d).symmEq))) (Grid.offset y (addRight d lt) |> incBound)))

def extract (x d : Term n) :
    Proof Δ (.eq (.binary .sub (.binary .sub (snd (key x d)) (fst (key x d))) (fst (key x d))) d) := by
  have l := pairFields.left (Γ := Δ) x (reserve x d)
  have r := pairFields.right (Γ := Δ) x (reserve x d)
  exact (mapTwo .sub ((mapTwo .sub r l).eqTrans (cancelFirst x (plus x d))) l).eqTrans
    (cancelFirst x d)
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
