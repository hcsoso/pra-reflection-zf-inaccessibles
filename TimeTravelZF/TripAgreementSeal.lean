import TimeTravelZF.TripAgreementTrigger

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

/-- The member uses the lower edge from the mark history. The other
coordinates use the shared index in the two key histories. -/
def memberAgree (a v z : Term n)
    (l : Proof Δ (validAt (width u) x)) (mid : Proof Δ (validAt (count s) w))
    (r : Proof Δ (validAt (count s) y))
    (live : Proof Δ (slot (history d) x w)) (down : Proof Δ (mem (pastDown u) (pair x j)))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (agrees (result s a d u v j z) x (plus (width u) y)) := by
  have e := (countTrip (Δ := Δ) s a d u v j z).symmEq
  refine .conjIntro (replaceBound e (.refl _) (oldBound s l))
    (.conjIntro (replaceBound e (.refl _) (offset _ r))
      (.conjIntro (memberSame a v z l mid r live down hit) ?_))
  exact changeMem (pasteEq _ _ _ _ _ _ _) (satPath _ (offset _ r) (offset _ mid) (oldBound s l)
    (reverse (liveEdge a d u v j hit)) (reverse (catRight _ (lowerHit l live down))))

namespace Rows
open Inputs

def prepend (i : Term n) (tail : Proof Δ (done s g a b)) (head : Proof Δ (agrees s x y)) :
    Proof Δ (done s (push i g) (push x a) (push y b)) :=
  Inputs.extend tail (encode (before := false) head)

def changeCaller (e : Proof Δ (.eq y t)) (h : Proof Δ (done s g x y)) :
    Proof Δ (done s g x t) := by
  have eq := mapTwo .pairCode (.refl (positions s .zero .zero .zero))
    (mapTwo .pairCode (.refl g) (mapTwo .pairCode (.refl x) e.symmEq))
  exact .conjIntro (.conjLeft h)
    (.conjIntro ((mapOne Lists.size e.symmEq).eqTrans (.conjLeft (.conjRight h)))
      ((mapTwo (Inputs.check (Inputs.inspect (test false))) (.refl _) eq).eqTrans
        (.conjRight (.conjRight h))))

def openSeal (z : Term n) (tail : Proof Δ (pending s u a v g p q))
    (l : Proof Δ (validAt (width u) x)) (mid : Proof Δ (validAt (count s) w))
    (r : Proof Δ (validAt (count s) y))
    (live : Proof Δ (Travel.slot (history d) x w)) (down : Proof Δ (mem (pastDown u) (pair x j)))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (done (result s a d u v j z) (push x g) (push x p) (shift (push y q) (width u))) :=
  changeCaller (shiftCons _ _ _).symmEq (prepend x (deliver d j z tail)
    (memberAgree a v z l mid r live down hit))
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
