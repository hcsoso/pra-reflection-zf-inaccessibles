import TimeTravelZF.TripAgreementJointBoard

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
def neg (h : Proof Δ (valid (tagTerm 8 f) (tagTerm 8 g) s x y)) :
    Proof Δ (valid f g s x y) :=
  .conjIntro (Pass.underNeg (.conjLeft h)) (Pass.underNeg (.conjRight h))

def number (h : Proof Δ (valid (tagTerm 11 f) (tagTerm 11 g) s x y)) :
    Proof Δ (valid f g s x y) :=
  .conjIntro (Pass.underNumber (.conjLeft h)) (Pass.underNumber (.conjRight h))

def both (h : Proof Δ (valid (joinCode 9 a b) (joinCode 9 c d) s x y)) :
    Proof Δ (.conj (valid a c s x y) (valid b d s x y)) := by
  have old := Pass.underBoth (Proof.conjLeft h)
  have guard := Pass.underBoth (Proof.conjRight h)
  exact .conjIntro (.conjIntro (.conjLeft old) (.conjLeft guard))
    (.conjIntro (.conjRight old) (.conjRight guard))

def join (l : Proof Δ (valid a c s x y)) (r : Proof Δ (valid b d s x y)) :
    Proof Δ (valid (joinCode 9 a b) (joinCode 9 c d) s x y) :=
  .conjIntro (Pass.combine (.conjLeft l) (.conjLeft r)) (Pass.combine (.conjRight l) (.conjRight r))

def copyAndOpen (a d u v j z : Term n)
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s x y))
    (wit : Proof Δ (agrees s i k)) :
    Proof Δ (valid f g (result s a d u v j z) (shift (push i x) (width u)) (shift (push k y) (width u))) := by
  have h := enter (copy a d u v j z old) (carryEdge a d u v j z wit)
  exact .conjIntro (Pass.bindings (shiftCons _ _ _) (shiftCons _ _ _) (.conjLeft h))
    (shiftScope _ (openScope _ _ (.conjRight old)))

def frozenOpen (t a d v j z : Term n)
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s p q))
    (l : Proof Δ (validAt (count s) x)) (mid : Proof Δ (validAt (count t) w))
    (r : Proof Δ (validAt (count t) y)) (live : Proof Δ (Travel.slot (history d) x w))
    (down : Proof Δ (mem (pastDown (snd s)) (pair x j))) (hit : Proof Δ (same t w y)) :
    Proof Δ (valid f g (result t a d (snd s) v j z) (push x p) (push (plus (count s) y) q)) :=
  enter (.conjIntro (freeze t a d v j z (.conjLeft old)) (.conjRight old))
    (memberAgree a v z l mid r live down hit)
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
