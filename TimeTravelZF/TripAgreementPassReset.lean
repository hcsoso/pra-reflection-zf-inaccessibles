import TimeTravelZF.TripAgreementPassInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Pass
variable {opening : Bool}
def reset (L : Rename.Room Δ f r u) (R : Proof Δ (Internal.lower t g))
    (C : Context Δ u r s .zero x y) (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (ObjectWalk.compare f g s x y) := by
  have D := start (Δ := Δ) s f x y
  have path : Path Δ false u r (world f s x y) f .zero .zero :=
    ⟨.conjIntro (C.state.eqTrans D.state.symmEq)
      (.conjIntro (C.left.eqTrans D.left.symmEq)
        (.conjIntro (C.right.eqTrans D.right.symmEq) (.refl .zero))),
      C.level.eqTrans D.level.symmEq⟩
  exact transfer L R (Rename.initial _ _) (withinSelf _) path old

def openAt (L : Rename.Room Δ f r u) (R : Proof Δ (Internal.lower t g))
    (C : Context Δ u r s .one x y) (old : Proof Δ (ObjectWalk.check f r g t u))
    (wit : Proof Δ (agrees s a b)) :
    Proof Δ (ObjectWalk.compare f g s (push a x) (push b y)) := by
  have D := start (Δ := Δ) s f (push a x) (push b y)
  have path : Path Δ true u r (world f s (push a x) (push b y)) f a b :=
    ⟨.conjIntro (C.state.eqTrans D.state.symmEq)
      (.conjIntro ((mapTwo .nodeCode (.refl a) C.left).eqTrans D.left.symmEq)
        (.conjIntro ((mapTwo .nodeCode (.refl b) C.right).eqTrans D.right.symmEq)
          (changeBoard C.state.symmEq wit))),
      C.level.eqTrans (mapOne .succ D.level.symmEq)⟩
  exact transfer L R (Rename.initial _ _) (withinSelf _) path old

def underObject (old : Proof Δ (ObjectWalk.compare (tagTerm 10 f) (tagTerm 10 g) s x y))
    (wit : Proof Δ (agrees s a b)) :
    Proof Δ (ObjectWalk.compare f g s (push a x) (push b y)) := by
  have L := Rename.initial (Δ := Δ) (tagTerm 10 f) (pair s (pair x y))
  have lt := bodySmaller (Δ := Δ) (.numeral 10) f
  have live := positiveOf (extendBound lt (incBound (fitOfGap (zeroAdd _))))
  have C := (start (Δ := Δ) s (tagTerm 10 f) x y).bind L.cap live
  exact openAt (L.bind lt) (prevAllowance (bodySmaller _ _)) C
    (readObject (withinSelf _) (withinSelf _) old) wit

def underNumber (old : Proof Δ (ObjectWalk.compare (tagTerm 11 f) (tagTerm 11 g) s x y)) :
    Proof Δ (ObjectWalk.compare f g s x y) :=
  reset ((Rename.initial _ _).below (bodySmaller _ _)) (withinPrev (bodySmaller _ _))
    (start _ _ _ _) (readNumber (withinSelf _) (withinSelf _) old)

def underNeg (old : Proof Δ (ObjectWalk.compare (tagTerm 8 f) (tagTerm 8 g) s x y)) :
    Proof Δ (ObjectWalk.compare f g s x y) :=
  reset ((Rename.initial _ _).below (bodySmaller _ _)) (withinPrev (bodySmaller _ _))
    (start _ _ _ _) (readNeg (withinSelf _) (withinSelf _) old)

def underBoth (old : Proof Δ (ObjectWalk.compare (joinCode 9 a b) (joinCode 9 c d) s x y)) :
    Proof Δ (.conj (ObjectWalk.compare a c s x y) (ObjectWalk.compare b d s x y)) := by
  have h := readBoth (withinSelf _) (withinSelf _) old
  have L := Rename.initial (Δ := Δ) (joinCode 9 a b) (pair s (pair x y))
  have C := start (Δ := Δ) s (joinCode 9 a b) x y
  exact .conjIntro (reset (L.below (leftSmaller _ _ _)) (withinPrev (leftSmaller _ _ _)) C (.conjLeft h))
    (reset (L.below (rightSmaller _ _ _)) (withinPrev (rightSmaller _ _ _)) C (.conjRight h))
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
