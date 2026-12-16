import TimeTravelZF.TripAgreementPassReset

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
/-- Install a root comparison at the allowances supplied by a parent
whose binders have not changed the object environment. -/
def install (L : Rename.Room Δ f r u) (R : Proof Δ (Internal.lower t g))
    (C : Context Δ u r s .zero x y) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.check f r g t u) := by
  have D := start (Δ := Δ) s f x y
  have path : Path Δ false (world f s x y) f u r .zero .zero :=
    ⟨.conjIntro (D.state.eqTrans C.state.symmEq)
      (.conjIntro (D.left.eqTrans C.left.symmEq)
        (.conjIntro (D.right.eqTrans C.right.symmEq) (.refl .zero))),
      D.level.eqTrans C.level.symmEq⟩
  exact transfer (Rename.initial _ _) (withinSelf _) L R path old

def negate (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare (tagTerm 8 f) (tagTerm 8 g) s x y) :=
  makeNeg (withinSelf _) (withinSelf _)
    (install ((Rename.initial _ _).below (bodySmaller _ _))
      (withinPrev (bodySmaller _ _)) (start _ _ _ _) old)

def quantifyNumber (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare (tagTerm 11 f) (tagTerm 11 g) s x y) :=
  makeNumber (withinSelf _) (withinSelf _)
    (install ((Rename.initial _ _).below (bodySmaller _ _))
      (withinPrev (bodySmaller _ _)) (start _ _ _ _) old)

def combine (l : Proof Δ (ObjectWalk.compare a c s x y))
    (m : Proof Δ (ObjectWalk.compare b d s x y)) :
    Proof Δ (ObjectWalk.compare (joinCode 9 a b) (joinCode 9 c d) s x y) := by
  have L := Rename.initial (Δ := Δ) (joinCode 9 a b) (pair s (pair x y))
  have C := start (Δ := Δ) s (joinCode 9 a b) x y
  exact makeBoth (withinSelf _) (withinSelf _)
    (install (L.below (leftSmaller _ _ _)) (withinPrev (leftSmaller _ _ _)) C l)
    (install (L.below (rightSmaller _ _ _)) (withinPrev (rightSmaller _ _ _)) C m)
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
