import TimeTravelZF.TripAgreementWalkUnary

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def leftEq (a b : Term n) : Proof Δ (.eq (lhs (joinCode 9 a b)) a) :=
  (mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _)

def rightEq (a b : Term n) : Proof Δ (.eq (rhs (joinCode 9 a b)) b) :=
  (mapOne .rightCode (tailEq _ _)).eqTrans (pairFields.right _ _)

def makeBoth (L : Proof Δ (Internal.lower r (joinCode 9 a b)))
    (R : Proof Δ (Internal.lower t (joinCode 9 c d)))
    (l : Proof Δ (check a r c t u)) (q : Proof Δ (check b r d t u)) :
    Proof Δ (check (joinCode 9 a b) r (joinCode 9 c d) t u) := by
  have one := changeRead (leftEq a b).symmEq (leftEq c d).symmEq
    (insert (simple L R (leftSmaller _ _ _) (leftSmaller _ _ _)) l)
  have two := changeRead (rightEq a b).symmEq (rightEq c d).symmEq
    (insert (simple L R (rightSmaller _ _ _) (rightSmaller _ _ _)) q)
  have tag := headEq (Δ := Δ) (.numeral 9) (pair a b)
  exact make tag (headEq _ _) (by decide) (by decide)
    (.conjIntro (skip tag (by decide)) (.conjIntro
      (.impIntro (.conjIntro (PRA.under _ one) (PRA.under _ two)))
      (.conjIntro (skip tag (by decide)) (skip tag (by decide)))))

def readBoth (L : Proof Δ (Internal.lower r (joinCode 9 a b)))
    (R : Proof Δ (Internal.lower t (joinCode 9 c d)))
    (ok : Proof Δ (check (joinCode 9 a b) r (joinCode 9 c d) t u)) :
    Proof Δ (.conj (check a r c t u) (check b r d t u)) := by
  have h := Proof.impElim (.conjLeft (.conjRight (children ok))) (headEq _ _)
  exact .conjIntro
    (resolve (simple L R (leftSmaller _ _ _) (leftSmaller _ _ _))
      (changeRead (leftEq _ _) (leftEq _ _) (.conjLeft h)))
    (resolve (simple L R (rightSmaller _ _ _) (rightSmaller _ _ _))
      (changeRead (rightEq _ _) (rightEq _ _) (.conjRight h)))
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
