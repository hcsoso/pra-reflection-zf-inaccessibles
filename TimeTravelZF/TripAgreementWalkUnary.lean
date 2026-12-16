import TimeTravelZF.TripAgreementWalkCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def makeNeg (L : Proof Δ (Internal.lower r (tagTerm 8 a)))
    (R : Proof Δ (Internal.lower t (tagTerm 8 z)))
    (child : Proof Δ (check a r z t u)) : Proof Δ (check (tagTerm 8 a) r (tagTerm 8 z) t u) := by
  have part := changeRead (tailEq (.numeral 8) a).symmEq (tailEq (.numeral 8) z).symmEq
    (insert (simple L R (bodySmaller _ _) (bodySmaller _ _)) child)
  exact make (headEq (.numeral 8) a) (headEq (.numeral 8) z) (by decide) (by decide)
    (.conjIntro (.impIntro (PRA.under _ part)) (.conjIntro (skip (headEq (.numeral 8) a) (by decide))
      (.conjIntro (skip (headEq (.numeral 8) a) (by decide)) (skip (headEq (.numeral 8) a) (by decide)))))

def readNeg (L : Proof Δ (Internal.lower r (tagTerm 8 a)))
    (R : Proof Δ (Internal.lower t (tagTerm 8 z)))
    (ok : Proof Δ (check (tagTerm 8 a) r (tagTerm 8 z) t u)) : Proof Δ (check a r z t u) := by
  have part := Proof.impElim (.conjLeft (children ok)) (headEq (.numeral 8) a)
  exact resolve (simple L R (bodySmaller _ _) (bodySmaller _ _))
    (changeRead (tailEq _ _) (tailEq _ _) part)

def makeObject (L : Proof Δ (Internal.lower r (tagTerm 10 a)))
    (R : Proof Δ (Internal.lower t (tagTerm 10 z)))
    (child : Proof Δ (check a (.unary .pred r) z (.unary .pred t) u)) : Proof Δ (check (tagTerm 10 a) r (tagTerm 10 z) t u) := by
  have part := changeRead (tailEq (.numeral 10) a).symmEq (tailEq (.numeral 10) z).symmEq
    (insert (deeper L R (bodySmaller _ _) (bodySmaller _ _)) child)
  exact make (headEq (.numeral 10) a) (headEq (.numeral 10) z) (by decide) (by decide)
    (.conjIntro (skip (headEq (.numeral 10) a) (by decide)) (.conjIntro (skip (headEq (.numeral 10) a) (by decide))
      (.conjIntro (.impIntro (PRA.under _ part)) (skip (headEq (.numeral 10) a) (by decide)))))

def readObject (L : Proof Δ (Internal.lower r (tagTerm 10 a)))
    (R : Proof Δ (Internal.lower t (tagTerm 10 z)))
    (ok : Proof Δ (check (tagTerm 10 a) r (tagTerm 10 z) t u)) : Proof Δ (check a (.unary .pred r) z (.unary .pred t) u) := by
  have part := Proof.impElim (.conjLeft (.conjRight (.conjRight (children ok)))) (headEq (.numeral 10) a)
  exact resolve (deeper L R (bodySmaller _ _) (bodySmaller _ _))
    (changeRead (tailEq _ _) (tailEq _ _) part)

def makeNumber (L : Proof Δ (Internal.lower r (tagTerm 11 a)))
    (R : Proof Δ (Internal.lower t (tagTerm 11 z)))
    (child : Proof Δ (check a r z t u)) : Proof Δ (check (tagTerm 11 a) r (tagTerm 11 z) t u) := by
  have part := changeRead (tailEq (.numeral 11) a).symmEq (tailEq (.numeral 11) z).symmEq
    (insert (simple L R (bodySmaller _ _) (bodySmaller _ _)) child)
  exact make (headEq (.numeral 11) a) (headEq (.numeral 11) z) (by decide) (by decide)
    (.conjIntro (skip (headEq (.numeral 11) a) (by decide)) (.conjIntro (skip (headEq (.numeral 11) a) (by decide))
      (.conjIntro (skip (headEq (.numeral 11) a) (by decide)) (.impIntro (PRA.under _ part)))))

def readNumber (L : Proof Δ (Internal.lower r (tagTerm 11 a)))
    (R : Proof Δ (Internal.lower t (tagTerm 11 z)))
    (ok : Proof Δ (check (tagTerm 11 a) r (tagTerm 11 z) t u)) : Proof Δ (check a r z t u) := by
  have part := Proof.impElim (.conjRight (.conjRight (.conjRight (children ok)))) (headEq (.numeral 11) a)
  exact resolve (simple L R (bodySmaller _ _) (bodySmaller _ _))
    (changeRead (tailEq _ _) (tailEq _ _) part)
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
