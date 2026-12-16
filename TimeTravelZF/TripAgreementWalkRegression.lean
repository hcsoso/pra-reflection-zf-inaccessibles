import TimeTravelZF.TripAgreementWalkInstance

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
/-- In ∃v. v ∈ x the index 0 is bound. Index 1 is the first saved
argument, even when the two formula codes are literally identical. -/
def exampleBody {n : Nat} : Term n := joinCode 1 .zero .one
def exampleFormula {n : Nat} : Term n := tagTerm 10 exampleBody

def firstFree (h : Proof Δ (matchesAt s .one x y .one .one)) :
    Proof Δ (agrees s (Env.get x .zero) (Env.get y .zero)) :=
  Occurrence.transport (mapTwo getDefault (.refl _) (diffSelf .one))
    (mapTwo getDefault (.refl _) (diffSelf .one))
    (.conjRight (.impElim (.conjRight h) (withinSelf .one)))

def exampleContext (s x y : Term n) :
    Context Δ (world exampleFormula s x y) (.unary .pred exampleFormula) s .one x y := by
  have hi := bodySmaller (Δ := Δ) (.numeral 10) (exampleBody (n := n))
  have live := positiveOf (extendBound hi (incBound (fitOfGap (zeroAdd _))))
  exact (start _ _ _ _).bind
    (replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _)) live

def exampleElim (h : Proof Δ (compare exampleFormula exampleFormula s x y)) :
    Proof Δ (agrees s (Env.get x .zero) (Env.get y .zero)) := by
  have body := readObject (withinSelf _) (withinSelf _) h
  have args := readPair 1 (by decide) body
  exact firstFree ((exampleContext _ _ _).take (.conjRight args))

def rejectUnderBinder (ne : Proof Δ (same s (Env.get x .zero) (Env.get y .zero)).neg) :
    Proof Δ (compare exampleFormula exampleFormula s x y).neg :=
  .impIntro (.impElim (PRA.under _ ne) (.conjLeft (.conjRight (.conjRight
    (exampleElim (s := s) (x := x) (y := y) (.logical (.premise .zero)))))))

def boundZero (s x y : Term n) : Proof Δ (matchesAt s .one x y .zero .zero) :=
  .conjIntro (.impIntro (.refl _)) (.impIntro (.absurd (incompatible assumeEq
    (toUpper (withinSelf .one)))))

def exampleIntro (h : Proof Δ (agrees s (Env.get x .zero) (Env.get y .zero))) :
    Proof Δ (compare exampleFormula exampleFormula s x y) := by
  have C := exampleContext (Δ := Δ) s x y
  have free1 : Proof Δ (matchesAt s .one x y .one .one) :=
    .conjIntro (.impIntro (.refl _)) (.impIntro (.conjIntro (withinSelf .one)
      (PRA.under _ (Occurrence.transport (mapTwo getDefault (.refl _) (diffSelf .one).symmEq)
        (mapTwo getDefault (.refl _) (diffSelf .one).symmEq) h))))
  exact makeObject (withinSelf _) (withinSelf _)
    (makePair 1 (by decide) _ (C.give (boundZero _ _ _)) (C.give free1))
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
