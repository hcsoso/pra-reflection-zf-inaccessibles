import TimeTravelZF.TripAgreementWalkContext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def Context.bind (C : Context Δ u r s d x y) (cap : Proof Δ (Internal.lower (fst u) r))
    (live : Proof Δ (nonzeroTerm r)) : Context Δ u (.unary .pred r) s (.unary .succ d) x y :=
  ⟨C.state,(Rename.descendDepth cap live).eqTrans (mapOne .succ C.level),C.left,C.right⟩

def atZero (h : Proof Δ (matchesAt s .zero x y i j)) :
    Proof Δ (agrees s (Env.get x i) (Env.get y j)) := by
  have e := Proof.impElim (.conjRight h) (fitOfGap (zeroAdd i))
  exact Occurrence.transport (mapTwo getDefault (.refl _) (subZero _))
    (mapTwo getDefault (.refl _) (subZero _)) (.conjRight e)

def fromZero (h : Proof Δ (agrees s (Env.get x i) (Env.get y j))) :
    Proof Δ (matchesAt s .zero x y i j) :=
  .conjIntro (.impIntro (.absurd (incompatible (fitOfGap (zeroAdd _)) assumeEq)))
    (.impIntro (.conjIntro (fitOfGap (zeroAdd _)) (PRA.under _ (Occurrence.transport
      (mapTwo getDefault (.refl _) (subZero _).symmEq)
      (mapTwo getDefault (.refl _) (subZero _).symmEq) h))))

def pairIntro (tag : Nat) (lt : tag < 3)
    (l : Proof Δ (agrees s (Env.get x a) (Env.get y c)))
    (q : Proof Δ (agrees s (Env.get x b) (Env.get y d))) :
    Proof Δ (compare (joinCode tag a b) (joinCode tag c d) s x y) := by
  have C := start (Δ := Δ) s (joinCode tag a b) x y
  exact makePair tag lt _ (C.give (fromZero l)) (C.give (fromZero q))

def pairElim (tag : Nat) (lt : tag < 3)
    (h : Proof Δ (compare (joinCode tag a b) (joinCode tag c d) s x y)) :
    Proof Δ (.conj (agrees s (Env.get x a) (Env.get y c)) (agrees s (Env.get x b) (Env.get y d))) := by
  have C := start (Δ := Δ) s (joinCode tag a b) x y
  have p := readPair tag lt h
  exact .conjIntro (atZero (C.take (.conjLeft p))) (atZero (C.take (.conjRight p)))

/-- The same syntactic membership code under different bindings cannot
pass if the right-hand arguments are inequivalent on the current board. -/
def rejectMember (i : Term n) (ne : Proof Δ (same s (Env.get x j) (Env.get y j)).neg) :
    Proof Δ (compare (joinCode 1 i j) (joinCode 1 i j) s x y).neg := by
  refine .impIntro ?_
  have h := pairElim (Δ := compare (joinCode 1 i j) (joinCode 1 i j) s x y :: Δ)
    (a := i) (b := j) (c := i) (d := j) (s := s) (x := x) (y := y) 1 (by decide)
    (.logical (.premise .zero))
  exact .impElim (PRA.under _ ne) (.conjLeft (.conjRight (.conjRight (.conjRight h))))
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
