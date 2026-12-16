import TimeTravelZF.TripAgreementOpen

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence
open Rename

def binaryAt (s d x y i j f : Term n) :=
  Formula.conj (matchesAt s d x y i (fst (tl f))) (matchesAt s d x y j (snd (tl f)))

def changeIndex (e : Proof Δ (.eq j t)) (h : Proof Δ (matchesAt s d x y i t)) :
    Proof Δ (matchesAt s d x y i j) := by
  refine .conjIntro (.impIntro ((PRA.under _ e).eqTrans
    (.impElim (.conjLeft (PRA.under _ h)) assumeEq))) (.impIntro ?_)
  have ok := Proof.impElim (.conjRight (PRA.under (Internal.lower i d) h)) assumeEq
  have back := PRA.under (Internal.lower i d) e.symmEq
  exact .conjIntro (replaceBound back (.refl _) (.conjLeft ok))
    (transport (.refl _) (mapTwo getDefault (.refl _) (mapTwo .sub back (.refl _))) (.conjRight ok))

def pairFieldsAt (op : Program 2) (tag : Nat) (lt : tag < 3)
    (L : Proof Δ (matchesAt s (depth k r) x y i (act op k r a)))
    (R : Proof Δ (matchesAt s (depth k r) x y j (act op k r b))) :
    Proof Δ (binaryAt s (depth k r) x y i j (Target.entry op (joinCode tag a b) r k)) := by
  have e := Target.atPair (Δ := Δ) op tag lt a b r k
  have body := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  exact .conjIntro (changeIndex ((mapOne .leftCode body).eqTrans (pairFields.left _ _)) L)
    (changeIndex ((mapOne .rightCode body).eqTrans (pairFields.right _ _)) R)

def liftedPair (tag : Nat) (lt : tag < 3) (w : Term n)
    (L : Proof Δ (matchesAt s (depth k r) x y i a))
    (R : Proof Δ (matchesAt s (depth k r) x y j b)) :
    Proof Δ (binaryAt s (depth k r) x (push w y) i j
      (Target.entry liftIndex (joinCode tag a b) r k)) :=
  pairFieldsAt liftIndex tag lt (liftRight _ _ L) (liftRight _ _ R)

/-- Compare the saved arguments with the actual output fields of the
instantiation program for equality, membership and precedence. -/
def openedPair (tag : Nat) (lt : tag < 3)
    (L : Proof Δ (matchesAt s (.unary .succ (depth k r)) x y i a))
    (R : Proof Δ (matchesAt s (.unary .succ (depth k r)) x y j b))
    (witness : Proof Δ (agrees s w (Env.get y (snd k)))) :
    Proof Δ (binaryAt s (depth k r) (push w x) y i j
      (Target.entry instantiateIndex (joinCode tag a b) r k)) :=
  pairFieldsAt instantiateIndex tag lt (openInstance L witness) (openInstance R witness)
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
