import TimeTravelZF.TripAgreementJointScope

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
def carryEdge (a d u v j z : Term n) (h : Proof Δ (agrees s x y)) :
    Proof Δ (agrees (result s a d u v j z) (plus (width u) x) (plus (width u) y)) := by
  have l := Proof.conjLeft h
  have q := Proof.conjLeft (Proof.conjRight h)
  have E := Proof.conjRight (Proof.conjRight h)
  have e := (countTrip (Δ := Δ) s a d u v j z).symmEq
  exact .conjIntro (replaceBound e (.refl _) (offset _ l))
    (.conjIntro (replaceBound e (.refl _) (offset _ q))
      (.conjIntro (carrySame _ _ _ _ _ _ l q (.conjLeft E)) (carrySame _ _ _ _ _ _ q l (.conjRight E))))

def frozenEdge (t a d v j z : Term n) (h : Proof Δ (agrees s x y)) :
    Proof Δ (agrees (result t a d (snd s) v j z) x y) := by
  have l := Proof.conjLeft h
  have q := Proof.conjLeft (Proof.conjRight h)
  have E := Proof.conjRight (Proof.conjRight h)
  have e := (countTrip (Δ := Δ) t a d (snd s) v j z).symmEq
  exact .conjIntro (replaceBound e (.refl _) (oldBound t l))
    (.conjIntro (replaceBound e (.refl _) (oldBound t q))
      (.conjIntro (keepSame _ _ _ _ _ _ l q (.conjLeft E)) (keepSame _ _ _ _ _ _ q l (.conjRight E))))

def drawEdge (N a k : Term n) (h : Proof Δ (agrees s x y)) :
    Proof Δ (agrees (output N s a k) x y) := by
  have l := Proof.conjLeft h
  have q := Proof.conjLeft (Proof.conjRight h)
  have E := Proof.conjRight (Proof.conjRight h)
  have L := drawSame (s := s) (i := x) (j := y) N a k (.conjIntro l (.conjIntro q (.conjLeft E)))
  have R := drawSame (s := s) (i := y) (j := x) N a k (.conjIntro q (.conjIntro l (.conjRight E)))
  exact .conjIntro (.conjLeft L) (.conjIntro (.conjLeft (.conjRight L))
    (.conjIntro (.conjRight (.conjRight L)) (.conjRight (.conjRight R))))

def carryAt (a b u v k z : Term n) (old : Proof Δ (matchesAt s d x y i j))
    (guard : Proof Δ (matchesAt probe d (mask x) (mask y) i j)) :
    Proof Δ (matchesAt (result s a b u v k z) d (shift x (width u)) (shift y (width u)) i j) := by
  refine .conjIntro (.conjLeft old) (.impIntro ?_)
  let P := Internal.lower i d
  have h := Proof.impElim (.conjRight (PRA.under P old)) assumeEq
  have scope := Proof.impElim (.conjRight (PRA.under P guard)) assumeEq
  have actual := forced (.conjRight scope)
  have l := present (Proof.conjLeft actual)
  have q := present (Proof.conjRight actual)
  exact .conjIntro (.conjLeft h) (Occurrence.transport (Rows.shifted _ (.refl _) l)
    (Rows.shifted _ (.refl _) q) (carryEdge a b u v k z (.conjRight h)))
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
