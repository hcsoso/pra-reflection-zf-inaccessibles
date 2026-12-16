import TimeTravelZF.TripAgreementWalkPair

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
variable {P : Formula n} {m₁ m₂ : Nat}

def tooLow (tag : Proof Δ (.eq (hd f) (.numeral m₁))) (lt : m₁ < m₂) :
    Proof Δ (.imp (Internal.lower (hd f) (.numeral m₂)) P) := by
  have hi := toUpper (x := .numeral m₁) (Raise.numeralLe (Δ := Δ) (m₁+1) m₂ lt)
  exact .impIntro (.absurd (incompatible (replaceBound (PRA.under _ tag) (.refl _) assumeEq)
    (PRA.under _ hi)))

def leaf (tag : Proof Δ (.eq (hd f) (.numeral m₁))) (other : Proof Δ (.eq (hd g) (.numeral m₁)))
    (lt : m₁ < 8) (part : Proof Δ (atoms f g r u)) :
    Proof Δ (check f r g t u) :=
  pack (.conjIntro (tag.eqTrans other.symmEq)
    (.conjIntro (replaceBound (.refl _) tag.symmEq (Raise.numeralLe _ _ (by omega)))
      (.conjIntro part (.conjIntro (skip tag (by omega)) (.conjIntro (skip tag (by omega))
        (.conjIntro (skip tag (by omega)) (skip tag (by omega))))))))

def atSlot (u r i j : Term n) :=
  matchesAt (board u) (Rename.depth u r) (saved u) (caller u) i j

def recast (e : Proof Δ (.eq a i)) (h : Proof Δ (.eq b j))
    (ok : Proof Δ (atSlot u r i j)) : Proof Δ (atSlot u r a b) :=
  flip (changeIndex e (flip (changeIndex h ok)))

def leftField (tag : Nat) (i j : Term n) : Proof Δ (.eq (lhs (joinCode tag i j)) i) :=
  (mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _)
def rightField (tag : Nat) (i j : Term n) : Proof Δ (.eq (rhs (joinCode tag i j)) j) :=
  (mapOne .rightCode (tailEq _ _)).eqTrans (pairFields.right _ _)

def makePair (tag : Nat) (lt : tag < 3) (t : Term n)
    (L : Proof Δ (atSlot u r a c)) (R : Proof Δ (atSlot u r b d)) :
    Proof Δ (check (joinCode tag a b) r (joinCode tag c d) t u) := by
  have e := headEq (Δ := Δ) (.numeral tag) (pair a b)
  have left := recast (leftField tag a b) (leftField tag c d) L
  have right := recast (rightField tag a b) (rightField tag c d) R
  exact leaf e (headEq _ _) (by omega)
    (.conjIntro (.impIntro (.conjIntro (PRA.under _ left) (PRA.under _ right)))
      (.conjIntro (tooLow e lt) (skip e (by omega))))

def readPair (tag : Nat) (lt : tag < 3)
    (ok : Proof Δ (check (joinCode tag a b) r (joinCode tag c d) t u)) :
    Proof Δ (.conj (atSlot u r a c) (atSlot u r b d)) := by
  have e := headEq (Δ := Δ) (.numeral tag) (pair a b)
  have h := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (expose ok)))))
    (replaceBound (.refl _) e.symmEq (Raise.numeralLe tag 2 (by omega)))
  exact .conjIntro (recast (leftField tag a b).symmEq (leftField tag c d).symmEq (.conjLeft h))
    (recast (rightField tag a b).symmEq (rightField tag c d).symmEq (.conjRight h))
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
