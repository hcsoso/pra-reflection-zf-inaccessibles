import TimeTravelZF.TripAgreementWalkLeaf

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def makeSingle (tag : Nat) (lo : 3 ≤ tag) (hi : tag ≤ 4) (t : Term n)
    (ok : Proof Δ (atSlot u r a b)) : Proof Δ (check (tagTerm tag a) r (tagTerm tag b) t u) := by
  have e := headEq (Δ := Δ) (.numeral tag) a
  have h := recast (tailEq (.numeral tag) a) (tailEq (.numeral tag) b) ok
  exact leaf e (headEq _ _) (by omega) (.conjIntro (tooHigh e lo)
    (.conjIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ h)))) (skip e (by omega))))

def readSingle (tag : Nat) (lo : 3 ≤ tag) (hi : tag ≤ 4)
    (ok : Proof Δ (check (tagTerm tag a) r (tagTerm tag b) t u)) : Proof Δ (atSlot u r a b) := by
  have e := headEq (Δ := Δ) (.numeral tag) a
  have part := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjRight (expose ok)))))
  have h := Proof.impElim (.impElim part (replaceBound e.symmEq (.refl _) (Raise.numeralLe _ _ lo)))
    (replaceBound (.refl _) e.symmEq (Raise.numeralLe _ _ hi))
  exact recast (tailEq _ _).symmEq (tailEq _ _).symmEq h

def makeRow (m p t : Term n) (ok : Proof Δ (atSlot u r a b)) :
    Proof Δ (check (joinCode 5 m a) r (joinCode 5 p b) t u) := by
  have e := headEq (Δ := Δ) (.numeral 5) (pair m a)
  have h := recast (rightField 5 m a) (rightField 5 p b) ok
  exact leaf e (headEq _ _) (by decide) (.conjIntro (tooHigh e (by decide))
    (.conjIntro (.impIntro (tooHigh (PRA.under _ e) (by decide))) (.impIntro (PRA.under _ h))))

def readRow (ok : Proof Δ (check (joinCode 5 m a) r (joinCode 5 p b) t u)) :
    Proof Δ (atSlot u r a b) := by
  have part := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjRight (expose ok)))))
  exact recast (rightField 5 m a).symmEq (rightField 5 p b).symmEq (.impElim part (headEq _ _))

def makeNumberAtom (tag : Nat) (lo : 5 < tag) (hi : tag < 8) (a r b t u : Term n) :
    Proof Δ (check (tagTerm tag a) r (tagTerm tag b) t u) :=
  leaf (headEq _ _) (headEq _ _) hi (noAtoms _ _ _ (headEq _ _) lo)
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
