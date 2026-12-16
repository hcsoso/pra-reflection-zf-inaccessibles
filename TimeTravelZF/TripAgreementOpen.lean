import TimeTravelZF.TripAgreementSubstitute

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence

def older (a x : Term n) (hi : Proof Δ (Internal.lower i (.unary .succ d))) :
    Proof Δ (.eq (Env.get x (index i (.unary .succ d))) (Env.get (push a x) (index i d))) := by
  have e := (mapTwo .sub hi.symmEq (.refl d)).eqTrans
    ((mapTwo .sub ((succAdd _ _).eqTrans (addSucc _ _).symmEq) (.refl d)).eqTrans (cancelFirst _ _))
  exact (Env.next _ _ _).symmEq.eqTrans (mapTwo getDefault (.refl _) e.symmEq)

def newest (a x : Term n) (e : Proof Δ (.eq i d)) :
    Proof Δ (.eq a (Env.get (push a x) (index i d))) :=
  (Env.first _ _).symmEq.eqTrans (mapTwo getDefault (.refl _)
    ((mapTwo .sub e (.refl _)).eqTrans (diffSelf d)).symmEq)

def freeAfter (ok : Proof Δ (matchesAt s (.unary .succ d) x y i j))
    (new : Proof Δ (agrees s a b)) (lo : Proof Δ (Internal.lower i d)) :
    Proof Δ (.conj (Internal.lower j d)
      (agrees s (Env.get (push a x) (index i d)) (Env.get (push b y) (index j d)))) := by
  refine casesOf (P := Internal.lower i (.unary .succ d)) (Q := upper i (.unary .succ d))
    (Internal.compare _ _) ?_ ?_
  · have hi : Proof (Internal.lower i (.unary .succ d) :: Δ)
        (Internal.lower i (.unary .succ d)) := assumeEq
    have h := Proof.impElim (.conjRight (PRA.under _ ok)) hi
    exact .conjIntro (withinPrev (.conjLeft h)) (transport (older a x hi)
      (older b y (.conjLeft h)) (.conjRight h))
  · have lt : Proof (upper i (.unary .succ d) :: Δ) (upper i (.unary .succ d)) := assumeEq
    have e := Proof.impElim (.conjLeft (PRA.under _ ok)) lt
    have atD := PairRange.antisymm (PRA.under _ lo) (Inst.strip (PairRange.strictBound lt))
    exact .conjIntro (replaceBound e.symmEq (.refl _) (PRA.under _ lo))
      (transport (newest a x atD) (newest b y (e.eqTrans atD)) (PRA.under _ new))

/-- Open one enclosing object binder. A deeper bound reference stays
bound, the boundary reference reads the witness, and an older free
reference skips the newly prepended slot. -/
def openOne (ok : Proof Δ (matchesAt s (.unary .succ d) x y i j))
    (new : Proof Δ (agrees s a b)) :
    Proof Δ (matchesAt s d (push a x) (push b y) i j) := by
  refine .conjIntro (.impIntro ?_) (.impIntro (freeAfter (PRA.under _ ok) (PRA.under _ new) assumeEq))
  have h : Proof (upper i d :: Δ) (upper i d) := assumeEq
  exact .impElim (.conjLeft (PRA.under _ ok))
    (toUpper (withinPrev (incBound (PairRange.strictBound h))))

def openInstance (ok : Proof Δ (matchesAt s (.unary .succ d) x y i j))
    (new : Proof Δ (agrees s a (Env.get y b))) :
    Proof Δ (matchesAt s d (push a x) y i (renameAt instantiateIndex d b j)) :=
  instantiateRight (openOne ok new)
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
