import TimeTravelZF.TripAgreementWalkOther

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def changeBoard (e : Proof Δ (.eq s t)) (ok : Proof Δ (agrees s x y)) : Proof Δ (agrees t x y) := by
  have p := mapOne .rightCode e
  have len := mapOne Lists.size (mapOne .leftCode p)
  have gr := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode p.symmEq))
  exact .conjIntro (replaceBound len (.refl _) (.conjLeft ok))
    (.conjIntro (replaceBound len (.refl _) (.conjLeft (.conjRight ok)))
      (.conjIntro ((mapTwo Lists.member gr (.refl _)).eqTrans (.conjLeft (.conjRight (.conjRight ok))))
        ((mapTwo Lists.member gr (.refl _)).eqTrans (.conjRight (.conjRight (.conjRight ok))))))

def changeContext (es : Proof Δ (.eq s t)) (ed : Proof Δ (.eq d k))
    (ex : Proof Δ (.eq x a)) (ey : Proof Δ (.eq y b)) (ok : Proof Δ (matchesAt s d x y i j)) :
    Proof Δ (matchesAt t k a b i j) := by
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · have h : Proof (upper i k :: Δ) (upper i k) := assumeEq
    exact .impElim (.conjLeft (PRA.under _ ok))
      (toUpper (replaceBound (PRA.under _ ed.symmEq) (.refl _) (PairRange.strictBound h)))
  · have h : Proof (Internal.lower i k :: Δ) (Internal.lower i k) := assumeEq
    have e := PRA.under (Internal.lower i k) ed
    have f := Proof.impElim (.conjRight (PRA.under _ ok)) (replaceBound (.refl _) e.symmEq h)
    exact .conjIntro (replaceBound (.refl _) e (.conjLeft f))
      (changeBoard (PRA.under _ es) (Occurrence.transport
        (mapTwo getDefault (PRA.under _ ex) (mapTwo .sub (.refl _) e))
        (mapTwo getDefault (PRA.under _ ey) (mapTwo .sub (.refl _) e)) (.conjRight f)))

structure Context (Δ : List (Formula n)) (u r s d x y : Term n) where
  state : Proof Δ (.eq (board u) s)
  level : Proof Δ (.eq (Rename.depth u r) d)
  left : Proof Δ (.eq (saved u) x)
  right : Proof Δ (.eq (caller u) y)

def start (s r x y : Term n) : Context Δ (world r s x y) r s .zero x y := by
  have tail := pairFields.right (Γ := Δ) r (pair s (pair x y))
  have args := (mapOne .rightCode tail).eqTrans (pairFields.right _ _)
  exact ⟨(mapOne .leftCode tail).eqTrans (pairFields.left _ _),
    (mapTwo .sub (pairFields.left _ _) (.refl r)).eqTrans (diffSelf r),
    (mapOne .leftCode args).eqTrans (pairFields.left _ _),
    (mapOne .rightCode args).eqTrans (pairFields.right _ _)⟩

def Context.take (C : Context Δ u r s d x y) (h : Proof Δ (atSlot u r i j)) :
    Proof Δ (matchesAt s d x y i j) :=
  changeContext C.state C.level C.left C.right h

def Context.give (C : Context Δ u r s d x y) (h : Proof Δ (matchesAt s d x y i j)) :
    Proof Δ (atSlot u r i j) :=
  changeContext C.state.symmEq C.level.symmEq C.left.symmEq C.right.symmEq h
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
