import TimeTravelZF.TripAgreementSlotNested

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace SlotMap
variable {op : Program 2}

/-- Transfer the right occurrence without inferring index equality from
equality of the two readings. Bound slots remain literal. -/
def forward (ok : Proof Δ (reads op m k b x y)) (le : Proof Δ (Internal.lower m j))
    (old : Proof Δ (matchesAt s d w x i j)) :
    Proof Δ (matchesAt s d w y i (renameAt op (plus d k) b j)) := by
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · have e := Proof.impElim (Proof.conjLeft (PRA.under (upper i d) old)) assumeEq
    exact (mapThree (underBinders op) e (.refl _) (.refl _)).eqTrans (bound op b k assumeEq)
  · let P := Internal.lower i d
    have h := Proof.impElim (Proof.conjRight (PRA.under P old)) assumeEq
    have out := freeRead (PRA.under P ok) (PRA.under P le) (.conjLeft h)
    exact .conjIntro (.conjLeft out) (Occurrence.transport (.refl _) (.conjRight out) (.conjRight h))

def backward (ok : Proof Δ (reads op m k b x y)) (le : Proof Δ (Internal.lower m j))
    (old : Proof Δ (matchesAt s d w y i (renameAt op (plus d k) b j))) :
    Proof Δ (matchesAt s d w x i j) := by
  have rev := Occurrence.flip old
  apply Occurrence.flip
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · let P := upper j d
    have e := bound (Δ := P :: Δ) (j := j) (d := d) op b k assumeEq
    have lt := toUpper (replaceBound (.refl _) (mapOne .succ e.symmEq)
      (PairRange.strictBound (Δ := P :: Δ) (x := j) (y := d) assumeEq))
    exact (Proof.impElim (Proof.conjLeft (PRA.under P rev)) lt).eqTrans e
  · let P := Internal.lower j d
    have out := freeRead (d := d) (PRA.under P ok) (PRA.under P le) assumeEq
    have h := Proof.impElim (Proof.conjRight (PRA.under P rev)) (.conjLeft out)
    exact .conjIntro (.conjLeft h)
      (Occurrence.transport (Proof.conjRight out).symmEq (.refl _) (.conjRight h))

end SlotMap
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
