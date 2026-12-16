import TimeTravelZF.TripAgreementTrackSplice

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Triple
variable {E : Formula n}

open Joint (probe mask forced probeOne)
def bound (A : Proof Δ (matchesAt s d x y i j)) (B : Proof Δ (matchesAt t d w y l j))
    (hi : Proof Δ (upper i d)) : Proof Δ (.eq l i) := by
  have e := Proof.impElim (.conjLeft A) hi
  have high := toUpper (replaceBound (.refl _) (mapOne .succ e.symmEq) (PairRange.strictBound hi))
  exact (Proof.impElim (.conjLeft (Occurrence.flip B)) high).eqTrans e

def scopeSlot (A : Proof Δ (matchesAt probe d (mask x) (mask y) i j))
    (B : Proof Δ (matchesAt probe d (mask w) (mask y) l j)) :
    Proof Δ (matchesAt probe d (mask x) (mask w) i l) := by
  let P := Internal.lower i d
  have left := Proof.impElim (.conjRight (PRA.under P A)) assumeEq
  have right := Proof.impElim (.conjRight (PRA.under P (Occurrence.flip B))) (.conjLeft left)
  exact .conjIntro (.impIntro (bound (PRA.under _ A) (PRA.under _ B) assumeEq))
    (.impIntro (.conjIntro (.conjLeft right)
      (Occurrence.transport (Proof.conjLeft (forced (.conjRight left))).symmEq
        (Proof.conjRight (forced (.conjRight right))).symmEq probeOne)))

def slot (b k z : Term n) (rows : Proof Δ (Mixed.exactRows s u a v h x m))
    (A : Proof Δ (matchesAt s d m y i j)) (B : Proof Δ (matchesAt s d w y l j))
    (C : Proof Δ (matchesAt probe d (mask x) (mask y) i j))
    (D : Proof Δ (matchesAt probe d (mask w) (mask y) l j)) :
    Proof Δ (matchesAt (result s a b u v k z) d x (shift w (width u)) i l) := by
  let P := Internal.lower i d
  have left := Proof.impElim (.conjRight (PRA.under P A)) assumeEq
  have scope := Proof.impElim (.conjRight (PRA.under P (scopeSlot C D))) assumeEq
  have used := forced (.conjRight scope)
  have link := Mixed.meet (PRA.under P rows) (Joint.present (.conjLeft used)) (.conjRight left)
  have arg := Proof.impElim (.conjRight (PRA.under P B)) (.conjLeft scope)
  exact .conjIntro (.impIntro (bound (PRA.under _ A) (PRA.under _ B) assumeEq))
    (.impIntro (.conjIntro (.conjLeft scope) (Occurrence.transport (.refl _)
      (Rows.shifted _ (.refl _) (Joint.present (.conjRight used)))
      (Track.Batch.splice b k z link (.conjRight arg)))))
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
