import TimeTravelZF.TripAgreementReverseFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Reverse
open Pass (smallerBody smallerLeft smallerRight)
variable (H : Frame Δ f r g t u v)
include H

def Frame.atoms : Proof Δ (ObjectWalk.atoms g f t v) := by
  have atom := Proof.conjLeft (Proof.conjRight (Proof.conjRight (expose H.old)))
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro (.impIntro ?_)) (.impIntro ?_))
  · let P := Internal.lower (.numeral 2) (hd g)
    have h := Proof.impElim (PRA.under P (.conjLeft atom))
      (replaceBound (.refl _) (PRA.under P H.tag.symmEq) assumeEq)
    exact .conjIntro ((H.weaken P).slot (.conjLeft h)) ((H.weaken P).slot (.conjRight h))
  · let P := Internal.lower (hd g) (.numeral 3)
    let Q := Internal.lower (.numeral 4) (hd g)
    have h := Proof.impElim (PRA.under P (.conjLeft (.conjRight atom)))
      (replaceBound (PRA.under P H.tag.symmEq) (.refl _) assumeEq)
    exact ((H.weaken P).weaken Q).slot (.impElim (PRA.under Q h)
      (replaceBound (.refl _) (PRA.under Q (PRA.under P H.tag.symmEq)) assumeEq))
  · let P := Formula.eq (hd g) (.numeral 5)
    exact (H.weaken P).slot (.impElim (PRA.under P (.conjRight (.conjRight atom)))
      ((PRA.under P H.tag).eqTrans assumeEq))

def Frame.both (tag : Proof Δ (.eq (hd g) (.numeral 9))) :
    Proof Δ (.conj (access g t f r v (lhs g) t (lhs f) r)
      (access g t f r v (rhs g) t (rhs f) r)) := by
  have other := H.tag.eqTrans tag
  have old := Proof.impElim (.conjLeft (.conjRight (children H.old))) other
  exact .conjIntro (H.child (smallerLeft other) (smallerLeft tag) (.conjLeft old))
    (H.child (smallerRight other) (smallerRight tag) (.conjRight old))

def Frame.neg (tag : Proof Δ (.eq (hd g) (.numeral 8))) :
    Proof Δ (access g t f r v (tl g) t (tl f) r) := by
  have other := H.tag.eqTrans tag
  exact H.child (smallerBody (m := 7) other) (smallerBody (m := 7) tag)
    (.impElim (.conjLeft (children H.old)) other)

def Frame.object (tag : Proof Δ (.eq (hd g) (.numeral 10))) :
    Proof Δ (access g t f r v (tl g) (.unary .pred t) (tl f) (.unary .pred r)) := by
  have other := H.tag.eqTrans tag
  exact H.binder (smallerBody (m := 9) other) (smallerBody (m := 9) tag)
    (.impElim (.conjLeft (.conjRight (.conjRight (children H.old)))) other)

def Frame.number (tag : Proof Δ (.eq (hd g) (.numeral 11))) :
    Proof Δ (access g t f r v (tl g) t (tl f) r) := by
  have other := H.tag.eqTrans tag
  exact H.child (smallerBody (m := 10) other) (smallerBody (m := 10) tag)
    (.impElim (.conjRight (.conjRight (.conjRight (children H.old)))) other)

def Frame.run : Proof Δ (ObjectWalk.check g t f r v) :=
  pack (.conjIntro H.tag.symmEq (.conjIntro
    (replaceBound (.refl _) H.tag (.conjLeft (.conjRight (expose H.old))))
    (.conjIntro H.atoms (.conjIntro (.impIntro ((H.weaken _).neg assumeEq))
      (.conjIntro (.impIntro ((H.weaken _).both assumeEq))
        (.conjIntro (.impIntro ((H.weaken _).object assumeEq)) (.impIntro ((H.weaken _).number assumeEq))))))))
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
