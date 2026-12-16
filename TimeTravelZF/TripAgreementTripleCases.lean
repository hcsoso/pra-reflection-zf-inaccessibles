import TimeTravelZF.TripAgreementTripleAtoms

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

open Pass (smallerBody smallerLeft smallerRight)
variable (H : Frame Δ f r g t h p u v a b w)
include H

def Frame.case8 (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (access f r h p w (tl f) r (tl h) p) := by
  have other := H.other.symmEq.eqTrans tag
  have mid := H.tag.symmEq.eqTrans tag
  have A := Proof.impElim (.conjLeft (children H.A)) tag
  have B := Proof.impElim (.conjLeft (children H.B)) other
  have C := Proof.impElim (.conjLeft (children H.C)) tag
  have D := Proof.impElim (.conjLeft (children H.D)) other
  exact H.child (smallerBody (m := 7) tag) (smallerBody (m := 7) mid)
    (smallerBody (m := 7) other) A B C D

def Frame.case9 (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (access f r h p w (lhs f) r (lhs h) p) (access f r h p w (rhs f) r (rhs h) p)) := by
  have other := H.other.symmEq.eqTrans tag
  have mid := H.tag.symmEq.eqTrans tag
  have A := Proof.impElim (.conjLeft (.conjRight (children H.A))) tag
  have B := Proof.impElim (.conjLeft (.conjRight (children H.B))) other
  have C := Proof.impElim (.conjLeft (.conjRight (children H.C))) tag
  have D := Proof.impElim (.conjLeft (.conjRight (children H.D))) other
  exact .conjIntro (H.child (smallerLeft tag) (smallerLeft mid) (smallerLeft other)
    (.conjLeft A) (.conjLeft B) (.conjLeft C) (.conjLeft D))
    (H.child (smallerRight tag) (smallerRight mid) (smallerRight other)
      (.conjRight A) (.conjRight B) (.conjRight C) (.conjRight D))

def Frame.case10 (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (access f r h p w (tl f) (.unary .pred r) (tl h) (.unary .pred p)) := by
  have other := H.other.symmEq.eqTrans tag
  have mid := H.tag.symmEq.eqTrans tag
  have A := Proof.impElim (.conjLeft (.conjRight (.conjRight (children H.A)))) tag
  have B := Proof.impElim (.conjLeft (.conjRight (.conjRight (children H.B)))) other
  have C := Proof.impElim (.conjLeft (.conjRight (.conjRight (children H.C)))) tag
  have D := Proof.impElim (.conjLeft (.conjRight (.conjRight (children H.D)))) other
  exact H.binder (smallerBody (m := 9) tag) (smallerBody (m := 9) mid)
    (smallerBody (m := 9) other) A B C D

def Frame.case11 (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (access f r h p w (tl f) r (tl h) p) := by
  have other := H.other.symmEq.eqTrans tag
  have mid := H.tag.symmEq.eqTrans tag
  have A := Proof.impElim (.conjRight (.conjRight (.conjRight (children H.A)))) tag
  have B := Proof.impElim (.conjRight (.conjRight (.conjRight (children H.B)))) other
  have C := Proof.impElim (.conjRight (.conjRight (.conjRight (children H.C)))) tag
  have D := Proof.impElim (.conjRight (.conjRight (.conjRight (children H.D)))) other
  exact H.child (smallerBody (m := 10) tag) (smallerBody (m := 10) mid)
    (smallerBody (m := 10) other) A B C D

def Frame.run : Proof Δ (ObjectWalk.check f r h p w) :=
  pack (.conjIntro H.other (.conjIntro (.conjLeft (.conjRight (expose H.A)))
    (.conjIntro H.atoms (.conjIntro (.impIntro ((H.weaken _).case8 assumeEq))
      (.conjIntro (.impIntro ((H.weaken _).case9 assumeEq))
        (.conjIntro (.impIntro ((H.weaken _).case10 assumeEq)) (.impIntro ((H.weaken _).case11 assumeEq))))))))
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
