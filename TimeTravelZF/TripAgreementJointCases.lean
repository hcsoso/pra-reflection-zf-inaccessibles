import TimeTravelZF.TripAgreementJointFrame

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
open Pass (smallerBody smallerLeft smallerRight)
variable (H : Frame Δ f r g t u v w)
include H

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) := .conjLeft (expose H.A)

def Frame.single {m : Nat} (tag : Proof Δ (.eq (hd f) (.numeral (m+1))))
    (l : Proof Δ (access f r g t u (tl f) r (tl g) t))
    (q : Proof Δ (access f r g t v (tl f) r (tl g) t)) :
    Proof Δ (access f r g t w (tl f) r (tl g) t) :=
  H.child (smallerBody tag) (smallerBody (H.tag.symmEq.eqTrans tag)) l q

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (access f r g t w (lhs f) r (lhs g) t)
      (access f r g t w (rhs f) r (rhs g) t)) := by
  have other := H.tag.symmEq.eqTrans tag
  have l := Proof.impElim (.conjLeft (.conjRight (children H.A))) tag
  have q := Proof.impElim (.conjLeft (.conjRight (children H.B))) tag
  exact .conjIntro (H.child (smallerLeft tag) (smallerLeft other) (.conjLeft l) (.conjLeft q))
    (H.child (smallerRight tag) (smallerRight other) (.conjRight l) (.conjRight q))

def Frame.object (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (access f r g t w (tl f) (.unary .pred r) (tl g) (.unary .pred t)) :=
  H.binder (smallerBody (m := 9) tag) (smallerBody (m := 9) (H.tag.symmEq.eqTrans tag))
    (.impElim (.conjLeft (.conjRight (.conjRight (children H.A)))) tag)
    (.impElim (.conjLeft (.conjRight (.conjRight (children H.B)))) tag)

def Frame.run : Proof Δ (ObjectWalk.check f r g t w) := by
  have A := Proof.conjRight (expose H.A)
  have B := Proof.conjRight (expose H.B)
  have l := children H.A
  have q := children H.B
  refine pack (.conjIntro H.tag (.conjIntro (.conjLeft A)
    (.conjIntro (H.rule.atoms H.evidence (.conjLeft (.conjRight A)) (.conjLeft (.conjRight B)))
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ((H.weaken _).both assumeEq))
        (.conjIntro (.impIntro ((H.weaken _).object assumeEq)) (.impIntro ?_)))))))
  · exact (H.weaken _).single (m := 7) assumeEq
      (.impElim (PRA.under _ (.conjLeft l)) assumeEq)
      (.impElim (PRA.under _ (.conjLeft q)) assumeEq)
  · exact (H.weaken _).single (m := 10) assumeEq
      (.impElim (PRA.under _ (.conjRight (.conjRight (.conjRight l)))) assumeEq)
      (.impElim (PRA.under _ (.conjRight (.conjRight (.conjRight q)))) assumeEq)
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
