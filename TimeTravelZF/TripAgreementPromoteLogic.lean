import TimeTravelZF.TripAgreementPromoteAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Promote
open Rename (act)
variable {op : Program 2}
open Archive.Links.Cert.Vault.Dynamic (reveal)
open Archive.Links.Cert.Vault.Dynamic.Project (splitPair)
open Pass (smallerBody smallerLeft smallerRight)
variable (H : Frame Δ op f r g t z q k u v)
include H

def Frame.neg (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (access f r z q (snd v) (tl f) r (tl z) q) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := reveal (j := 7) G
  have out := H.output e (Rename.Target.atNeg op _ t k (replaceBound (.refl _) e H.R.fits))
  have eq := ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)).symmEq
  exact H.child (smallerBody (m := 7) tag) (smallerBody (m := 7) G) (smallerBody (m := 7) Z)
    eq (.impElim (.conjLeft (children H.old)) tag)

def Frame.object (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (access f r z q (snd v) (tl f) (.unary .pred r) (tl z) (.unary .pred q)) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := reveal (j := 9) G
  have out := H.output e (Rename.Target.atExists op _ t k (replaceBound (.refl _) e H.R.fits))
  have eq := ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)).symmEq
  exact H.bound (smallerBody (m := 9) tag) (smallerBody (m := 9) G) (smallerBody (m := 9) Z)
    eq (.impElim (.conjLeft (.conjRight (.conjRight (children H.old)))) tag)

def Frame.binder (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (access f r z q (snd v) (tl f) r (tl z) q) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := reveal (j := 10) G
  have out := H.output e (Archive.Links.Signature.renamedBinder op _ t k (withinSelf (.numeral 11)) (replaceBound (.refl _) e H.R.fits))
  have eq := ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)).symmEq
  exact H.child (smallerBody (m := 10) tag) (smallerBody (m := 10) G) (smallerBody (m := 10) Z)
    eq (.impElim (.conjRight (.conjRight (.conjRight (children H.old)))) tag)

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (access f r z q (snd v) (lhs f) r (lhs z) q)
      (access f r z q (snd v) (rhs f) r (rhs z) q)) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := splitPair (j := 8) G
  have out := H.output e (Rename.Target.atJoin op _ _ t k (replaceBound (.refl _) e H.R.fits))
  have eq := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
  have old := Proof.impElim (.conjLeft (.conjRight (children H.old))) tag
  exact .conjIntro (H.child (smallerLeft tag) (smallerLeft G) (smallerLeft Z)
    ((mapOne .leftCode eq).eqTrans (pairFields.left _ _)).symmEq (.conjLeft old))
    (H.child (smallerRight tag) (smallerRight G) (smallerRight Z)
    ((mapOne .rightCode eq).eqTrans (pairFields.right _ _)).symmEq (.conjRight old))

def Frame.run : Proof Δ (ObjectWalk.check f r z q (snd v)) :=
  pack (.conjIntro (H.tag.eqTrans H.outputTag.symmEq) (.conjIntro (.conjLeft (.conjRight (expose H.old)))
    (.conjIntro H.atoms (.conjIntro (.impIntro ((H.weaken _).neg assumeEq))
      (.conjIntro (.impIntro ((H.weaken _).both assumeEq))
        (.conjIntro (.impIntro ((H.weaken _).object assumeEq)) (.impIntro ((H.weaken _).binder assumeEq))))))))
end Promote
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
