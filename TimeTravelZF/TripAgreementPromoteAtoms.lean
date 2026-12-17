import TimeTravelZF.TripAgreementPromoteFields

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
open Restore (firstBound secondBound)
open Pass (smallerBody smallerLeft smallerRight)
variable (H : Frame Δ op f r g t z q k u v)
include H

def Frame.fields (lo : Proof Δ (Internal.lower (.numeral 2) (hd f))) :
    Proof Δ (.conj (atSlot (snd v) r (lhs f) (lhs z)) (atSlot (snd v) r (rhs f) (rhs z))) := by
  have e := H.pairedOutput (replaceBound (.refl _) H.tag lo)
  have old := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (expose H.old))))) lo
  exact .conjIntro
    (recast (.refl _) ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
      (H.readSlot (extendBound Frame.tailBound (firstBound _)) (.conjLeft old)))
    (recast (.refl _) ((mapOne .rightCode e).eqTrans (pairFields.right _ _))
      (H.readSlot (extendBound Frame.tailBound (secondBound _)) (.conjRight old)))

def Frame.unary (hi : Proof Δ (Internal.lower (hd f) (.numeral 3)))
    (lo : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (atSlot (snd v) r (tl f) (tl z)) := by
  have e := H.singleField (replaceBound H.tag (.refl _) hi) (replaceBound (.refl _) H.tag lo)
  have old := Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjRight (expose H.old))))
  exact recast (.refl _) e (H.readSlot Frame.tailBound (.impElim (.impElim (.conjLeft old) hi) lo))

def Frame.row (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (atSlot (snd v) r (rhs f) (rhs z)) := by
  have e := H.output (splitPair (j := 4) (H.tag.symmEq.eqTrans tag)) (Rename.Target.atRow op _ _ t k)
  have old := Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjRight (expose H.old))))
  have field := (mapOne .rightCode (mapOne .rightCode (mapOne .pred e))).eqTrans (rightField 5 _ _)
  exact recast (.refl _) field (H.readSlot (extendBound Frame.tailBound (secondBound _)) (.impElim (.conjRight old) tag))

def Frame.atoms : Proof Δ (ObjectWalk.atoms f z r (snd v)) :=
  .conjIntro (.impIntro ((H.weaken _).fields assumeEq))
    (.conjIntro (.impIntro (.impIntro (((H.weaken _).weaken _).unary
      (.logical (.premise (.succ .zero))) assumeEq))) (.impIntro ((H.weaken _).row assumeEq)))
end Promote
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
