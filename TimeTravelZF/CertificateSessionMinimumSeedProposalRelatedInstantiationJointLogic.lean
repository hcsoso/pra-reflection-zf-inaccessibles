import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationCompatible
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationJointFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open ObjectWalk Occurrence Inputs
set_option maxRecDepth 6500
set_option maxHeartbeats 800000
namespace Transport
variable {op : Program 3}

open Pass (smallerBody smallerLeft smallerRight)
variable (H : Frame op Δ p f r g t z q k u)
include H

def Frame.outputTag : Proof Δ (.eq (hd z) (hd g)) :=
  (Inputs.Archive.Links.weak (compatibleAt op (snd k) z (Rename.depth k p))).conjLeft.eqTrans
    (mapOne .leftCode (mapOne .pred H.target))

def Frame.unchanged (lo : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (.eq z g) := by
  refine (Instantiation.unchanged op (snd k) (Rename.depth k p) ?_).symmEq.eqTrans H.target
  intro i hi _
  refine .impIntro ?_
  have e : Proof (Formula.eq (hd z) (.numeral i) :: Δ) (.eq (hd z) (.numeral i)) := assumeEq
  have le := replaceBound (.refl _) ((PRA.under _ (H.tag.eqTrans H.outputTag.symmEq)).eqTrans e) (PRA.under _ lo)
  exact (Anchor.distinct 4 i (by omega)).impElim
    (PairRange.antisymm le (Raise.numeralLe 4 i (by omega)))

def Frame.fields (lo : Proof Δ (Internal.lower (.numeral 2) (hd f))) :
    Proof Δ (.conj (atSlot u r (lhs f) (lhs z)) (atSlot u r (rhs f) (rhs z))) := by
  have e := mapOne .rightCode (mapOne .pred (H.unchanged (extendBound (Raise.numeralLe 2 4 (by decide)) lo)))
  have old := (expose H.old).conjRight.conjRight.conjLeft.conjLeft.impElim lo
  exact .conjIntro (recast (.refl _) (mapOne .leftCode e) old.conjLeft)
    (recast (.refl _) (mapOne .rightCode e) old.conjRight)

def Frame.unary (hi : Proof Δ (Internal.lower (hd f) (.numeral 3)))
    (lo : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (atSlot u r (tl f) (tl z)) := by
  have e := mapOne .rightCode (mapOne .pred (H.unchanged lo))
  have old := (expose H.old).conjRight.conjRight.conjLeft.conjRight.conjLeft
  exact recast (.refl _) e ((old.impElim hi).impElim lo)

def Frame.row (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (atSlot u r (rhs f) (rhs z)) := by
  have e := (Instantiation.row op (snd k) (Rename.depth k p)
    (H.outputTag.eqTrans (H.tag.symmEq.eqTrans tag))).symmEq.eqTrans
    (mapOne .rightCode (mapOne .rightCode (mapOne .pred H.target)))
  have old := (expose H.old).conjRight.conjRight.conjLeft.conjRight.conjRight
  exact recast (.refl _) e (old.impElim tag)

def Frame.atoms : Proof Δ (ObjectWalk.atoms f z r u) :=
  .conjIntro (.impIntro ((H.weaken _).fields assumeEq))
    (.conjIntro (.impIntro (.impIntro (((H.weaken _).weaken _).unary
      (.logical (.premise (.succ .zero))) assumeEq))) (.impIntro ((H.weaken _).row assumeEq)))

def Frame.neg (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (access f r z q u (tl f) r (tl z) q) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := (mapOne .rightCode (mapOne .pred H.target.symmEq)).eqTrans (Instantiation.neg op (snd k) (Rename.depth k p) Z)
  exact H.child (smallerBody (m := 7) tag) (smallerBody (m := 7) G) (smallerBody (m := 7) Z)
    e.symmEq ((ObjectWalk.children H.old).conjLeft.impElim tag)

def Frame.object (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (access f r z q u (tl f) (.unary .pred r) (tl z) (.unary .pred q)) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := (mapOne .rightCode (mapOne .pred H.target.symmEq)).eqTrans (Instantiation.object op (snd k) (Rename.depth k p) Z)
  exact H.objectChild (smallerBody (m := 9) tag) (smallerBody (m := 9) G) (smallerBody (m := 9) Z)
    e.symmEq ((ObjectWalk.children H.old).conjRight.conjRight.conjLeft.impElim tag)

def Frame.number (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (access f r z q u (tl f) r (tl z) q) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have e := (mapOne .rightCode (mapOne .pred H.target.symmEq)).eqTrans (Instantiation.number op (snd k) (Rename.depth k p) Z)
  exact H.numberChild (smallerBody (m := 10) tag) (smallerBody (m := 10) G) (smallerBody (m := 10) Z)
    e.symmEq ((ObjectWalk.children H.old).conjRight.conjRight.conjRight.impElim tag)

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (access f r z q u (lhs f) r (lhs z) q)
      (access f r z q u (rhs f) r (rhs z) q)) := by
  have G := H.tag.symmEq.eqTrans tag
  have Z := H.outputTag.eqTrans G
  have eq := mapOne .rightCode (mapOne .pred H.target.symmEq)
  have e := Instantiation.both op (snd k) (Rename.depth k p) Z
  have old := (ObjectWalk.children H.old).conjRight.conjLeft.impElim tag
  exact .conjIntro (H.child (smallerLeft tag) (smallerLeft G) (smallerLeft Z)
    ((mapOne .leftCode eq).eqTrans e.conjLeft).symmEq old.conjLeft)
    (H.child (smallerRight tag) (smallerRight G) (smallerRight Z)
    ((mapOne .rightCode eq).eqTrans e.conjRight).symmEq old.conjRight)

def Frame.run : Proof Δ (ObjectWalk.check f r z q u) :=
  ObjectWalk.pack (.conjIntro (H.tag.eqTrans H.outputTag.symmEq) (.conjIntro (.conjLeft (.conjRight (expose H.old)))
    (.conjIntro H.atoms (.conjIntro (.impIntro ((H.weaken _).neg assumeEq))
      (.conjIntro (.impIntro ((H.weaken _).both assumeEq))
        (.conjIntro (.impIntro ((H.weaken _).object assumeEq)) (.impIntro ((H.weaken _).number assumeEq))))))))

end Transport
end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
