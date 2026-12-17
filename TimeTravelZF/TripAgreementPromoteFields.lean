import TimeTravelZF.TripAgreementPromoteFrame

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
open Archive.Links.Signature (pastTag)

open Restore (secondBound)
variable (H : Frame Δ op f r g t z q k u v)
include H


def Frame.outputTag : Proof Δ (.eq (hd z) (hd g)) := by
  let ys := Rename.Target.args op g t k
  have tag := firstEq (Rename.Target.code (Δ := Δ) op g t k)
  have e := courseEquation (Δ := Δ) (Rename.Target.step op) (Rename.key g t) k
  unfold Rename.Target.step at e
  exact (mapOne .leftCode (mapOne .pred (H.target.symmEq.eqTrans
    (e.eqTrans (binaryComp .nodeCode _ _ ys tag (.refl _)))))).eqTrans (headEq _ _)

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) :=
  Proof.conjLeft (expose H.old)

def Frame.readSlot (le : Proof Δ (Internal.lower g j))
    (old : Proof Δ (atSlot u r i j)) :
    Proof Δ (atSlot (snd v) r i (act op k t j)) := by
  have same := Proof.conjRight H.link
  have rest := Proof.conjRight same
  have depth := mapTwo .sub (Proof.conjLeft H.link) (.refl r)
  have bound := extendBound H.R.cap (extendBound H.R.fits le)
  have slot := SlotMap.forward (Proof.conjRight rest) bound old
  exact recast (.refl _) (mapThree (underBinders op) (.refl j) H.level.symmEq (.refl (snd k)))
    (changeContext (.conjLeft same) depth (.conjLeft rest) (.refl _) slot)

def Frame.tailBound : Proof Δ (Internal.lower g (tl g)) :=
  extendBound (Transfer.predBound _) (secondBound _)

def Frame.pairedOutput (lo : Proof Δ (Internal.lower (.numeral 2) (hd g))) :
    Proof Δ (.eq (tl z) (pair (act op k t (lhs g)) (act op k t (rhs g)))) := by
  let ys := Rename.Target.args op g t k
  have h := Rename.Target.code (Δ := Δ) op g t k
  have tag := firstEq h
  have arg := moreEq h
  have L := Rename.Target.actEq (unaryComp .leftCode _ ys arg)
  have R := Rename.Target.actEq (unaryComp .rightCode _ ys arg)
  have e := H.target.symmEq.eqTrans (courseEquation (Rename.Target.step op) (Rename.key g t) k)
  unfold Rename.Target.step at e
  have out := e.eqTrans (binaryComp .nodeCode _ _ ys tag
    (Relabel.before (l := 2) _ tag lo (binaryComp .pairCode _ _ ys L R)))
  exact (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)

def Frame.singleField (hi : Proof Δ (Internal.lower (hd g) (.numeral 3)))
    (lo : Proof Δ (Internal.lower (.numeral 4) (hd g))) :
    Proof Δ (.eq (tl z) (act op k t (tl g))) := by
  let ys := Rename.Target.args op g t k
  have h := Rename.Target.code (Δ := Δ) op g t k
  have tag := firstEq h
  have e := H.target.symmEq.eqTrans (courseEquation (Rename.Target.step op) (Rename.key g t) k)
  unfold Rename.Target.step at e
  have out := e.eqTrans (binaryComp .nodeCode _ _ ys tag (pastTag 3 _ tag hi
    (Relabel.before (l := 7) _ tag (extendBound (Raise.numeralLe 4 7 (by decide)) lo)
      (Relabel.before (l := 4) _ tag lo (Rename.Target.actEq (moreEq h))))))
  exact (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)

def Frame.output (e : Proof Δ (.eq g a)) (out : Proof Δ (.eq (Rename.Target.entry op a t k) b)) :
    Proof Δ (.eq z b) :=
  H.target.symmEq.eqTrans ((mapTwo (paramCourse (Rename.Target.step op))
    (mapTwo .pairCode e (.refl _)) (.refl _)).eqTrans out)
end Promote
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
