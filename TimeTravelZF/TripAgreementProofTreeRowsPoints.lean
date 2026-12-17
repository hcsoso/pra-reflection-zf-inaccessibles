import TimeTravelZF.TripAgreementProofTreeRowsDirection

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace RebuildRows
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {op : Program 2}
open Track.Batch (changeBody changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open Library.Partial


open Rename (act)
open Signature (pastTag)
open ObjectWalk.Restore (firstBound secondBound)
open Cert.Vault.Dynamic.Project (splitPair)
namespace Transport
variable (H : Proof Δ (transport op k t g z y v))
include H

def pairedOutput (lo : Proof Δ (Internal.lower (.numeral 2) (hd g))) :
    Proof Δ (.eq (tl z) (pair (act op k t (lhs g)) (act op k t (rhs g)))) := by
  let ys := Rename.Target.args op g t k
  have h := Rename.Target.code (Δ := Δ) op g t k
  have tag := firstEq h
  have arg := moreEq h
  have L := Rename.Target.actEq (unaryComp .leftCode _ ys arg)
  have R := Rename.Target.actEq (unaryComp .rightCode _ ys arg)
  have e := (Proof.conjLeft H).symmEq.eqTrans (courseEquation (Rename.Target.step op) (Rename.key g t) k)
  unfold Rename.Target.step at e
  have out := e.eqTrans (binaryComp .nodeCode _ _ ys tag
    (Relabel.before (l := 2) _ tag lo (binaryComp .pairCode _ _ ys L R)))
  exact (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)

def singleField (hi : Proof Δ (Internal.lower (hd g) (.numeral 3)))
    (lo : Proof Δ (Internal.lower (.numeral 4) (hd g))) :
    Proof Δ (.eq (tl z) (act op k t (tl g))) := by
  let ys := Rename.Target.args op g t k
  have h := Rename.Target.code (Δ := Δ) op g t k
  have tag := firstEq h
  have e := (Proof.conjLeft H).symmEq.eqTrans (courseEquation (Rename.Target.step op) (Rename.key g t) k)
  unfold Rename.Target.step at e
  have out := e.eqTrans (binaryComp .nodeCode _ _ ys tag (pastTag 3 _ tag hi
    (Relabel.before (l := 7) _ tag (extendBound (Raise.numeralLe 4 7 (by decide)) lo)
      (Relabel.before (l := 4) _ tag lo (Rename.Target.actEq (moreEq h))))))
  exact (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)


def readPoint (le : Proof Δ (Internal.lower g i)) (eq : Proof Δ (.eq j (act op k t i))) :
    Proof Δ (.eq (Env.get (Env.obj y) i) (Env.get (Env.obj v) j)) := by
  have bound := extendBound (room H).cap (extendBound (room H).fits le)
  have e := SlotMap.lookup (Proof.conjLeft (Proof.conjRight (frames H))) bound
  exact e.eqTrans (mapTwo getDefault (.refl _) eq.symmEq)

def paired {idx : Nat} (lo : idx ≤ 2) (tag : Proof Δ (.eq (hd g) (.numeral idx))) :
    Proof Δ (.conj (.eq (Env.get (Env.obj y) (lhs g)) (Env.get (Env.obj v) (lhs z)))
      (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs z)))) := by
  have e := pairedOutput H (replaceBound (.refl _) tag.symmEq (Raise.numeralLe _ _ lo))
  exact .conjIntro (readPoint H (extendBound Promote.Frame.tailBound (firstBound _))
    ((mapOne .leftCode e).eqTrans (pairFields.left _ _)))
    (readPoint H (extendBound Promote.Frame.tailBound (secondBound _))
      ((mapOne .rightCode e).eqTrans (pairFields.right _ _)))

def single {idx : Nat} (lo : 3 ≤ idx) (hi : idx ≤ 4) (tag : Proof Δ (.eq (hd g) (.numeral idx))) :
    Proof Δ (.eq (Env.get (Env.obj y) (tl g)) (Env.get (Env.obj v) (tl z))) :=
  readPoint H Promote.Frame.tailBound (singleField H
    (replaceBound tag.symmEq (.refl _) (Raise.numeralLe _ _ lo))
    (replaceBound (.refl _) tag.symmEq (Raise.numeralLe _ _ hi)))

def row (tag : Proof Δ (.eq (hd g) (.numeral 5))) :
    Proof Δ (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs z))) := by
  have e := image H (splitPair (j := 4) tag) (Rename.Target.atRow op _ _ t k)
  exact readPoint H (extendBound Promote.Frame.tailBound (secondBound _))
    ((mapOne .rightCode (mapOne .rightCode (mapOne .pred e))).eqTrans (rightField 5 _ _))
end Transport

namespace Direction
variable {rev : Bool} (H : Proof Δ (direction rev op k t v f y g))
include H

def pairPoints {idx : Nat} (lo : idx ≤ 2) (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.conj (.eq (Env.get (Env.obj y) (lhs g)) (Env.get (Env.obj v) (lhs f)))
      (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs f)))) := by
  have src := (tagAt H).eqTrans tag
  cases rev
  · exact Transport.paired H lo src
  · have e := Transport.paired H lo tag
    exact .conjIntro (Proof.conjLeft e).symmEq (Proof.conjRight e).symmEq

def single {idx : Nat} (lo : 3 ≤ idx) (hi : idx ≤ 4) (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.eq (Env.get (Env.obj y) (tl g)) (Env.get (Env.obj v) (tl f))) := by
  have src := (tagAt H).eqTrans tag
  cases rev
  · exact Transport.single H lo hi src
  · exact (Transport.single H lo hi tag).symmEq

def rowPoint (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs f))) := by
  have src := (tagAt H).eqTrans tag
  cases rev
  · exact Transport.row H src
  · exact (Transport.row H tag).symmEq
end Direction

end RebuildRows
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
