import TimeTravelZF.TripAgreementProofTreePathRetainAuxFrame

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
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace AuxCheck
variable {D : Check}
def atPair (F : Frame D rev op Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input rev op N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have pairOK := Proof.impElim (Proof.conjLeft (F.policy.read (Proof.conjRight old) chk)) (headEq _ _)
  have lt := smallerChildren (Proof.conjRight old)
  have both := Direction.both (Proof.conjLeft old) (headEq _ _)
  have kids := ProofTree.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (recodeDirection (ObjectWalk.leftEq _ _) (ObjectWalk.leftEq _ _) (.conjLeft both))
    (ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids))) (.conjLeft pairOK)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (recodeDirection (ObjectWalk.rightEq _ _) (ObjectWalk.rightEq _ _) (.conjRight both))
    (ProofTree.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids))) (.conjRight pairOK)
  exact F.finish (paired (headEq _ _) _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro L B)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def atObject (F : Frame D rev op Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input rev op N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have kids := ProofTree.object (Proof.conjRight old)
  have dir := Direction.object (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) (recodeDirection (tailEq _ _) (tailEq _ _) dir) (.conjRight (.conjRight kids))
    (.impElim (.conjLeft (.conjRight (F.policy.read (.conjRight old) chk))) (headEq _ _))
  exact F.finish (obj (headEq _ _) _ _)
    (F.policy.make (.conjLeft old) (.conjRight old) chk
      (.conjIntro (inactive (by decide))
        (.conjIntro (.impIntro (PRA.under _ B)) (inactive (by decide)))))

def atNumber (F : Frame D rev op Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input rev op N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have kids := ProofTree.number (Proof.conjRight old)
  have dir := Direction.number (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (recodeDirection (tailEq _ _) (tailEq _ _) dir) (.conjRight kids)
    (.impElim (.conjRight (.conjRight (F.policy.read (.conjRight old) chk))) (headEq _ _))
  exact F.finish (num (headEq _ _) _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ B)))))

def atLeaf (F : Frame D rev op Δ H r d i N p s log key t v f x c h m y g)
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input rev op N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (D.ok key s (output H d i r)) :=
  F.finish (terminal stop _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq))))))


end AuxCheck

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
