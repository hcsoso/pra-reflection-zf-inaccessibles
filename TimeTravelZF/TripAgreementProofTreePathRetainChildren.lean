import TimeTravelZF.TripAgreementProofTreePathRetainFrame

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

def recodeTransport (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (h₀ : Proof Δ (RebuildRows.transport op t h f g v y)) :
    Proof Δ (RebuildRows.transport op t h a b v y) :=
  .conjIntro (((mapTwo (paramCourse (Rename.Target.step op))
    (mapTwo .pairCode ef (.refl h)) (.refl t)).symmEq.eqTrans (.conjLeft h₀)).eqTrans eg)
    (.conjIntro (replaceBound (.refl _) ef (.conjLeft (.conjRight h₀))) (.conjRight (.conjRight h₀)))

def recodeDirection (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (dir : Proof Δ (direction rev op t h v f y g)) :
    Proof Δ (direction rev op t h v a y b) := by
  cases rev
  · exact recodeTransport eg ef dir
  · exact recodeTransport ef eg dir

def atPair (F : Frame rev op Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (input rev op N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (valid N p s log v (joinCode 9 a b) x (output H d i r)) := by
  have lt := smallerChildren (Proof.conjRight old)
  have both := Direction.both (Proof.conjLeft old) (headEq _ _)
  have kids := ProofTree.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (recodeDirection (ObjectWalk.leftEq _ _) (ObjectWalk.leftEq _ _) (.conjLeft both))
    (ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (recodeDirection (ObjectWalk.rightEq _ _) (ObjectWalk.rightEq _ _) (.conjRight both))
    (ProofTree.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
  exact F.finish (paired (headEq _ _) _ _) (replaceNode (.conjLeft kids) (combine _ L B))

def atObject (F : Frame rev op Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (input rev op N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (valid N p s log v (tagTerm 10 f) x (output H d i r)) := by
  have kids := ProofTree.object (Proof.conjRight old)
  have dir := Direction.object (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) (recodeDirection (tailEq _ _) (tailEq _ _) dir) (.conjRight (.conjRight kids))
  exact F.finish (obj (headEq _ _) _ _)
    (replaceNode (.conjLeft kids) (packObject _ _ (.conjLeft (.conjRight kids)) B))

def atNumber (F : Frame rev op Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (input rev op N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (valid N p s log v (tagTerm 11 f) x (output H d i r)) := by
  have kids := ProofTree.number (Proof.conjRight old)
  have dir := Direction.number (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (recodeDirection (tailEq _ _) (tailEq _ _) dir) (.conjRight kids)
  exact F.finish (num (headEq _ _) _ _) (replaceNode (.conjLeft kids) (packNumber _ _ B))

def atLeaf (F : Frame rev op Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input rev op N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (valid N p s log v f x (output H d i r)) :=
  F.finish (terminal stop _ _) (Direction.leaf (.conjLeft old) (.conjRight old) stop)

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
