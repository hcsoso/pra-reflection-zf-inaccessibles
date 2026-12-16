import TimeTravelZF.TripAgreementProofTreePathCopyFrame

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
namespace Copy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
variable {key H out : Term n}

def atPair (F : Frame Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (joinCode 9 a b) (joinCode 9 f g) x c)) :
    Proof Δ (conclusion N p s log t v (joinCode 9 a b) x (output H d i r)) := by
  have lt := smallerChildren old
  have both := pairInvariant old
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq) (.conjLeft both)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq) (.conjRight both)
  exact F.finish (paired (headEq _ _) _ _) (copiedPair (.conjLeft old) L B)

def atObject (F : Frame Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 10 f) (tagTerm 10 g) x c)) :
    Proof Δ (conclusion N p s log t v (tagTerm 10 f) x (output H d i r)) := by
  have auth := ticket F.auth
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toObject F.eq) (objectInvariant old auth)
  exact F.finish (obj (headEq _ _) _ _) (copiedObject (.conjLeft old) auth B)

def atNumber (F : Frame Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (conclusion N p s log t v (tagTerm 11 f) x (output H d i r)) := by
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (numberInvariant old)
  exact F.finish (num (headEq _ _) _ _) (copiedNumber (.conjLeft old) B)

def atLeaf (F : Frame Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (conclusion N p s log t v f x (output H d i r)) :=
  F.finish (terminal stop _ _) (copiedLeaf (.conjLeft old) (ticket F.auth) (paid old)
    (.conjLeft (comparison old)) (.conjRight (comparison old)) stop)
end Copy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
