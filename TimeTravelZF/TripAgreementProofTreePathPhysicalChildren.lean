import TimeTravelZF.TripAgreementProofTreePathPhysicalFrame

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
namespace PhysicalCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out : Term n}

open Copy (smallerChildren)
def atPair (F : Frame Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (joinCode 9 a b) (joinCode 9 f g) x c)) :
    Proof Δ (certified s t c (Copy.output H d i r)) := by
  have lt := smallerChildren old
  have both := pairInvariant old
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq) (.conjLeft both)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq) (.conjRight both)
  refine F.finish (paired (headEq _ _) _ _)
    (.impIntro ?_)
  have kids := Physical.split (PRA.under (Physical.ok s c)
    (Proof.conjLeft (Proof.conjLeft old))) assumeEq
  exact Physical.combine (.impElim (PRA.under _ L) (.conjLeft kids))
    (.impElim (PRA.under _ B) (.conjRight kids))

def atObject (F : Frame Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 10 f) (tagTerm 10 g) x c)) :
    Proof Δ (certified s t c (Copy.output H d i r)) := by
  have auth := Copy.ticket (.conjLeft F.auth)
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toObject F.eq) (objectInvariant old auth)
  exact F.finish (obj (headEq _ _) _ _)
    (.impIntro (Physical.object (.impElim (PRA.under _ B)
      (Physical.unpackObject (PRA.under _ (.conjLeft (.conjLeft old))) assumeEq))))

def atNumber (F : Frame Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (certified s t c (Copy.output H d i r)) := by
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (numberInvariant old)
  exact F.finish (num (headEq _ _) _ _)
    (.impIntro (Physical.number (.impElim (PRA.under _ B)
      (Physical.unpackNumber (PRA.under _ (.conjLeft (.conjLeft old))) assumeEq))))

def atLeaf (F : Frame Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (certified s t c (Copy.output H d i r)) := by
  refine F.finish (terminal stop _ _) (.impIntro ?_)
  let P := Physical.ok s c
  have src := Physical.read (PRA.under P (Proof.conjLeft (Proof.conjLeft old))) assumeEq
  exact Physical.terminal (PRA.under P stop)
    (Physical.receive (PRA.under P (.conjRight F.auth))
      (PRA.under P (.conjRight (.conjLeft old))) (.conjLeft src))
end PhysicalCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
