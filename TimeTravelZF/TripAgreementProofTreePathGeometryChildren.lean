import TimeTravelZF.TripAgreementProofTreePathGeometryFrame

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
namespace GeometryCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out labels : Term n}

open Copy (smallerChildren)
def atPair (F : Frame Δ labels H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (joinCode 9 a b) (joinCode 9 f g) x c)) :
    Proof Δ (certified labels s t c (Copy.output H d i r)) := by
  have lt := smallerChildren old
  have both := pairInvariant old
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq) (.conjLeft both)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq) (.conjRight both)
  refine F.finish (paired (headEq _ _) _ _)
    (.impIntro ?_)
  let P := sourceOk labels s c
  have ok := branchAssumption (Δ := Δ) P
  have tree := PRA.under P (Proof.conjLeft (Proof.conjLeft old))
  have kids := TreeCheck.split tree (.conjLeft ok)
  have safe := Depth.Inspect.split tree (.conjLeft (.conjRight ok))
  have checks := Seal.Geometry.split tree (.conjRight (.conjRight ok))
  exact Seal.Geometry.combine (.impElim (PRA.under _ L) (.conjIntro (.conjLeft kids) (.conjIntro (.conjLeft safe) (.conjLeft checks))))
    (.impElim (PRA.under _ B) (.conjIntro (.conjRight kids) (.conjIntro (.conjRight safe) (.conjRight checks))))

def atObject (F : Frame Δ labels H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 10 f) (tagTerm 10 g) x c)) :
    Proof Δ (certified labels s t c (Copy.output H d i r)) := by
  have auth := Copy.ticket (.conjLeft F.auth)
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toObject F.eq) (objectInvariant old auth)
  exact F.finish (obj (headEq _ _) _ _)
    (.impIntro (Seal.Geometry.object (.impElim (PRA.under _ B)
      (.conjIntro (TreeCheck.unpackObject (PRA.under _ (.conjLeft (.conjLeft old))) (.conjLeft (branchAssumption _)))
        (.conjIntro (Depth.Inspect.unpackObject (PRA.under _ (.conjLeft (.conjLeft old)))
          (.conjLeft (.conjRight (branchAssumption _))))
          (Seal.Geometry.unpackObject (PRA.under _ (.conjLeft (.conjLeft old)))
            (.conjRight (.conjRight (branchAssumption _)))))))))

def atNumber (F : Frame Δ labels H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (certified labels s t c (Copy.output H d i r)) := by
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (numberInvariant old)
  exact F.finish (num (headEq _ _) _ _)
    (.impIntro (Seal.Geometry.number (.impElim (PRA.under _ B)
      (.conjIntro (TreeCheck.unpackNumber (PRA.under _ (.conjLeft (.conjLeft old))) (.conjLeft (branchAssumption _)))
        (.conjIntro (Depth.Inspect.unpackNumber (PRA.under _ (.conjLeft (.conjLeft old)))
          (.conjLeft (.conjRight (branchAssumption _))))
          (Seal.Geometry.unpackNumber (PRA.under _ (.conjLeft (.conjLeft old)))
            (.conjRight (.conjRight (branchAssumption _)))))))))


def atLeaf (F : Frame Δ labels H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (certified labels s t c (Copy.output H d i r)) := by
  refine F.finish (terminal stop _ _) (.impIntro ?_)
  let P := sourceOk labels s c
  have data := branchAssumption (Δ := Δ) P
  have tree := PRA.under P (Proof.conjLeft (Proof.conjLeft old))
  have env := Proof.conjRight F.auth
  exact Seal.Geometry.terminal (PRA.under P stop)
    (Seal.Geometry.receive (PRA.under P (.conjLeft env)) (PRA.under P (.conjRight env))
      (PRA.under P (.conjRight (.conjLeft old)))
      (mapTwo sendCode (.refl _) (PRA.under P (.conjLeft (.conjLeft F.auth))))
      (.conjLeft (TreeCheck.read tree (.conjLeft data)))
      (.conjLeft (Depth.Inspect.read tree (.conjLeft (.conjRight data))))
      (.conjLeft (Seal.Geometry.read tree (.conjRight (.conjRight data)))))
end GeometryCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
