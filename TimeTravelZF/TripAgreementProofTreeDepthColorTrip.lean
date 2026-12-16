import TimeTravelZF.TripAgreementProofTreeDepthColorCross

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Color
open Ledger (related)

def Image (Δ : List (Formula n)) (s u d : Term n) := ∀ {P : Formula n} {i : Term n},
  Proof (P :: Δ) (inRange (history d) i) → Proof (P :: Δ) (link s u i (Env.get (history d) i))

def lowerEdges (a v j z : Term n) (mark : Image Δ s u d) :
    Proof Δ (valid (result s a d u v j z) (.ternary Trip.lower u (history d) j)) := by
  refine change (Agreement.lowerEq _ _ _) (build ?_)
  intro P i k hit
  have src := unmap shiftSecond _ _ hit
  have chosen := slotMem (Inputs.available (Proof.conjLeft src))
  have pairHit := Proof.conjLeft (unselect chosen)
  have both := unzip pairHit
  have l := replaceBound (rangeSize _) (.refl _) (Proof.conjLeft both)
  have e := Inputs.value (rangeSlot l)
  have rhs := Proof.conjLeft (Proof.conjRight both)
  have address := (Proof.conjRight (Proof.conjRight both)).eqTrans (mapTwo .pairCode e (.refl _))
  have out := (Proof.conjRight src).eqTrans ((mapTwo shiftSecond address (.refl (width u))).eqTrans
    (shiftedSecond _ _ _))
  exact project out (cross _ _ _ _ _ (mark rhs))

def trip (j z : Term n) (old : Proof Δ (coherent s)) (page : Proof Δ (coherent (view s u)))
    (paired : Paired Δ s u v a) (mark : Image Δ s u d) :
    Proof Δ (coherent (result s a d u v j z)) :=
  saturateAt (pasteEq _ _ _ _ _ _ _) (countTrip _ _ _ _ _ _ _)
    (append (append (append (restore _ _ _ _ _ page) (carry _ _ _ _ _ _ old))
      (linkedPairs _ _ _ paired)) (lowerEdges _ _ _ _ mark))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
