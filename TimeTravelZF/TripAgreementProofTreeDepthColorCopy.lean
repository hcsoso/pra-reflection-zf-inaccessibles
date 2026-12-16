import TimeTravelZF.TripAgreementProofTreeDepthColorTransport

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

namespace Picture

def carry (b d u v j z k : Term n) (h : Proof Δ (valid s a)) :
    Proof Δ (valid (result s b d u v j z) (Travel.copy a (width u) k)) := by
  let t := result s b d u v j z
  let c := Travel.copy a (width u) k
  have info := carried (Δ := Δ) a (width u) k
  have ar : Proof Δ (.eq (fst t) (fst s)) := pairFields.left _ _
  have e : Proof Δ (.eq (page s a) (page t c)) :=
    mapTwo getDefault ar.symmEq info.time.symmEq
  refine build (replaceBound (mapOne Lists.size ar.symmEq) (mapOne .succ info.time.symmEq)
    (.conjLeft h)) ?_
  intro P i lt
  have hist := PRA.under P info.hist
  have len := (mapOne Lists.size hist).eqTrans
    (.conjLeft (shiftedHistory _ .zero _))
  have old := replaceBound len (.refl _) lt
  have src := read (PRA.under P h) old
  have r := Proof.conjLeft (Proof.conjRight src)
  have atSlot := (mapTwo getDefault hist (.refl i)).eqTrans
    (Inputs.value (shiftHit _ (Inputs.available old)))
  have bounded := replaceBound (countTrip s b d u v j z).symmEq
    (mapOne .succ atSlot.symmEq) (Grid.offset _ r)
  exact relocate (PRA.under P e) bounded (Ledger.transitive (Ledger.trip _ _ _ _ _ _ r)
    (Ledger.reflex _ atSlot.symmEq)) src

def paste (a d v j z : Term n) (old : Proof Δ (all s)) (past : Proof Δ (all (view s u))) :
    Proof Δ (all (result s a d u v j z)) := by
  refine collect ?_
  intro P i lt
  have hit := changeMem (resultDots _ _ _ _ _ _ _).symmEq (slotMem (Inputs.available lt))
  refine splitCat hit ?_ ?_
  · exact restore _ _ _ _ _ (get (PRA.under _ (PRA.under P past))
      (Reindex.search (changeMem (Archive.points s u) assumeEq)))
  · have src := unmap carryDot (dots s) (pair (width u) (cap a))
      (x := Env.get (dots (result s a d u v j z)) i)
      (Δ := mem (carriedList s u a) (Env.get (dots (result s a d u v j z)) i) :: P :: Δ) assumeEq
    exact change (.conjRight src) (carry _ _ _ _ _ _ _ (get (PRA.under _ (PRA.under P old))
      (Inputs.available (.conjLeft src))))

end Picture
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
