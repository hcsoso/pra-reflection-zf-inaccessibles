import TimeTravelZF.TripAgreementProofTreeDepthColorSeed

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

namespace Boards

def left (N : Term n) (ar : Proof Δ (.eq (fst s) (fst (Anchor.initial N)))) :
    Proof Δ (Picture.valid s (leftDot N)) := by
  have time : Proof Δ (.eq (Travel.stamp (leftDot N)) .zero) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hist : Proof Δ (.eq (history (leftDot N)) .zero) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  have pos := first (ar.eqTrans (pagesEq N))
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ time.symmEq) (Grid.inside pos))
    ((mapTwo (Inputs.check Picture.test) ((mapOne Lists.size hist).eqTrans sizeNil)
      (.refl _)).eqTrans (Inputs.empty _ _))

def right (N : Term n) (pos : Proof Δ (Travel.slot (dots (Anchor.initial N)) .zero (leftDot N))) :
    Proof Δ (Picture.valid (Anchor.initial N) (rightDot N)) := by
  let a := rightDot N
  let s := Anchor.initial N
  let u := secondPage N
  have time : Proof Δ (.eq (Travel.stamp a) .one) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hist : Proof Δ (.eq (history a) (push .zero .zero)) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  have past : Proof Δ (Travel.slot (fst s) (Travel.stamp a) u) :=
    (mapTwo Lists.lookup (.refl _) time).eqTrans (second (pagesEq N))
  have saved : Proof Δ (Travel.slot (dots (view s u)) .zero (leftDot N)) :=
    first ((Archive.points s u).eqTrans (pairFields.left _ _))
  have len := (mapOne Lists.size hist).eqTrans ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))
  refine Picture.build (Grid.inside past) ?_
  intro P i lt
  have ei := withinZero (TreeScan.Inst.strip (replaceBound (PRA.under P len) (.refl _) lt))
  have e := (mapTwo getDefault (.refl (history a)) ei).eqTrans (PRA.under P (Inputs.value (first hist)))
  have rel := Ledger.coordinates (PRA.under P saved) (PRA.under P pos) (.refl _) (.refl _)
  refine Picture.changePage (PRA.under P (Inputs.value past).symmEq) (.conjIntro ?_ (.conjIntro ?_ ?_))
  · exact replaceBound (mapOne Lists.size (Archive.points s u)) (mapOne .succ ei.symmEq)
      (PRA.under P (Grid.inside saved))
  · exact replaceBound (.refl _) (mapOne .succ e.symmEq) (PRA.under P (Grid.inside pos))
  · exact Ledger.transitive (Ledger.reflex _ ei) (Ledger.transitive rel (Ledger.reflex _ e.symmEq))

end Boards
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
