import TimeTravelZF.TripAgreementProofTreeDepthColorCopy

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

def splitLast (hit : Proof Δ (mem (snoc g a) x))
    (prev : Proof (mem g x :: Δ) R) (last : Proof (.eq a x :: Δ) R) : Proof Δ R := by
  refine splitCat (changeMem (extendEq _ _).symmEq hit) prev ?_
  exact splitMem assumeEq (PRA.under _ (.impIntro last))
    (.impIntro (.absurd (.impElim (nilFalse _) assumeEq)))

def create (N s x : Term n) : Proof Δ (valid (born N s x) (newborn N s x)) := by
  let a := newborn N s x
  let t := born N s x
  have time : Proof Δ (.eq (Travel.stamp a) (size (fst s))) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hist : Proof Δ (.eq (history a) (indices (count s))) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  have past : Proof Δ (Travel.slot (fst t) (Travel.stamp a) (snd s)) :=
    (mapTwo Lists.lookup (Birth.archive _ _ _) time).eqTrans (last _ _)
  refine build (Grid.inside past) ?_
  intro P i lt
  have pos := replaceBound ((mapOne Lists.size (PRA.under P hist)).eqTrans (rangeSize _)) (.refl _) lt
  have e := Inputs.value ((mapTwo Lists.lookup (PRA.under P hist) (.refl i)).eqTrans (rangeSlot pos))
  have src := Inputs.available pos
  have dst := Birth.oldSlot N x src
  have ds : Proof (P :: Δ) (related (view t (snd s)) i s i) :=
    identical _ (Archive.points t (snd s))
  have rel := Ledger.coordinates src dst (.refl _) (.refl _)
  refine changePage (PRA.under P (Inputs.value past).symmEq) (.conjIntro pos (.conjIntro ?_ ?_))
  · exact replaceBound (.refl _) (mapOne .succ e.symmEq) (Grid.inside dst)
  · exact Ledger.transitive ds (Ledger.transitive rel (Ledger.reflex t e.symmEq))

def birth (N x : Term n) (h : Proof Δ (all s)) : Proof Δ (all (born N s x)) := by
  refine collect ?_
  intro P i lt
  have hit := changeMem (Birth.list _ _ _).symmEq (slotMem (Inputs.available lt))
  exact splitLast hit (extend _ _ (get (PRA.under _ (PRA.under P h)) (Reindex.search assumeEq)))
    (change (Proof.symmEq assumeEq) (create _ _ _))

end Picture
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
