import TimeTravelZF.TripAgreementProofTreeDepthColorGuards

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

def relocate (e : Proof Δ (.eq u v)) (pos : Proof Δ (validAt (count t) k))
    (rel : Proof Δ (related s j t k)) (h : Proof Δ (link s u i j)) :
    Proof Δ (link t v i k) := by
  have ds := (Archive.points (Δ := Δ) t v).eqTrans
    ((mapOne .leftCode e.symmEq).eqTrans (Archive.points s u).symmEq)
  exact .conjIntro (replaceBound (mapOne Lists.size (mapOne .leftCode e)) (.refl _) (.conjLeft h))
    (.conjIntro pos (Ledger.transitive (identical _ ds)
      (Ledger.transitive (.conjRight (.conjRight h)) rel)))

def transport (h : Proof Δ (valid s a))
    (past : Proof Δ (Travel.slot (fst t) (Travel.stamp a) (page s a)))
    (move : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (validAt (count s) i) →
      Proof (P :: Δ) (.conj (validAt (count t) i) (related s i t i))) :
    Proof Δ (valid t a) := by
  refine build (Grid.inside past) ?_
  intro P i lt
  have src := read (PRA.under P h) lt
  have moved := move (Proof.conjLeft (Proof.conjRight src))
  exact relocate (PRA.under P (Inputs.value past).symmEq) (.conjLeft moved) (.conjRight moved) src

def extend (N x : Term n) (h : Proof Δ (valid s a)) :
    Proof Δ (valid (born N s x) a) := by
  refine transport h ((mapTwo Lists.lookup (Birth.archive _ _ _) (.refl _)).eqTrans
    (keep _ (Inputs.available (.conjLeft h)))) ?_
  intro P i lt
  have src := Inputs.available lt
  exact .conjIntro (replaceBound (countNext _ _ _).symmEq (.refl _) (withinNext lt))
    (Ledger.coordinates src (Birth.oldSlot _ _ src) (.refl _) (.refl _))

def restore (b d v j z : Term n) (h : Proof Δ (valid (view s u) a)) :
    Proof Δ (valid (result s b d u v j z) a) := by
  have e : Proof Δ (.eq (fst (result s b d u v j z)) (fst (view s u))) :=
    (pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq
  refine transport h ((mapTwo Lists.lookup e (.refl _)).eqTrans (Inputs.available (.conjLeft h))) ?_
  intro P i lt
  have pos := replaceBound (mapOne Lists.size (Archive.points s u)) (.refl _) lt
  exact .conjIntro (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _) (oldBound s pos))
    (Ledger.thaw _ _ _ _ _ lt)

def change (e : Proof Δ (.eq a b)) (h : Proof Δ (valid s b)) : Proof Δ (valid s a) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ (mapOne .leftCode (mapOne .rightCode e.symmEq)))
    (.conjLeft h)) ((mapTwo (Inputs.check test)
      (mapOne Lists.size (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode e))))
      (mapTwo .pairCode (.refl _) e)).eqTrans (.conjRight h))

end Picture
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
