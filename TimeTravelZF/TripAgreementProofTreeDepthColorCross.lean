import TimeTravelZF.TripAgreementProofTreeDepthColorZip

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

def link (s u x y : Term n) := Formula.conj (validAt (width u) x)
  (.conj (validAt (count s) y) (related (view s u) x s y))

def cross (a d v j z : Term n) (h : Proof Δ (link s u x y)) :
    Proof Δ (endpoints (result s a d u v j z) x (plus (width u) y)) := by
  have l := Proof.conjLeft h
  have r := Proof.conjLeft (Proof.conjRight h)
  have e := (countTrip (Δ := Δ) s a d u v j z).symmEq
  have ds := mapOne Lists.size (Archive.points (Δ := Δ) s u)
  exact .conjIntro (replaceBound e (.refl _) (oldBound s l))
    (.conjIntro (replaceBound e (.refl _) (Grid.offset _ r))
      (Ledger.transitive (Ledger.reverse (Ledger.thaw a d v j z (replaceBound ds.symmEq (.refl _) l)))
        (Ledger.transitive (.conjRight (.conjRight h)) (Ledger.trip _ _ _ _ _ _ r))))

def Paired (Δ : List (Formula n)) (s u v a : Term n) := ∀ {P : Formula n} {i : Term n},
  Proof (P :: Δ) (inRange (history v) i) → Proof (P :: Δ) (inRange (history a) i) →
  Proof (P :: Δ) (link s u (Env.get (history v) i) (Env.get (history a) i))

def linkedPairs (d j z : Term n) (hyp : Paired Δ s u v a) :
    Proof Δ (valid (result s a d u v j z)
      (.binary Lists.zipEdges (history v) (shift (history a) (width u)))) := by
  refine zip _ _ ?_
  intro P i left right
  have len := Proof.conjLeft (shiftedHistory (Δ := P :: Δ) (history a) .zero (width u))
  have r := replaceBound len (.refl _) right
  have e := Inputs.value (shiftHit (width u) (Inputs.available r))
  exact cast (.refl _) e.symmEq (cross a d v j z (hyp left r))

end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
