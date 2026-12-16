import TimeTravelZF.TripAgreementProofTreeDepthRange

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

/-- A proof constructor for reflexivity at every in-range handle. -/
def Diagonal (Δ : List (Formula n)) (s : Term n) :=
  ∀ {y : Term n}, Proof Δ (validAt (count s) y) → Proof Δ (agrees s y y)

def seedDiagonal (N : Term n) : Diagonal Δ (initial N) := by
  intro y bound
  have ds := (mapOne .leftCode (seedBoard (Δ := Δ) N)).eqTrans (pairFields.left _ _)
  have len : Proof Δ (.eq (count (initial N)) (.numeral 2)) :=
    (mapOne Lists.size ds).eqTrans ((sizeCons _ _).eqTrans
      (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))))
  have graph := (mapOne .leftCode ((mapOne .leftCode (seedRest (Δ := Δ) N)).eqTrans
    (pairFields.left _ _))).eqTrans (pairFields.left _ _)
  have bit := replaceBound len (.refl _) bound
  have refl : Proof Δ (same (initial N) y y) := by
    refine Env.onList y ?_ ?_
    · have e : Proof (.eq y .zero :: Δ) (.eq y .zero) := assumeEq
      exact (mapTwo Lists.member (PRA.under _ graph) (mapTwo .pairCode e e)).eqTrans (memHead _ _)
    · have nz : Proof (nonzeroTerm y :: Δ) (nonzeroTerm y) := branchAssumption _
      have e := between ((mapTwo .sub (.refl _) (atLeastOne nz).symmEq).eqTrans (subBound _ _))
        (diffLive (PRA.under _ bit))
      exact (mapTwo Lists.member (PRA.under _ graph) (mapTwo .pairCode e e)).eqTrans
        (memTail _ (memHead _ _))
  exact .conjIntro bound (.conjIntro bound (.conjIntro refl refl))

def drawDiagonal (N s x k : Term n) : Diagonal Δ (output N s x (.unary .succ k)) := by
  intro y pos
  let u := loop N (mid N s x (.unary .succ k)) k
  have e : Proof Δ (.eq (output N s x (.unary .succ k)) (born N u .zero)) :=
    loopNext N (mid N s x (.unary .succ k)) k
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))
  have good := replaceBound len (.refl _) pos
  have self : Proof Δ (same (born N u .zero) y y) :=
    changeMem ((graphEq N u .zero).eqTrans (mapOne .leftCode (updateEq u .zero)))
      (Grid.reflexive _ _ (replaceBound (countNext N u .zero) (.refl _) good))
  have edge := moveSame e (Proof.conjIntro good (Proof.conjIntro good self))
  have hit := Proof.conjRight (Proof.conjRight edge)
  exact .conjIntro pos (.conjIntro pos (.conjIntro hit hit))

def tripDiagonal (s a d u v j z : Term n) : Diagonal Δ (result s a d u v j z) := by
  intro y pos
  have e := resultRefl a d v j z (replaceBound (countTrip _ _ _ _ _ _ _) (.refl _) pos)
  exact .conjIntro pos (.conjIntro pos (.conjIntro e e))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
