import TimeTravelZF.TripAgreementProofTreeDepthGraphCases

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

/-- A draw of length one ends with a roof. Its graph is saturated on
the enlarged domain, so it supplies both directions of agreement. -/
def drawOne (N s x : Term n) {y : Term n}
    (bound : Proof Δ (Internal.lower (plus (plus (count s) .one) .one) (.unary .succ y))) :
    Proof Δ (agrees (output N s x .one) y y) := by
  let u := loop N (mid N s x .one) .zero
  have e : Proof Δ (.eq (output N s x .one) (born N u .zero)) :=
    loopNext N (mid N s x .one) .zero
  have pos := replaceBound (outputCount N s x .one).symmEq (.refl _) bound
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))
  have good := replaceBound len (.refl _) pos
  have self : Proof Δ (same (born N u .zero) y y) :=
    changeMem ((graphEq N u .zero).eqTrans (mapOne .leftCode (updateEq u .zero)))
      (Grid.reflexive _ _ (replaceBound (countNext N u .zero) (.refl _) good))
  have edge := moveSame e (Proof.conjIntro good (Proof.conjIntro good self))
  have hit := Proof.conjRight (Proof.conjRight edge)
  exact .conjIntro pos (.conjIntro pos (.conjIntro hit hit))

def roofSelf (N s g : Term n) :
    let y := plus (count s) .one
    Proof Δ (agrees (Reindex.board N g s) y y) :=
  drawOne N s (index s g) (replaceBound
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))).symmEq (.refl _) (withinSelf _))

def bankSelf (N s g : Term n) :
    let y := plus (count s) (.numeral 6)
    Proof Δ (agrees (Multi.bankBoard N s g) y y) := by
  have e := (outputCount (Δ := Δ) N s (index s g) (.numeral 3)).eqTrans
    ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum 3 3)))
  have len := (mapTwo .add e (.refl .one)).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _)))
  exact drawOne N (Multi.firstBank N s g) (Multi.bankBase s)
    (extendBound (fitOfGap (.refl _)) (replaceBound len.symmEq (.refl _) (withinSelf _)))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
