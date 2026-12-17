import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularPin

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
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Regular
open TriggerDraw

def offset (s : Term n) := plus (count s) (plus (remainingPads s) (remainingPads s))
def savedWidth (s : Term n) := plus (offset s) (.numeral 2)
def firstRoof (s : Term n) := plus (savedWidth s) (.numeral 2)

def pinnedWidth (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (count (pinned N g s y)) (savedWidth s)) := by
  have w := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (padding ok pos))))
  exact (outputCount _ _ _ _).eqTrans ((addAssoc _ _ _).eqTrans
    (mapTwo .add w (numeralSum 1 1)))

def savedPosition (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (plus (count (pinned N g s y)) (.numeral 2)) (firstRoof s)) :=
  mapTwo .add (pinnedWidth y ok pos) (.refl _)

def offerWidth (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (count (offered N g s y)) (plus (firstRoof s) (.numeral 2))) :=
  (outputCount _ _ _ _).eqTrans (mapTwo .add (savedPosition y ok pos) (.refl _))

def pinControls (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (controls (pinned N g s y)) (pair N (.unary .succ y))) :=
  Birth.reset N y .one (lastUnit ok pos)

def offerControls (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (large : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (.eq (controls (offered N g s y)) (pair (.unary .pred N) (.unary .succ y))) := by
  have ctrl := pinControls y ok pos
  have credit := (mapOne .leftCode ctrl).eqTrans (pairFields.left _ _)
  have ptr := (mapOne .rightCode ctrl).eqTrans (pairFields.right _ _)
  have room := replaceBound credit.symmEq (.refl _) large
  exact (Birth.decrement _ _ _ (Birth.notLast room)).eqTrans (mapTwo .pairCode (mapOne .pred credit) ptr)

def renewalGuard (e : Proof Δ (.eq (pin s) (.unary .succ x))) (edge : Proof Δ (boundedEdge s y x)) :
    Proof Δ (pinGuard s y (pin s)) :=
  .impIntro (PRA.under _ (TriggerDraw.shiftEdge (.refl _)
    ((mapOne .pred e).eqTrans (predSucc _)).symmEq edge))

def initialPlay (ok : Proof Δ (Anchor.valid N g s)) (room : Proof Δ (Reindex.room s))
    (large : Proof Δ (Internal.lower N (.numeral 2))) (clear : Proof Δ (.eq (pin s) .zero))
    (edge : Proof Δ (boundedEdge s y a)) :
    Multi.Played Δ N g s (moves g s y) (wholeTape g s y) (offered N g s y) :=
  play ok room large (.conjLeft edge) (Birth.unpinned _ clear)

def renewedPlay (ok : Proof Δ (Anchor.valid N g s))
    (large : Proof Δ (Internal.lower N (.numeral 3)))
    (credit : Proof Δ (.eq (amount s) (.unary .pred N)))
    (e : Proof Δ (.eq (pin s) (.unary .succ x))) (edge : Proof Δ (boundedEdge s y x)) :
    Multi.Played Δ N g s (moves g s y) (wholeTape g s y) (offered N g s y) :=
  play ok (replaceBound credit.symmEq (.refl _) (Birth.predLower large))
    (withinPrev large) (.conjLeft edge) (renewalGuard e edge)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
