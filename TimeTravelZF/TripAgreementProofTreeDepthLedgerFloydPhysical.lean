import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydLift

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

namespace Floyd

def physical (s : Term n) :=
  Formula.conj (boardClosed s) (.conj (Symmetry.symmetric (Travel.graph s))
    (Action.valid (count s) (Travel.graph s) (Birth.below s)))

def actAt (len : Proof Δ (.eq a d)) (eq : Proof Δ (.eq x g)) (lt : Proof Δ (.eq y h))
    (ok : Proof Δ (Action.valid d g h)) : Proof Δ (Action.valid a x y) :=
  (mapTwo (Inputs.check (nest (nest Action.test))) len
    (mapTwo .pairCode len (mapTwo .pairCode eq lt))).eqTrans ok

def physicalAt (len : Proof Δ (.eq (count s) d)) (eq : Proof Δ (.eq (diagram s) (sat d g h))) :
    Proof Δ (physical s) :=
  .conjIntro (saturate len eq) (.conjIntro
    (Symmetry.change (mapOne .leftCode eq) (Symmetry.satSym _ _ _))
    (actAt len ((mapOne .leftCode eq).eqTrans (satEq d g h))
      ((mapOne .rightCode eq).eqTrans (downEq d g h)) (Action.close (Action.initial d g h))))

def birthPhysical (N s t : Term n) : Proof Δ (physical (born N s t)) := by
  have rest := (mapOne .rightCode (Birth.board (Δ := Δ) N s t)).eqTrans (pairFields.right _ _)
  exact physicalAt (countNext N s t)
    (((mapOne .leftCode rest).eqTrans (pairFields.left _ _)).eqTrans (Birth.updateEq s t))

def drawPhysical (N s x k : Term n) : Proof Δ (physical (output N s x (.unary .succ k))) := by
  have e := loopNext (Δ := Δ) N (mid N s x (.unary .succ k)) k
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))
  have diag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e))
  have h := birthPhysical (Δ := Δ) N (loop N (mid N s x (.unary .succ k)) k) .zero
  exact .conjIntro (drawClosed _ _ _ _) (.conjIntro (Symmetry.draw _ _ _ _)
    (actAt len (mapOne .leftCode diag) (mapOne .rightCode diag) (.conjRight (.conjRight h))))

def tripPhysical (s a d u v j z : Term n) : Proof Δ (physical (result s a d u v j z)) :=
  physicalAt (countTrip _ _ _ _ _ _ _) (pasteBoth _ _ _ _ _ _ _)

def replaceLeft (ok : Proof Δ (physical s)) (same : Proof Δ (boundedSame s a b))
    (edge : Proof Δ (boundedEdge s b c)) : Proof Δ (boundedEdge s a c) := by
  have l := Proof.conjLeft same
  have r := Proof.conjLeft (Proof.conjRight edge)
  have laws := Action.read (Proof.conjRight (Proof.conjRight ok)) l (Proof.conjLeft edge) r
  exact .conjIntro l (.conjIntro r
    (.impElim (.conjLeft (.impElim laws (.conjRight (.conjRight same)))) (.conjRight (.conjRight edge))))

def replaceRight (ok : Proof Δ (physical s)) (edge : Proof Δ (boundedEdge s c a))
    (same : Proof Δ (boundedSame s a b)) : Proof Δ (boundedEdge s c b) := by
  have l := Proof.conjLeft edge
  have r := Proof.conjLeft (Proof.conjRight same)
  have laws := Action.read (Proof.conjRight (Proof.conjRight ok)) (Proof.conjLeft same) r l
  exact .conjIntro l (.conjIntro r
    (.impElim (.conjRight (.impElim laws (.conjRight (.conjRight same)))) (.conjRight (.conjRight edge))))

def transportOrder (ok : Proof Δ (physical s)) (edge : Proof Δ (boundedEdge s a b))
    (left : Proof Δ (boundedSame s a i)) (right : Proof Δ (boundedSame s b j)) :
    Proof Δ (boundedEdge s i j) :=
  replaceRight ok (replaceLeft ok (Symmetry.reverse (.conjLeft (.conjRight ok)) left) edge) right

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
