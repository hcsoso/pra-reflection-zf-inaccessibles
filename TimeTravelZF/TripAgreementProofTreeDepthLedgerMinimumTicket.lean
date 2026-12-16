import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumPages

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

namespace Minimum
def stackTicket (p pc frame deps : Term n) (len : Proof Δ (.eq (width u) (.unary .succ j)))
    (live : Proof Δ (Denials.live N s y z j b c u v f)) :
    Proof Δ (Mixed.ticket N p s f (Travel.denial y z frame deps)
      (Annotation.encode y z j b c u v pc .zero frame deps)) := by
  have eq := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 6))
    (mapTwo .pairCode (.refl y) (mapTwo .pairCode (.refl z)
      (mapTwo .pairCode (destZero pc frame) (.refl deps))))
  exact Mixed.changePayload eq.symmEq (Mixed.construct _ _ (.conjIntro len
    (.conjIntro (.impIntro (.absurd (.impElim (branchAssumption _) (.refl .zero)))) live)))

def stackTarget (log f y z j b c u v pc w ctx xs ann refs : Term n) :
    Proof Δ (.eq (Links.target (Annotation.encode y z j b c u v pc .zero w xs)
      (Links.ref (size log) f ctx ann refs))
      (Mixed.item (size log) f j v pc .zero w u ctx xs ann refs)) := by
  let r := Links.ref (size log) f ctx ann refs
  have e0 := Proof.refl (Δ := Δ) r
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have data := mapTwo .pairCode (.refl u)
    (mapTwo .pairCode (Annotation.head e2) (mapTwo .pairCode (.refl xs) (Annotation.head e3)))
  exact (Links.encoded _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (mapTwo .pairCode (Annotation.head e0)
    (mapTwo .pairCode (Annotation.head e1)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode data (Annotation.tail e3)))))

def stackHit (log f y z j b c u v pc w ctx xs ann refs : Term n) :
    let next := Mixed.insert log f j v pc w u ctx xs ann refs
    Proof Δ (Links.pointsTo next (size next) f (Annotation.encode y z j b c u v pc .zero w xs)
      (Links.ref (size log) f ctx ann refs)) := by
  let r := Links.ref (size log) f ctx ann refs
  let row := Mixed.item (size log) f j v pc .zero w u ctx xs ann refs
  have k : Proof Δ (.eq (Links.number r) (size log)) := pairFields.left _ _
  have src : Proof Δ (.eq (sourceF r) f) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hit := (mapTwo Lists.lookup (.refl (snoc log row)) k).eqTrans (Birth.last log row)
  have lt := replaceBound (Birth.length log row).symmEq (mapOne .succ k.symmEq)
    (withinSelf (.unary .succ (size log)))
  exact .conjIntro lt (.conjIntro
    (hit.eqTrans (mapOne .succ (stackTarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq))
    (formulaEq src.symmEq))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
