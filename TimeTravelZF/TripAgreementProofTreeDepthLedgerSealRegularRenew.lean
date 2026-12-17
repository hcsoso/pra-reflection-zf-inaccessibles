import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularReceiver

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

open Annotation (origin)
open Track.Batch (noteAt)
variable {arg out tape : Term n}

/-- The returned overlap itself supplies the edge used by the next instruction.
The denial is the first dependency of this very continuation. -/
def renew (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (complete : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    let N := (source driver).budget p
    let b := Mixed.boardFor s t
    let h := Mixed.traceFor g t
    let x := Cert.sent (origin t) arg
    let z := noteAt (receiver stack r)
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor (wholeTape h b (lhs x)) z)
      (Mixed.boardFor (offered N h b (lhs x)) z)
      (Mixed.nextFor z (argument b (Facts.pt (Annotation.frame t) .zero) (lhs x)
        (hd (Annotation.deps t)) (lhs (rhs x)))) := by
  have control := Gate.restoreAt s row (Proof.conjLeft (Proof.conjRight complete))
  have shape := Proof.conjLeft (Proof.conjRight (checkedRow row))
  have kind := (mapOne .leftCode shape).eqTrans (pairFields.left _ _)
  have edge := Proof.conjRight (challenge old complete row)
  exact renewedReturn (Minimum.Reply.recodeSpecial old) kind (.conjLeft control) (.conjRight control)
    edge (Track.currentTicket (resolve old row)) (destination old row)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
