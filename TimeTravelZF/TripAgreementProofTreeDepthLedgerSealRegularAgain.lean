import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularFront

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

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

open SetLog (withSets)
open Annotation (origin)
variable {arg out : Term n}

def renewedWrite (old : SpecialReturn Δ driver (withSets Gate.code) p i g s log stack trees t r arg out)
    (active : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (clear : Proof Δ (Clear.archive log))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one))
    (deny : let N := (source driver).budget p
            let board := Mixed.boardFor s t
            let hist := Mixed.traceFor g t
            let y := lhs (Cert.sent (origin t) arg)
            Entry Δ (pinLabels labels board) (pinLabels tape board) N p (pinned N hist board y) log
              (frame (Facts.pt (Annotation.frame t) .zero) y) (neg goal) (hd (Annotation.deps t)) b) :
    let x := Cert.sent (origin t) arg
    let z := pointer out
    Proof Δ (registered labels tape ((source driver).budget p) p (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Facts.pt (Annotation.frame t) .zero) (lhs x) (hd (Annotation.deps t)) (lhs (rhs x))
      log stack trees (Mixed.frameFor t) (push (sourceF r) (Links.context r)) (push x (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r))) b) := by
  have ok := Proof.conjLeft (Proof.conjRight old.back.run.state)
  have budget := Proof.conjLeft (Gate.restoreAt s row (Proof.conjLeft (Proof.conjRight active)))
  have cap := large (Δ := Δ) driver p
  have pos := positiveOf (withinPrev (replaceBound budget.symmEq (.refl _) (Birth.predLower cap)))
  have pinState := pinBlock (lhs (Cert.sent (origin t) arg)) ok pos (Snapshot.restored old active)
  exact write ok pos (withinPrev cap) (.conjIntro old.sites old.past) clear pinState deny
    (overlapEvidence pinState (.conjLeft (checkedRow row)) (repsAt old.zero row))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
