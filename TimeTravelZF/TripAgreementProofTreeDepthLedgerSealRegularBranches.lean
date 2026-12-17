import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularIteration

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

namespace Snapshot
variable {tape : Term n}
open Support.Check.Origin (blank)

open Annotation (origin)
open Track.Batch (noteAt refAt)
variable {arg out : Term n}

def initialBlock (old : Running Δ driver gate p j g s (Funding.terminal 20 (pair i a) ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (ok : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs)) :
    let N := (source driver).budget p
    Proof Δ (holds N (offered N g s (Facts.pt w i)) (endLabels labels s) (endLabels tape s)
      p log stack trees w ctx xs ann refs ms cs) :=
  offer _ (.conjLeft (.conjRight old.run.site.sync.state))
    (positiveOf (withinPrev (Funding.enough old.run.funds.localBound))) (.conjIntro old.data ok)

def restored (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (ok : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let z := pointer out
    Proof Δ (holds ((source driver).budget p) (Mixed.boardFor s t) labels tape p log stack trees
      (Mixed.frameFor t) (push (sourceF r) (Links.context r)) (push (Cert.sent (origin t) arg) (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))) :=
  .conjIntro old.back.data (.conjIntro (.conjIntro
    (.conjRight (.conjRight (.conjLeft (.conjLeft ok)))) (.conjRight (.conjLeft ok)))
    (.conjRight (.conjRight ok)))

def renewedBlock (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (ok : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    let N := (source driver).budget p
    let b := Mixed.boardFor s t
    let h := Mixed.traceFor g t
    let x := Cert.sent (origin t) arg
    let z := pointer out
    Proof Δ (holds N (offered N h b (lhs x)) (endLabels labels b) (endLabels tape b)
      p log stack trees (Mixed.frameFor t) (push (sourceF r) (Links.context r)) (push x (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))) := by
  have budget := Proof.conjLeft (Gate.restoreAt s row (Proof.conjLeft (Proof.conjRight ok)))
  have cap := large (Δ := Δ) driver p
  have pos := positiveOf (withinPrev (replaceBound budget.symmEq (.refl _) (Birth.predLower cap)))
  exact offer _ (.conjLeft (.conjRight old.back.run.state)) pos (restored old ok)

end Snapshot

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
