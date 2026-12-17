import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackMembership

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

open Annotation (origin)
variable {images : Term n}

def returnEvidence
    (call : Proof Δ (Track.caller N p s log f x t r v images h y (Env.obj y)))
    (board : Proof Δ (Color.Checked.state s))
    (data : Proof Δ (evidenceAt labels tape N p s log y h arg c)) :
    Proof Δ (evidenceAt labels tape N p (Mixed.boardFor s t) log v f (Cert.sent (origin t) arg)
      (Path.Copy.rebuildAt t v f arg c (Env.obj v) images y h)) := by
  have same := Proof.conjLeft (Proof.conjRight call)
  have num := Proof.conjLeft (Proof.conjRight (Proof.conjRight call))
  have rank := Proof.conjRight same
  have value := Proof.conjLeft (Proof.conjLeft call)
  have dst := Path.LedgerCopy.nextBoard call board
  exact copyEvidence (key := f)
    (.conjIntro (beginWalk (.conjLeft (.conjLeft data)) call)
      (.conjIntro (replaceBound (.refl _) rank (withinSelf _))
        (.conjIntro (.conjIntro (Proof.conjLeft same).symmEq rank.symmEq) num.symmEq)))
    (.conjRight value) board (Color.Checked.coherentAt dst) data

def resumeWith
    (old : Archives Δ labels tape ((source driver).budget p) p s log stack trees)
    (saved : Proof Δ (LeftPlan.saved ((source driver).budget p) p s log stack trees))
    (safe : Proof Δ (Depth.sites gate log)) (past : Proof Δ (origins log))
    (clr : Proof Δ (Clear.archive log))
    (call : Proof Δ (Track.caller ((source driver).budget p) p s log (sourceF r) x t r
      (Annotation.frame t) images h y (Env.obj y)))
    (data : Proof Δ (evidenceAt labels tape ((source driver).budget p) p s log y h arg c))
    (run : Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Exit.next (tableAt p) (Mixed.frameFor t) (Annotation.deps t) arg (origin t)))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have archive := old.frozen.pagesOk
  have board := LeftPlan.Pages.board archive
  have ev := returnEvidence call board data
  have draw := Proof.conjRight ev
  have head := Body.store (.conjIntro (.conjLeft ev) (.conjLeft draw)) (.conjLeft (.conjRight draw))
  have acc := (Track.read (Proof.conjLeft call)).acc
  have ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p s (sourceF r) (Mixed.payload t) t) :=
    .conjIntro (.refl _) (.conjRight acc.value)
  have resumed := LeftPlan.rejoin old.frozen acc.index ticket (LeftPlan.Pages.resume archive ticket) head
  have ready := Full.completeReturn old.frozen old.saved acc.index ticket resumed
    (Proof.conjRight (Proof.conjRight draw))
    (TapeGeometry.evolve (fun h => h) (.conjLeft archive) board (LeftPlan.Pages.records archive) old.tapeOk)
  exact Full.resolveReturn ⟨LeftPlan.landing safe saved call run head,safe,past,acc.index,ticket⟩
    clr ready step special

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
