import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanChecked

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def saved (N p s log stack trees : Term n) :=
  Formula.conj (Track.Batch.Pages.valid N p s log stack) (Store.valid N p s log stack trees)

def savedAt (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (saved N p s log stack trees) :=
  .conjIntro (.conjLeft (.conjLeft old)) (.conjLeft (.conjRight old))

def moveSaved (a d b v j z : Term n) (old : Proof Δ (saved N p s log stack trees)) :
    Proof Δ (saved N p (result s a d b v j z) log stack trees) :=
  .conjIntro (Track.Batch.Pages.trip _ _ _ _ _ _ (.conjLeft old))
    (Store.trip _ _ _ _ _ _ (.conjRight old))

def tail (old : Proof Δ (saved N p s log stack trees))
    (site : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (Store.state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (Links.context r) (Annotation.deps t) (notes r) (children r)
      (Env.get stack (Links.number r)) (Env.get trees (Links.number r))) := by
  have past := Proof.conjLeft old
  have archive := Proof.conjRight old
  have data := Store.fetch archive site
  exact .conjIntro (.conjIntro (Track.Batch.Pages.trip _ _ _ _ _ _ past)
    (returnTail _ _ _ _ _ _ (Track.Batch.Pages.fetch past site)))
    (.conjIntro (Store.trip _ _ _ _ _ _ archive)
      (.conjIntro (Context.reframe (Context.branchEnv _ _) (Move.restore _ _ _ _ _ (.conjLeft data)))
        (.conjRight data)))

def restore (old : Proof Δ (saved N p s log stack trees))
    (site : Proof Δ (pointsTo log (size log) f t r))
    (head : Proof Δ (Body.holds labels tape bound N p (Mixed.boardFor s t) log
      (Annotation.frame t) (sourceF r) (sent (origin t) arg) out)) :
    Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out) := by
  have row := Context.take (Minimum.Reply.front (Proof.conjLeft head))
  exact Store.reframe (Store.destinationEnv t) (Store.enter (tail old site)
    (Context.changeEnv (Context.branchEnv _ _) row))

def landing {m : Term n}
    (safe : Proof Δ (Depth.sites gate log))
    (old : Proof Δ (saved ((source driver).budget p) p s log stack trees))
    (call : Proof Δ (Track.caller ((source driver).budget p) p s log f x t r (Annotation.frame t) m h y q))
    (run : Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Exit.next (tableAt p) (Mixed.frameFor t) (Annotation.deps t) arg (origin t)))
    (head : Proof Δ (Body.holds labels tape bound ((source driver).budget p) p
      (Mixed.boardFor s t) log (Annotation.frame t) (sourceF r) (sent (origin t) arg) out)) :
    Store.Landing Δ driver gate p i g s log stack trees t r arg out := by
  have D := Track.read (Proof.conjLeft call)
  have site := Mixed.fetch (Proof.conjLeft safe) D.acc.index
  have rule := Proof.conjLeft (Proof.conjRight (Proof.conjRight D.acc.value))
  have jump : Proof Δ (routes (tableAt p) (Annotation.left t) (counter t) (Annotation.frame t)) :=
    .conjIntro (.impIntro (.conjLeft (.impElim (PRA.under _ (.conjLeft site)) assumeEq)))
      (.impIntro (.conjLeft (.conjRight (.impElim (PRA.under _ rule) (branchAssumption _)))))
  exact ⟨Cert.Vault.Special.recode (Cert.Vault.Special.returned _ _ _ jump) run,
    site,Store.liveReturn D.rows,restore old D.acc.index head⟩

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
