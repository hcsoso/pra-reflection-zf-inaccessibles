import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumSites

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

namespace Minimum.Build

def continueAt {arg : Term n}
    (safe : Proof Δ (destinations gate log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (data : Proof Δ (invoked labels ((source driver).budget p) p s log stack trees ctx ann refs cs f arg c))
    (run : let t := pick ctx ann (neg f)
      Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p i R) : Proof Δ R := by
  have sites := Proof.conjLeft safe
  have past := Proof.conjRight safe
  have path := Store.route (Proof.conjLeft sites) rows denied
  have back := Store.land rows denied path run (Proof.conjLeft data)
  exact resolve ⟨back,sites,past,resumeAfter (PRA.under _ sites) (PRA.under _ past)
    (PRA.under _ rows) (PRA.under _ denied) (liftLanding _ back) (branchAssumption _)⟩
    (Proof.conjRight data) step special

/-- The normal and special continuations receive the same archived
proofs that were built while computing this instruction. -/
def dispatchMinimum (A : F) (t : Num) (ok : Accepts gate A)
    (old : Running Δ driver (funded gate) p i g s (Funding.terminal 26 (operands A t a) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (checks : Proof Δ (Ledger.checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (hit : Proof Δ (mem ctx (val (form (A.instN t)))))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver (funded gate) p i R)
    (special : ∀ {F : Formula n}, Trigger (F :: Δ) driver (funded gate) p i R) : Proof Δ R := by
  have paid := payment (Proof.conjLeft old.sites) old.data denied
  have budget : Proof Δ (funds A ((source driver).budget p) s w) :=
    .conjIntro paid (.conjIntro old.early (.conjIntro bound old.live))
  let k := Truth.value w t
  let x := Anchor.index s g
  have safe := keepDestinations A x k ok budget old.data old.sites old.past denied
  have rows := Proof.conjLeft (original A x k budget old.data checks denied)
  have request := emitMinimum A t g a pc budget old.data checks denied hit
  have run := trip A t old.run.site.sync (enough old.run.funds.localBound)
    (Proof.conjLeft old.sites) old.data denied (Proof.conjLeft request)
  exact continueAt safe rows denied (Proof.conjRight (Proof.conjRight request)) run step special

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
