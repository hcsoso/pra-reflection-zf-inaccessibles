import TimeTravelZF.TripAgreementProofTreeStoreLive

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg selected)
open Inputs (pick)
open Cert (sent)
open Annotation (keyData markData markDot keyDot)
open Reindex Lowering Placement Funding
variable {gate : Program 1} {driver : Program 4}

structure Route (Δ : List (Formula n)) (gate : Program 1) (N p s ctx xs f t r : Term n) where
  sel : Proof Δ (selected ctx xs (neg f) (Mixed.payload t))
  ret : Proof Δ (Denials.live N s (keyDot t) (markDot t) (origin t) (keyData t) (markData t)
    (Annotation.page t) (Annotation.pivot t) f)
  site : Proof Δ (Mixed.destination gate t r)
  jump : Proof Δ (routes (tableAt p) (Annotation.left t) (counter t) (Annotation.frame t))

/-- Only the destination test is needed from the old auxiliary archives. -/
def route (sites : Proof Δ (Mixed.sites gate log))
    (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) :
    Route Δ gate N p s ctx xs f (pick ctx ann (neg f)) (pick ctx refs (neg f)) := by
  have call := selectedCall (Proof.conjRight (Proof.conjLeft old)) denied
  have c := Track.fromPending call
  have site := Mixed.fetch sites (Proof.conjLeft (Track.useCaller c))
  have ok := Track.currentTicket c
  have rule := Proof.conjLeft (Proof.conjRight (Proof.conjRight ok))
  exact ⟨Track.chosen call,.conjRight (.conjRight (.conjRight ok)),site,
    .conjIntro (.impIntro (.conjLeft (.impElim (PRA.under _ (.conjLeft site)) assumeEq)))
      (.impIntro (.conjLeft (.conjRight (.impElim (PRA.under _ rule) (branchAssumption _)))))⟩

def returned (N p s log stack trees w t r arg out : Term n) :=
  let z := pointer out
  state N p (Mixed.boardFor s t) log stack trees w
    (push (sourceF r) (Links.context r)) (push (sent (origin t) arg) (Annotation.deps t))
    (push (noteAt z) (notes r)) (push (refAt z) (children r))
    (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))

structure Landing (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees t r arg out : Term n) where
  run : Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg)
  site : Proof Δ (Mixed.destination gate t r)
  bindings : Proof Δ (live (Mixed.boardFor s t) (Mixed.frameFor t))
  data : Proof Δ (returned ((source driver).budget p) p s log stack trees (Mixed.frameFor t) t r arg out)

def land {arg out : Term n}
    (old : Proof Δ (state ((source driver).budget p) p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (path : Route Δ gate ((source driver).budget p) p s ctx xs f (pick ctx ann (neg f)) (pick ctx refs (neg f)))
    (run : let t := pick ctx ann (neg f)
           Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg))
    (data : let t := pick ctx ann (neg f)
            Proof Δ (returned ((source driver).budget p) p s log stack trees (Context.resume t) t
              (pick ctx refs (neg f)) arg out)) :
    Landing Δ driver gate p i g s log stack trees (pick ctx ann (neg f)) (pick ctx refs (neg f)) arg out :=
  ⟨run,path.site,selectedLive old denied,reframe (destinationEnv _) data⟩
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
