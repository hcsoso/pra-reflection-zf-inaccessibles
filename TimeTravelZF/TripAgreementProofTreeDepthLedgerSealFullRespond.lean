import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullRegister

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
namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)

def respond (clr : Proof Δ (Clear.archive log))
    (safe : Proof Δ (Minimum.Build.destinations gate log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (eq : Proof Δ (.eq f h))
    (data : Proof Δ (TriggerDraw.verified labels ((source driver).budget p) p s log w h arg c))
    (record : Proof Δ (Tree.ok labels tape (size tape) s c))
    (geo : Proof Δ (Geometry.ok labels s c))
    (run : let t := pick ctx ann (neg f)
           Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (handler : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have sites := Proof.conjLeft safe
  have past := Proof.conjRight safe
  have path := Store.route (Proof.conjLeft sites) rows denied
  have prior := Proof.conjLeft data
  have use := Context.useExact (ProofTree.relabel (.refl _) eq.symmEq (.refl _) (Proof.conjLeft prior))
  have checks := Proof.conjRight prior
  have tail := Proof.conjRight checks
  have back := Store.land rows denied path run (Store.invoke rows denied use)
  have arrival : Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f arg c :=
    ⟨back,sites,past,resumeAfter (PRA.under _ sites) (PRA.under _ past)
      (PRA.under _ rows) (PRA.under _ denied) (liftLanding _ back) (branchAssumption _)⟩
  exact dispatch clr arrival (applyAt ok rows denied use (.conjLeft checks) (.conjLeft tail)
    (.conjRight tail) (.conjRight data) record geo) step handler

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
