import TimeTravelZF.TripAgreementProofTreeDepthResume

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

def liftSync (F : Formula n) (sync : Synced Δ driver p i g s x) :
    Synced (F :: Δ) driver p i g s x :=
  ⟨PRA.under F sync.state,⟨PRA.under F sync.tape.valid,PRA.under F sync.tape.bound,
    PRA.under F sync.tape.past,PRA.under F sync.tape.board⟩,PRA.under F sync.legal⟩

def Running.weaken (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (F : Formula n) :
    Running (F :: Δ) driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs :=
  ⟨⟨⟨liftSync F old.run.site.sync,PRA.under F old.run.site.here⟩,
      ⟨PRA.under F old.run.funds.localBound,PRA.under F old.run.funds.globalBound⟩⟩,
    PRA.under F old.code, PRA.under F old.sites, PRA.under F old.past, PRA.under F old.data,
    PRA.under F old.live, PRA.under F old.early⟩

def liftLanding (F : Formula n) (back : Store.Landing Δ driver gate p i g s log stack trees t r a b) :
    Store.Landing (F :: Δ) driver gate p i g s log stack trees t r a b :=
  ⟨liftSync F back.run,PRA.under F back.site,PRA.under F back.bindings,PRA.under F back.data⟩
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
