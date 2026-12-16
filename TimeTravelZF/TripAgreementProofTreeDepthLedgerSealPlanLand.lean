import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanTail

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

structure Returned (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees t r arg out : Term n) where
  back : Store.Landing Δ driver gate p i g s log stack trees t r arg out
  safe : Proof Δ (Depth.sites gate log)
  past : Proof Δ (origins log)
  site : Proof Δ (pointsTo log (size log) (sourceF r) t r)
  ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p s (sourceF r) (Mixed.payload t) t)

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
