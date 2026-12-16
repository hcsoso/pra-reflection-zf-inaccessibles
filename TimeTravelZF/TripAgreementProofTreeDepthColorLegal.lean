import TimeTravelZF.TripAgreementProofTreeDepthColorChecked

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

def Running.boardLegal
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Guard.state ((source driver).budget p) p s log stack trees ctx xs cs))
    (board : Proof Δ (Color.Checked.state s))
    (sound : Proof Δ (Deep.state log trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : DeferredCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.deepLegal guard (fun {F} => Color.Checked.read (PRA.under F (.conjRight board))) sound legacy more

end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
