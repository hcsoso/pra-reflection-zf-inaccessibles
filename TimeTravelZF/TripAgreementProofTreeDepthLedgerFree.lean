import TimeTravelZF.TripAgreementProofTreeDepthLedgerSpecial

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

set_option maxHeartbeats 2000000 in
theorem activeFree (driver : Program 4) (gate : Program 1)
    (p i g s x ctx pc w xs log stack trees ann refs ms cs labels : Term n) :
    QuantifierFree (active driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs labels) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp |
    exact QuantifierFree.falsum | exact .eq _ _

set_option maxHeartbeats 2000000 in
theorem specialFree (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees t r arg out labels : Term n) :
    QuantifierFree (special driver gate p i g s log stack trees t r arg out labels) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp |
    exact QuantifierFree.falsum | exact .eq _ _

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
