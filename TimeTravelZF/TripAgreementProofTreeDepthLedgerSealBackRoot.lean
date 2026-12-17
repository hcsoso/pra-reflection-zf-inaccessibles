import TimeTravelZF.TripAgreementWidthBind
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCertified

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

open WidthScan.Compiler (Bases)

def compiledWidth (H : Bases) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (WidthScan.valid (Reindex.root p) .zero) :=
  WidthScan.Compiler.refutation H.allRows p ok

def startRunning (H : Bases) (driver : Program 4) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Running Δ driver replayGate p .zero .zero (Anchor.initial ((source driver).budget p))
      (Reindex.root p) .zero .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero .zero :=
  Ledger.beginRun driver replayGate ok (compiledWidth H ok)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
