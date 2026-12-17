import TimeTravelZF.TripAgreementWidthReplacement
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackSchemas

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

def initialRun (driver : Program 4) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Running Δ driver replayGate p .zero .zero (Anchor.initial ((source driver).budget p))
      (Reindex.root p) .zero .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero .zero :=
  initializeWithReplacement WidthScan.Compiler.Replacement.base driver ok

/-- Ordinary execution begins at zero, before the first call to Next.
The initial tape, archive and both geometries are supplied here. -/
def enter (ih : Successors Δ driver p .zero R)
    (remaining : Ordinary.Pending Δ driver p .zero R)
    (ok : Proof Δ (.eq (.unary refuteZF p) .one)) : Proof Δ R := by
  let N := (source driver).budget p
  have old := initialRun driver ok
  have clr := Clear.seed (Δ := Δ) N
  have active := Full.initial (Δ := Δ) N p
  exact quotedStep ih (.ident Δ) old clr active
    (Ordinary.legacy ih remaining (.ident Δ) old clr active)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
