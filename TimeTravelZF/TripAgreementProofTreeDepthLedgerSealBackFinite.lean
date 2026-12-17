import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackInitialize
import TimeTravelZF.TripAgreementProofTreePathRetainReindex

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


/-- The entire scanner, including witness and instance, can now be
applied without assuming any operation on certificates. -/
def previous (ih : Successors Δ driver p (.unary .succ i) R) : Successors Δ driver p i R :=
  Ordinary.successor ih (Path.Retain.operations n)

def finishAt (driver : Program 4) (p i : Term n) :
    Successors Δ driver p i ((source driver).data.legalAt p (.unary .succ i)) where
  next := by
    intro Θ e labels tape g s x ctx pc w xs log stack trees ann refs ms cs old _ _
    exact old.run.site.sync.legal
  special := by
    intro Θ e labels tape g s log stack trees t r arg out old _ _
    exact old.back.run.legal

/-- This recursion constructs a separate PRA derivation for each external
length. A free object-language length requires an additional argument. -/
def rewind : (j : Nat) → Successors Δ driver p (.numeral j) R → Successors Δ driver p .zero R
  | 0, h => h
  | j+1, h => rewind j (previous h)

def fixed (driver : Program 4) (p : Term n) (j : Nat) :
    Proof Δ (.imp (.eq (.unary refuteZF p) .one) ((source driver).data.legalAt p (.numeral j))) := by
  cases j with
  | zero => exact .impIntro ((source driver).startLegal p)
  | succ j =>
    exact .impIntro (enter (rewind j (finishAt driver p (.numeral j)))
      (Path.Retain.operations n) assumeEq)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
