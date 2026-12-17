import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackScanner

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

namespace Ordinary

/-- The unimplemented branches receive the same occurrence certificate
as the cut and restriction cases, even under the scanner case split. -/
structure Pending (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n) where
  branches : ∀ {Θ : List (Formula n)}, Embedding Δ Θ →
    ∀ {labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n},
      Running Θ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs →
      Proof Θ (Clear.state s log) →
      Proof Θ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs) →
      Proof Θ (Depth.certified x ctx w) →
      Links.ArithmeticCases Θ x ctx R × Remaining Θ x ctx R

def legacy (ih : Successors Δ driver p i R) (remaining : Pending Δ driver p i R) :
    Legacy Δ driver p i R := by
  intro Θ e labels tape g s x ctx pc w xs log stack trees ann refs ms cs old clr check
  let F := Depth.certified x ctx w
  have both := branchAssumption (Δ := Θ) F
  have state := old.weaken F
  have C := PRA.under F clr
  have A := PRA.under F check
  have rest := remaining.branches (.skip F e) state C A both
  exact .impIntro (.impElim (scanStep ih (.skip F e) state C A (.conjRight both)
    rest.1 rest.2) (.conjLeft both))

def successor (ih : Successors Δ driver p (.unary .succ i) R)
    (remaining : Pending Δ driver p (.unary .succ i) R) : Successors Δ driver p i R :=
  descend ih (legacy ih remaining)

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
