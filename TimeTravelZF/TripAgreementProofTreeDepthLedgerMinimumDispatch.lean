import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumCatalog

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

def withMinimum (fallback : Program 1) := funded (Minimum.Gate.chain fallback Minimum.Gate.catalog)

def dispatchWithMinimum (old : Running Δ driver (withMinimum gate) p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : SetCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver (withMinimum gate) p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver (withMinimum gate) p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver (withMinimum gate) p i R)
    (branch : ∀ {F G H : Formula n}, Proceed (H :: G :: F :: Δ) driver (withMinimum gate) p i R)
    (trigger : ∀ {F G H : Formula n}, Trigger (H :: G :: F :: Δ) driver (withMinimum gate) p i R) : Proof Δ R :=
  dispatch old joint legacy (minimumCases old joint
    (fun _ _ lt _ _ _ A _ h => Minimum.Gate.acceptsAll gate A (Minimum.Gate.contains lt h))
    resume special more) down resume special branch trigger

/-- Read the saved occurrence at the moment of return. The proof
needs no knowledge of the address that originally issued the row. -/
def splitMinimum {arg out : Term n}
    (old : SpecialReturn Δ driver (withMinimum gate) p i g s log stack trees t r arg out)
    (each : ∀ A ∈ Minimum.Gate.catalog,
      Proof Δ (.imp (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)) R))
    (other : Proof Δ (.imp (.eq (.unary gate (Links.target t r)) .one) R)) :
    Proof Δ R := by
  have success := (fundingTest _ (Links.number r) (sourceF r) (origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (Links.notes r) (children r)).elim (Proof.conjRight old.guard)
  refine Minimum.Gate.inspect Minimum.Gate.catalog (Proof.conjRight success) ?_ other
  intro A member
  exact .impIntro (.impElim (PRA.under _ (each A member)) (Minimum.Gate.read A assumeEq))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
