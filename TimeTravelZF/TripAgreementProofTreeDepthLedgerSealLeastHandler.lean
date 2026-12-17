import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastRespond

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

namespace Minimum.Reply
open Seal Build
variable {tape arg out : Term n}

open SetLog (withSets)

/-- The remaining callbacks concern only rows selected by the set filter. -/
def SetReturns (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n) :=
  ∀ {labels tape g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver (withSets Regular.Gate.code) p i g s log stack trees t r arg out →
    Proof Δ (Clear.archive log) →
    Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out) →
    Proof Δ (SetLog.applies (Links.target t r)) →
    SetLog.Read Δ ((source driver).budget p) s labels (sourceF r) t r → Proof Δ R

def specialCases
    (sets : ∀ {F : Formula n}, SetReturns (F :: Δ) driver p i R)
    (step : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R)
    (trigger : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R) :
    Full.Handler Δ driver (withSets Regular.Gate.code) p i R := by
  intro labels tape g s log stack trees t r arg out old clr full
  refine SetLog.splitReturn old (Proof.conjLeft (Proof.conjLeft full)) ?_ ?_ ?_
  · intro A _
    exact .impIntro (respondFull A (weakenReturn _ old) (PRA.under _ clr)
      (PRA.under _ full) (branchAssumption _) step trigger)
  · intro P data
    exact sets (weakenReturn _ old) (PRA.under _ clr) (PRA.under _ full) assumeEq data
  · exact .impIntro (Regular.dispatchRenewed (weakenReturn _ old) (PRA.under _ full)
      (PRA.under _ clr) assumeEq step trigger)

end Minimum.Reply
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
