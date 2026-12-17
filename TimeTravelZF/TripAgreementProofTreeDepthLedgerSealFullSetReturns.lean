import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTapeLeft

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {tape arg out : Term n}

open Support.Check.Origin (Side Answer rightHole colHole)
open Support.Check.Scope (bodyOf argsOf)
open SetLog (withSets)
open Minimum.Reply (SetReturns weakenReturn)

def PendingSet (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n)
    (kind : Nat) :=
  ∀ {labels tape g s log stack trees t r arg out : Term n},
    SpecialReturn Δ driver (withSets Regular.Gate.code) p i g s log stack trees t r arg out →
    Proof Δ (Clear.archive log) →
    Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out) →
    Proof Δ (SetLog.applies (Links.target t r)) →
    Proof Δ (SetLog.tag t kind) →
    Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out kind) →
    (let N := (source driver).budget p
     let w := Annotation.frame t
     let b := bodyOf w
     match kind with
     | 4 => Side Δ N s labels (sourceF r) t r (rightHole b) → Proof Δ R
     | _ => Answer Δ N s (sourceF r) t r (colHole (fst b) (snd b)) (snd b) .one →
       Proof Δ (Travel.slot (argsOf w) (fst b) (Support.Check.chosen w)) → Proof Δ R)

def setReturns
    (right : ∀ {F : Formula n}, PendingSet (F :: Δ) driver p i R 4)
    (collect : ∀ {F : Formula n}, PendingSet (F :: Δ) driver p i R 5)
    (step : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R)
    (trigger : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R) :
    SetReturns Δ driver p i R := by
  intro labels tape g s log stack trees t r arg out back clr full selected data
  refine data.requests back.back.data (.conjLeft (.conjLeft full)) ?_ ?_ ?_
  · intro _ _
    exact LeftPlan.continueGeometry (weakenReturn _ back) assumeEq (PRA.under _ selected)
      (PRA.under _ clr) (PRA.under _ full) step trigger
  · intro side parts
    exact right (weakenReturn _ back) (PRA.under _ clr) (PRA.under _ full)
      (PRA.under _ selected) assumeEq parts side
  · intro w b answer slot parts
    exact collect (weakenReturn _ back) (PRA.under _ clr) (PRA.under _ full)
      (PRA.under _ selected) assumeEq parts answer slot

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
