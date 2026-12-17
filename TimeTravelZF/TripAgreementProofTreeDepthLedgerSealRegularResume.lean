import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSelection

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

namespace Seal.Regular
open TriggerDraw

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

open SetLog (withSets)
variable {arg out : Term n}

def dispatchRenewed (old : SpecialReturn Δ driver (withSets Gate.code) p i g s log stack trees t r arg out)
    (active : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (clear : Proof Δ (Clear.archive log))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver (withSets Gate.code) p (.unary .succ i) R)
    (handler : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver (withSets Gate.code) p (.unary .succ i) R) :
    Proof Δ R := by
  have reg := nextRegistration old active clear row
  have info := renewedWitness old active row reg
  have final := Proof.conjRight (Proof.conjRight reg)
  have data := Store.reframe (frameBack old.zero) (Proof.conjLeft final)
  exact Full.respond (.conjLeft (.conjRight reg)) (.conjLeft reg) data (.conjRight final)
    (deniedAt row) (targetEq 0) info.proof info.record info.geometry
    (selectedReturn old active row) step handler

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
