import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularRenewedWitness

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

def dispatchInitial (I : Nat)
    (old : Running Δ driver (withSets Gate.code) p j g s (Funding.terminal 20 (pair i (.numeral I)) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (clear : Proof Δ (Clear.state s log))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (hit : Proof Δ (mem ctx (joinCode 1 i (.numeral I))))
    (no : Proof Δ (mem ctx (neg (target (.numeral I)))))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver (withSets Gate.code) p j R)
    (handler : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver (withSets Gate.code) p j R) :
    Proof Δ R := by
  have reg := initialRegistration I old active clear range hit no
  have info := initialWitness I old active range hit reg
  have final := Proof.conjRight (Proof.conjRight reg)
  have phys := Physical.State.active (Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft active))))
  have sync := initialReturn old phys (.conjLeft clear) hit no
  exact Full.respond (.conjLeft (.conjRight reg)) (.conjLeft reg)
    (.conjLeft final) (.conjRight final) no (.refl _) info.proof info.record info.geometry
    sync step handler

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
