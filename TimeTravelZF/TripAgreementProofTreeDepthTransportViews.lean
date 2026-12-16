import TimeTravelZF.TripAgreementProofTreeDepthTransportStep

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

namespace Transport
open Context (owner checks)
open Move (form proofAt canonical)
variable {dst : Term n}

def draw (a k : Term n) (old : Proof Δ (checks N p s log y ctx xs cs))
    (h : Proof Δ (Inspect.aligned s ctx xs cs)) :
    Proof Δ (Inspect.aligned (output N s a k) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseOutput]
  exact Extension.draw _ _ _ _

def save (g : Term n) (old : Proof Δ (checks N p s log y ctx xs cs))
    (h : Proof Δ (Inspect.aligned s ctx xs cs)) :
    Proof Δ (Inspect.aligned (view (Exit.dst N s g) (Exit.page N s g)) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseView,Cert.risePage]
  exact Extension.save _ _ _ _

def archive (t : Term n) (old : Proof Δ (checks N p (view s u) log y ctx xs cs))
    (h : Proof Δ (Inspect.aligned (view s u) ctx xs cs)) :
    Proof Δ (Inspect.aligned (view t u) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseView,Cert.riseView]
  exact Extension.same _ _ _

def restore (a d v j z : Term n) (old : Proof Δ (checks N p (view s u) log y ctx xs cs))
    (h : Proof Δ (Inspect.aligned (view s u) ctx xs cs)) :
    Proof Δ (Inspect.aligned (result s a d u v j z) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseView,Cert.riseResult]
  exact Extension.thaw _ _ _ _ _ _ _
end Transport
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
