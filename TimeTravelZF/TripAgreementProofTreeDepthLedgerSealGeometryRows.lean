import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryKeep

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
namespace Seal.GeometryKeep
variable {dst : Term n}

def rows (D : Stay.Prefix (rise s) (rise dst)) (E : Extends (rise labels) (rise next))
    (B : Geometry.Moves (rise s) (rise dst))
    (old : Proof Δ (Context.checks N p s log y ctx xs cs)) (sync : Proof Δ (Stay.synced labels s))
    (facts : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
    (guard : Proof Δ (Geometry.aligned labels s ctx xs cs)) :
    Proof Δ (Geometry.aligned next dst ctx xs cs) := by
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  refine (Geometry.testEq _ _ _ _ _).eqTrans (preserve D E B
    (.conjLeft (Context.take (Inputs.atRow (PRA.under _ old) assumeEq)))
    (.conjIntro (PRA.under _ sync) ?_)
    ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ facts) assumeEq)))
  exact (Geometry.testEq _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)

def resume (a d v j z : Term n)
    (old : Proof Δ (Context.checks N p (view s u) log y ctx xs cs))
    (sync : Proof Δ (Stay.synced labels (view s u)))
    (facts : Proof Δ (TreeCheck.aligned labels (view s u) ctx xs cs))
    (h : Proof Δ (Geometry.aligned labels (view s u) ctx xs cs)) :
    Proof Δ (Geometry.aligned labels (result s a d u v j z) ctx xs cs) := by
  refine rows ?_ (fun h => h) ?_ old sync facts h
  · rw [Cert.riseView,Cert.riseResult]
    exact Stay.restore _ _ _ _ _ _ _
  · rw [Cert.riseView,Cert.riseResult]
    exact Geometry.Moves.thaw _ _ _ _ _ _ _

end Seal.GeometryKeep
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
