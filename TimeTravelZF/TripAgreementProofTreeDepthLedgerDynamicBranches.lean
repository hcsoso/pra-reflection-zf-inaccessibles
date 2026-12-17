import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicTransfer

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

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

open Seal
variable {tape : Term n}

variable (ops : Reindexing n)
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
    (clr : Proof Δ (Clear.state s log))
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
include ops old width clr check

def applyWitness (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R) :
    Proof Δ (.imp (enabled witnessRule Replace.scanner x ctx) R) := by
  let F := enabled witnessRule Replace.scanner x ctx
  let a := lhs (Cert.Vault.witnessValue ctx xs (argument x))
  obtain ⟨op,arg,moves⟩ := ops.lift (Δ := F :: Δ) labels tape ((source driver).budget p)
    p s log w a ctx xs cs
  exact .impIntro (enter (old.weaken F) (PRA.under F width) (PRA.under F clr)
    (PRA.under F check) (branchAssumption F) moves step)

def applyInstance
    (step : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver gate p i R) :
    Proof Δ (.imp (enabled Inst.rule Replace.scanner x ctx) R) := by
  let F := enabled Inst.rule Replace.scanner x ctx
  have state := old.weaken F
  have active := PRA.under F check
  exact .impIntro (instantiate state (PRA.under F width) (PRA.under F (.conjRight clr))
    active (branchAssumption F) (fun inside hit eq => recoverBody ops state.data active inside hit eq)
    step special)

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
