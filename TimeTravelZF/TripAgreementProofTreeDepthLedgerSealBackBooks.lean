import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackStock
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSavedScope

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
variable (clr : Proof Δ (Clear.state s log))
  (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
include clr old check step

def applyClosed {A : F} (d : Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d) (zero : widthAt j = 0) :
    Proof Δ (.imp (enabled (ClosedUse.rule d) Replace.scanner x ctx) R) := by
  let test := enabled (ClosedUse.rule d) Replace.scanner x ctx
  have parts := ClosedUse.elim d (branchAssumption (Δ := Δ) test)
  have state := (old.weaken test).change (Proof.conjLeft parts)
  have sub := subCons (memberBridge (Proof.conjRight parts)) (subNil ctx)
  exact .impIntro (Full.keep (PRA.under test clr) state (PRA.under test check) sub
    (Depth.closedRoot w d j lt same zero) step)

def applySaved (entry : Replace.Saved) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.saved entry)
    {A : F} {m : Nat} (read : SavedScope.Reads A m) (denied : A.neg ∈ entry.gamma)
    (exactWidth : widthAt j = m+1) :
    Proof Δ (.imp (enabled entry.gateP Replace.scanner x ctx) R) := by
  let test := enabled entry.gateP Replace.scanner x ctx
  have parts := entry.elim (branchAssumption (Δ := Δ) test)
  have state := (old.weaken test).change (Proof.conjLeft parts)
  have sub := subsetBridge entry.gamma.length (Proof.conjRight parts)
  have bound := SavedScope.required read denied state.data sub
  rw [← exactWidth] at bound
  exact .impIntro (Full.keep (PRA.under test clr) state (PRA.under test check) sub
    (Depth.savedRoot entry j lt same bound) step)

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
