import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryRules
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanWitness
import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicStore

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
variable {tape : Term n}

/-- Each check on the old certificate transfers to the same rebuilt
certificate. All six checks use one program and the same slot. -/
def Preserves (Δ : List (Formula n)) (op : Program 2) (arg N p s log y ctx xs cs : Term n)
    (test : Term n → Formula n) :=
  ∀ {P : Formula n} {j : Term n}, Proof (P :: Δ) (inRange ctx j) →
    Proof (P :: Δ) (Context.usable N p s log y (Env.get ctx j) (Env.get xs j) (Env.get cs j)) →
    Proof (P :: Δ) (test (Env.get cs j)) → Proof (P :: Δ) (test (.binary op j arg))

structure Moves (Δ : List (Formula n)) (op : Program 2)
    (arg labels tape N p s log y a ctx xs cs : Term n) where
  rows : RowStep Δ op arg N p s log y a ctx xs cs
  inspect : Preserves Δ op arg N p s log y ctx xs cs (Inspect.ok s)
  deep : Preserves Δ op arg N p s log y ctx xs cs (Deep.ok)
  ledger : Preserves Δ op arg N p s log y ctx xs cs (TreeCheck.ok labels s)
  physical : Preserves Δ op arg N p s log y ctx xs cs (Physical.ok s)
  sealedRows : Preserves Δ op arg N p s log y ctx xs cs (Seal.Tree.ok labels tape (size tape) s)
  geometry : Preserves Δ op arg N p s log y ctx xs cs (Seal.Geometry.ok labels s)

def inspectRows (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (prior : Proof Δ (Inspect.aligned s ctx xs cs))
    (step : Preserves Δ op arg N p s log y ctx xs cs (Inspect.ok s)) :
    Proof Δ (Inspect.aligned s (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  apply transport base prior
  intro P j live row h
  exact (Inspect.testEq s _ _ _).eqTrans
    (step live row ((Inspect.testEq s _ _ _).symmEq.eqTrans h))

def deepRows (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (prior : Proof Δ (Deep.aligned ctx xs cs))
    (step : Preserves Δ op arg N p s log y ctx xs cs (Deep.ok)) :
    Proof Δ (Deep.aligned (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  apply transport base prior
  intro P j live row h
  exact (Deep.testEq _ _ _).eqTrans
    (step live row ((Deep.testEq _ _ _).symmEq.eqTrans h))

def ledgerRows (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (prior : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
    (step : Preserves Δ op arg N p s log y ctx xs cs (TreeCheck.ok labels s)) :
    Proof Δ (TreeCheck.aligned labels s (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  apply transport base prior
  intro P j live row h
  exact (TreeCheck.testEq labels s _ _ _).eqTrans
    (step live row ((TreeCheck.testEq labels s _ _ _).symmEq.eqTrans h))

def physicalRows (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (prior : Proof Δ (Physical.aligned s ctx xs cs))
    (step : Preserves Δ op arg N p s log y ctx xs cs (Physical.ok s)) :
    Proof Δ (Physical.aligned s (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  apply transport base prior
  intro P j live row h
  exact (Physical.testEq s _ _ _).eqTrans
    (step live row ((Physical.testEq s _ _ _).symmEq.eqTrans h))

def sealRows (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (prior : Proof Δ (Seal.Tree.aligned labels tape (size tape) s ctx xs cs))
    (step : Preserves Δ op arg N p s log y ctx xs cs (Seal.Tree.ok labels tape (size tape) s)) :
    Proof Δ (Seal.Tree.aligned labels tape (size tape) s (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  apply transport base prior
  intro P j live row h
  exact (Seal.Tree.testEq labels tape (size tape) s _ _ _).eqTrans
    (step live row ((Seal.Tree.testEq labels tape (size tape) s _ _ _).symmEq.eqTrans h))

def geometryRows (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (prior : Proof Δ (Seal.Geometry.aligned labels s ctx xs cs))
    (step : Preserves Δ op arg N p s log y ctx xs cs (Seal.Geometry.ok labels s)) :
    Proof Δ (Seal.Geometry.aligned labels s (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  apply transport base prior
  intro P j live row h
  exact (Seal.Geometry.testEq labels s _ _ _).eqTrans
    (step live row ((Seal.Geometry.testEq labels s _ _ _).symmEq.eqTrans h))

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
