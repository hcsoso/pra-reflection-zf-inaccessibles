import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastTransfer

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

namespace Minimum.Build
open Seal
variable {tape : Term n}

def physicalLeaf (s : Term n) : LeafTest Physical.test s := by
  intro Γ a b f x y c
  exact (Physical.testEq _ _ _ _).eqTrans (Physical.leaf (q := 8) (by decide)
    (Physical.other (by decide) (by decide) (by decide)))

def traceLeaf (labels tape s : Term n) :
    LeafTest Seal.Tree.test (pair (pair labels tape) (pair (size tape) s)) := by
  intro Γ a b f x y c
  exact (Seal.Tree.testEq _ _ _ _ _ _ _).eqTrans (Seal.Tree.leaf (q := 8) (by decide)
    (inactive (j := 1) (by decide)))

def geometryLeaf (labels s : Term n) : LeafTest Geometry.test (pair labels s) := by
  intro Γ a b f x y c
  exact (Geometry.testEq _ _ _ _ _).eqTrans (Geometry.leaf (q := 8) (by decide)
    (Geometry.other (by decide) (by decide) (by decide)))

def drawingLeaves (A : F) (labels tape s b d w j z : Term n) :=
  let ctx := contextAt A j
  let xs := stackAt d (count b) w j
  Formula.conj (Physical.aligned s ctx xs (proofs z))
    (.conj (Seal.Tree.aligned labels tape (size tape) s ctx xs (proofs z))
      (Geometry.aligned labels s ctx xs (proofs z)))

def startDrawing (A : F) (labels tape s b : Term n)
    (e : Proof Δ (.eq z (seed A w d c log stack trees))) :
    Proof Δ (drawingLeaves A labels tape s b d w .zero z) :=
  .conjIntro (seedTest (physicalLeaf s) A b e)
    (.conjIntro (seedTest (traceLeaf labels tape s) A b e)
      (seedTest (geometryLeaf labels s) A b e))

def nextDrawing (A : F) (labels tape out : Term n) (h : Proof Δ (atPage A N p b s d w j z))
    (e : Proof Δ (.eq t (update A j z N b d w))) :
    Proof Δ (drawingLeaves A labels tape out b d w (.unary .succ j) t) :=
  .conjIntro (updateTest (physicalLeaf out) A h e)
    (.conjIntro (updateTest (traceLeaf labels tape out) A h e)
      (updateTest (geometryLeaf labels out) A h e))

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
