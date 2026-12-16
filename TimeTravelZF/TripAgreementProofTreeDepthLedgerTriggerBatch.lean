import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerPlay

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

namespace TriggerDraw
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

def atom : Term n := tagTerm 0 .zero
def insertArg (m d : Term n) :=
  tagTerm 3 (pair (plus m .one) (tagTerm 2 (pair atom (tagTerm 2 (pair atom (tagTerm 2 d))))))
def collectArg (m d : Term n) := tagTerm 3 (pair (plus m (.numeral 5)) d)

def insertionBatch (x y m d : Term n) :
    Proof Δ (.eq (.ternary TriggerRecord.insertionBatch (pair x y) m d)
      (pair (insertMoves x y .zero) (insertArg m d))) := by
  let ys := input (pair x y) m d
  have pos : Proof Δ (.eq (.app (.proj 0) ys) (pair x y)) := .equation (.proj 0 ys)
  have width : Proof Δ (.eq (.app (.proj 1) ys) m) := .equation (.proj 1 ys)
  have data : Proof Δ (.eq (.app (.proj 2) ys) d) := .equation (.proj 2 ys)
  have zero := numeralEquation (Δ := Δ) ys 0
  have two := numeralEquation (Δ := Δ) ys 2
  have start := fixedEq 0 (binaryComp .pairCode _ _ ys (firstField pos) two)
  have pad := fixedEq 0 (binaryComp .pairCode _ _ ys (secondField pos) two)
  have moves := binaryComp .nodeCode _ _ ys pad (binaryComp .nodeCode _ _ ys pad
    (binaryComp .nodeCode _ _ ys start zero))
  have a := fixedEq 0 zero
  have proof := fixedEq 2 (binaryComp .pairCode _ _ ys a
    (fixedEq 2 (binaryComp .pairCode _ _ ys a (fixedEq 2 data))))
  exact binaryComp .pairCode _ _ ys moves (fixedEq 3 (binaryComp .pairCode _ _ ys
    (binaryComp .add _ _ ys width (oneEq _)) proof))

def collectionBatch (x m d : Term n) :
    Proof Δ (.eq (.ternary TriggerRecord.collectionBatch x m d)
      (pair (collectMoves x .zero) (collectArg m d))) := by
  let ys := input x m d
  have pos : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have width : Proof Δ (.eq (.app (.proj 1) ys) m) := .equation (.proj 1 ys)
  have data : Proof Δ (.eq (.app (.proj 2) ys) d) := .equation (.proj 2 ys)
  have start := fixedEq 0 (binaryComp .pairCode _ _ ys pos (numeralEquation ys 4))
  have pad := fixedEq 0 (binaryComp .pairCode _ _ ys pos (numeralEquation ys 2))
  have moves := binaryComp .nodeCode _ _ ys pad (binaryComp .nodeCode _ _ ys start (numeralEquation ys 0))
  exact binaryComp .pairCode _ _ ys moves (fixedEq 3 (binaryComp .pairCode _ _ ys
    (binaryComp .add _ _ ys width (numeralEquation ys 5)) data))

def dims (s : Term n) := pair (count s) (clock s)
def args (s g : Term n) (op : Nat) (d ctx w xs : Term n) :=
  input (pair (Anchor.index s g) (dims s)) (Multi.metaData op d ctx) (pair w xs)

def info (s g : Term n) (op : Nat) (d ctx w xs : Term n) :
    Multi.Info Δ (args s g op d ctx w xs) (Anchor.index s g) (dims s) d ctx w xs := by
  let ys := args s g op d ctx w xs
  have a : Proof Δ (.eq (.app (.proj 0) ys) (pair (Anchor.index s g) (dims s))) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (Multi.metaData op d ctx)) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)) := .equation (.proj 2 ys)
  exact ⟨firstField a,secondField a,(moreEq (firstField b)).eqTrans (tailEq _ _),
    secondField b,firstField c,secondField c⟩

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
