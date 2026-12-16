import TimeTravelZF.TripAgreementProofTreeDepthLedgerNew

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
open Support (clock startPair)
open Support.Check.Origin (pad padKeep padSize timeRun timeDraw)

def allRows (N x : Term n) (sync : Proof Δ (.eq (size labels) (clock s)))
    (lt : Proof Δ (Internal.lower l (.unary .succ k))) :
    Proof Δ (tagged (supplyLabels labels l) (output N s x l) (plus (count s) k) (row k)) :=
  bornAt N _ x lt (padKeep _ (rollSlot sync lt))

def pushMember (tag : Proof Δ (tagged labels s i bank)) (trail : Term n) :
    Proof Δ (member labels s i (tagTerm 1 (push i trail))) :=
  issue tag (bankEdge (headEq _ _))

def issueTop (N x k : Term n) (sync : Proof Δ (.eq (size labels) (clock s)))
    (tag : Proof Δ (tagged labels s i bank)) (lt : Proof Δ (validAt (count s) i)) :
    let l := Term.unary .succ k
    let t := output N s x l
    let book := supplyLabels labels l
    Proof Δ (.conj (member book t i (tagTerm 1 (push i (Bank.trace (count s) k))))
      (tagged book t (plus (count s) k) (row k))) :=
  .conjIntro (pushMember (extendTag (supplyExtends _ _) (moveTag (draw _ _ _ lt) tag)) _)
    (allRows _ _ sync (withinSelf _))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
