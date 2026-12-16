import TimeTravelZF.TripAgreementProofTreeDepthLedgerTrace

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

open Bank (trace)
def exactSuffix (e : Proof Δ (.eq (tl x) (trace a j)))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (.eq (Row.suffix k x) (trace a k)) := by
  let d := Term.binary .sub j (.unary .succ k)
  have eq : Proof Δ (.eq j (.unary .succ (plus k d))) :=
    lt.symmEq.eqTrans (succAdd _ _)
  have t : Proof Δ (.eq (Row.tail x) (trace a (plus k d))) :=
    (tailEqOf (e.eqTrans (traceEq _ eq))).eqTrans ((tailEq _ _).eqTrans (trailNext _ _))
  exact suffixOf t (fitOfGap (.refl (plus k d)))

def selectedIndex (e : Proof Δ (.eq (tl x) (trace a j)))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (.eq (Row.selected k x) (plus a k)) :=
  (mapOne .leftCode (mapOne .pred (exactSuffix e lt))).eqTrans (headEq _ _)

def levelOf (e : Proof Δ (.eq (Row.tail x) (trace a k))) :
    Proof Δ (.eq (Row.level x) k) :=
  (mapOne Lists.size ((tailEqOf e).eqTrans (tailEq _ _))).eqTrans (trailLength _ _)

def retainedTrace (e : Proof Δ (.eq (tl x) (trace a j)))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (.eq (Row.tail (tagTerm 1 (Row.retained k x))) (trace a k)) :=
  (tailEqOf (tailEq _ _)).eqTrans ((tailEq _ _).eqTrans (exactSuffix e lt))

def retainedMember (tag : Proof Δ (tagged labels s i (row j)))
    (e : Proof Δ (.eq (tl x) (trace a j))) (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (member labels s i (tagTerm 1 (Row.retained k x))) :=
  issue tag (rowEdge (headEq _ _) (replaceBound (.refl _)
    (mapOne .succ (levelOf (retainedTrace e lt)).symmEq) lt))

def reindexTag (e : Proof Δ (.eq i j)) (tag : Proof Δ (tagged labels s i mark)) :
    Proof Δ (tagged labels s j mark) := by
  have d := mapTwo getDefault (.refl (dots s)) e
  exact moveTag (.conjIntro (mapOne .leftCode d) (mapOne .leftCode (mapOne .rightCode d))) tag

def selectIssued (N z : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (e : Proof Δ (.eq (tl x) (trace (count s) j)))
    (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    let book := supplyLabels labels (.unary .succ j)
    let board := output N s z (.unary .succ j)
    Proof Δ (.conj (tagged book board (Row.selected k x) (row k))
      (member book board (plus (count s) j) (tagTerm 1 (Row.retained k x)))) :=
  .conjIntro (reindexTag (selectedIndex e lt).symmEq (allRows N z sync (withinNext lt)))
    (retainedMember (allRows N z sync (withinSelf _)) e lt)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
