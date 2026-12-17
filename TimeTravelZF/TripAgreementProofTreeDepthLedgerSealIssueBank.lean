import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealIssueRun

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
namespace Seal.IssueOrder

def firstEdge (N : Term n) (h : Proof Δ (validAt (count s) x)) :
    Proof Δ (boundedEdge (output N s x .one) x (count s)) := by
  have len := mapOne Lists.size (prepareDots (Δ := Δ) N s x .one)
  have edge := TriggerDraw.stepUp N (replaceBound len.symmEq (.refl _) h)
  exact growLoop.edges .one (loopZero _ _)
    (Birth.moveEdge (first _ _ _) (TriggerDraw.shiftEdge (.refl _) len edge))

def upper (N s g : Term n) :
    Proof Δ (boundedEdge (Multi.bankBoard N s g) (Multi.bankBase s) (plus (count s) (.numeral 6))) := by
  let x := Anchor.index s g
  let pre := loop N (mid N s x (.numeral 3)) (.numeral 2)
  have e := loopNext (Δ := Δ) N (mid N s x (.numeral 3)) (.numeral 2)
  have ds := mapOne .leftCode (mapOne .rightCode e)
  have len := (mapOne Lists.size ds).eqTrans (countNext N pre .zero)
  have pos := replaceBound len.symmEq (.refl _) (withinNext (Multi.bankBound N s g))
  have countEq := (outputCount (Δ := Δ) N s x (.numeral 3)).eqTrans
    ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum 3 3)))
  exact TriggerDraw.shiftEdge (.refl _) countEq (firstEdge N pos)

def bankLink (N s g w : Term n) :
    let m := count s
    let i := plus m (.numeral 6)
    let x := Multi.row (plus m (.numeral 3)) (plus m (.numeral 4)) i
    Proof Δ (boundedEdge (Multi.bankBoard N s g) (Bank.top x)
      (Facts.pt (Env.extended false w i) .zero)) := by
  let m := count s
  let i := plus m (.numeral 6)
  let a := plus m (.numeral 3)
  let b := plus m (.numeral 4)
  have top := (headEqOf ((tailEqOf (tailEq (Δ := Δ) (.numeral 1)
    (push a (push b (push i .zero))))).eqTrans (tailEq _ _))).eqTrans (headEq _ _)
  have owner := (Env.readMap (Proof.conjLeft (Env.extendEq (Δ := Δ) false w i)) .zero).eqTrans
    (Env.first _ _)
  exact TriggerDraw.shiftEdge top.symmEq owner.symmEq (upper _ _ _)

def traceAt (N k : Term n) (h : Proof Δ (Bank.safe s x))
    (link : Proof Δ (boundedEdge s (Bank.top x) i)) :
    let t := output N s (Bank.base x) (.unary .succ k)
    let p := plus (count s) k
    Proof Δ (.conj (TraceOrder.valid t p (tagTerm 1 (Bank.trace (count s) k))) (boundedEdge t p i)) := by
  have block := supply N k h link
  exact .conjIntro (TraceOrder.pack (tailEq _ _) (.conjLeft block)
    (Physical.forward (drawDiagonal _ _ _ _ (Bank.topBound _ _ _ _)))) (.conjRight block)

end Seal.IssueOrder
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
