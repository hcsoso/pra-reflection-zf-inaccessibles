import TimeTravelZF.TripAgreementProofTreeDepthLedgerChain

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

def headEqOf (e : Proof Δ (.eq x y)) : Proof Δ (.eq (hd x) (hd y)) :=
  mapOne .leftCode (mapOne .pred e)

def reflex (s : Term n) (e : Proof Δ (.eq i j)) : Proof Δ (related s i s j) := by
  have d := mapTwo getDefault (.refl (dots s)) e
  exact .conjIntro (mapOne .leftCode d) (mapOne .leftCode (mapOne .rightCode d))

def Chain.topLive (h : Proof Δ (Chain.valid labels s x k)) :
    Proof Δ (validAt (count s) (hd (tl x))) := by
  have parts := Proof.conjRight h
  have e := (headEqOf (Proof.conjLeft parts)).eqTrans (headEq _ _)
  exact replaceBound (.refl _) (mapOne .succ e.symmEq)
    (.conjLeft (Block.read (.conjRight parts) (withinSelf _)))

def Chain.level (h : Proof Δ (Chain.valid labels s x k)) :
    Proof Δ (.eq (size (tl (tl x))) k) := by
  have eq := Proof.conjLeft (Proof.conjRight h)
  exact (mapOne Lists.size ((tailEqOf eq).eqTrans (tailEq _ _))).eqTrans (trailLength _ _)

def Chain.rewrite (e : Proof Δ (.eq x y)) (d : Proof Δ (.eq k j))
    (h : Proof Δ (Chain.valid labels s x k)) : Proof Δ (Chain.valid labels s y j) := by
  have parts := Proof.conjRight h
  have path := (tailEqOf e.symmEq).eqTrans ((Proof.conjLeft parts).eqTrans (traceEq _ d))
  have block := (mapTwo (Inputs.check Block.test) (mapOne .succ d.symmEq)
    (.refl (Block.config labels s (Chain.base x k)))).eqTrans (Proof.conjRight parts)
  exact Chain.make ((headEqOf e.symmEq).eqTrans (.conjLeft h)) path block

namespace Subject

def valid (labels s i x k : Term n) :=
  Formula.conj (Chain.valid labels s x k)
    (.conj (validAt (count s) i) (related s i s (hd (tl x))))

def actual (h : Proof Δ (Chain.valid labels s x k)) :
    Proof Δ (valid labels s (hd (tl x)) x k) :=
  .conjIntro h (.conjIntro (Chain.topLive h) (reflex _ (.refl _)))

def tag (h : Proof Δ (valid labels s i x k)) :
    Proof Δ (tagged labels s i (row k)) :=
  moveTag (reverse (.conjRight (.conjRight h))) (Chain.atTop (.conjLeft h))

def replace (pos : Proof Δ (validAt (count s) j)) (matchPt : Proof Δ (related s j s i))
    (h : Proof Δ (valid labels s i x k)) : Proof Δ (valid labels s j x k) :=
  .conjIntro (.conjLeft h) (.conjIntro pos (transitive matchPt (.conjRight (.conjRight h))))

def change (eq : Proof Δ (.eq i j)) (e : Proof Δ (.eq x y)) (d : Proof Δ (.eq k l))
    (h : Proof Δ (valid labels s i x k)) : Proof Δ (valid labels s j y l) :=
  .conjIntro (Chain.rewrite e d (.conjLeft h)) (.conjIntro
    (replaceBound (.refl _) (mapOne .succ eq) (.conjLeft (.conjRight h)))
    (transitive (reflex _ eq.symmEq) (transitive (.conjRight (.conjRight h))
      (reflex _ (headEqOf (tailEqOf e))))))

def issue (N x k : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s))) :
    let l := Term.unary .succ k
    Proof Δ (valid (supplyLabels labels l) (output N s x l) (plus (count s) k)
      (tagTerm 1 (Bank.trace (count s) k)) k) :=
  change ((headEqOf (tailEq _ _)).eqTrans (headEq _ _)) (.refl _) (.refl _)
    (actual (Chain.issue _ _ _ sync))

def earlier (h : Proof Δ (valid labels s i x j)) (lt : Proof Δ (Internal.lower j (.unary .succ k))) :
    Proof Δ (valid labels s (Row.selected k x) (tagTerm 1 (Row.suffix k x)) k) :=
  change (headEqOf (tailEq _ _)) (.refl _) (.refl _) (actual (Chain.smaller (.conjLeft h) lt))
end Subject
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
