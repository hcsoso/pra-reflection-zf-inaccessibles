import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalTriggers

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

def shiftEdge (l : Proof Δ (.eq i x)) (r : Proof Δ (.eq j y))
    (h : Proof Δ (boundedEdge s i j)) : Proof Δ (boundedEdge s x y) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ l) (.conjLeft h))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ r) (.conjLeft (.conjRight h)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode l.symmEq r.symmEq)).eqTrans
        (.conjRight (.conjRight h))))

def stepUp (N : Term n) (pos : Proof Δ (validAt (count s) x)) :
    Proof Δ (boundedEdge (born N s (.unary .succ x)) x (count s)) :=
  .conjIntro (replaceBound (countNext _ _ _).symmEq (.refl _) (withinNext pos))
    (.conjIntro (inside (newSlot _ _ _)) (insertAbove N pos))

def stepDown (N : Term n) (h : Above Δ s x i a) :
    Above Δ (born N s (.unary .succ x)) (count s) i a := by
  have top := Birth.oldSlot N (.unary .succ x) h.top
  exact ⟨.conjIntro (inside (newSlot _ _ _)) (.conjIntro (inside top)
    (insertBelow N h.top h.roof (.conjRight (.conjRight h.edge)))),top,h.roof⟩

def firstBase (N s x : Term n) :
    Proof Δ (.eq (Birth.baseAt N (pair s x) .zero) (.unary .succ x)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair s x) (Fin.cases N Fin.elim0)
  have e : Proof Δ (.eq (Birth.acc N (pair s x) .zero) (pair s x)) :=
    (Proof.equation (.recZero (.proj 0) (insStep.apply₂ (.proj 1) (.proj 3)) ys)).eqTrans
      (.equation (.proj 0 ys))
  exact mapOne .succ ((mapOne .rightCode e).eqTrans (pairFields.right _ _))

def secondPoint (N s x : Term n) :=
  born N (born N s (.unary .succ x)) (.unary .succ (count s))

def insertedPair (N s x : Term n) :
    Proof Δ (.eq (ins N (pair s x) (.numeral 2)) (secondPoint N s x)) := by
  have zero := (insZero (Δ := Δ) N (pair s x)).eqTrans (pairFields.left _ _)
  have one := (insNext (Δ := Δ) N (pair s x) .zero).eqTrans
    (mapThree Program.birth (.refl _) zero (firstBase N s x))
  have base := (mapOne .rightCode (accNext (Δ := Δ) N (pair s x) .zero)).eqTrans
    (pairFields.right _ _)
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode zero))
  exact (insNext N _ .one).eqTrans (mapThree Program.birth (.refl _) one
    (mapOne .succ (base.eqTrans len)))

structure Between (Δ : List (Formula n)) (s x y i : Term n) where
  left : Proof Δ (boundedEdge s x y)
  right : Proof Δ (boundedEdge s y i)

def atSecond (N : Term n) (h : Above Δ s x i a) :
    Between Δ (secondPoint N s x) x (.unary .succ (count s)) i := by
  have first := stepDown N h
  have l := bornEdge N (.unary .succ (count s)) (stepUp N (Proof.conjLeft h.edge))
  have m := stepUp N (Proof.conjLeft first.edge)
  have r := (stepDown N first).edge
  have e := countNext (Δ := Δ) N s (.unary .succ x)
  exact ⟨shiftEdge (.refl _) e (Floyd.orderTrans (Floyd.birthClosed _ _ _) l m),
    shiftEdge e (.refl _) r⟩

def between (N : Term n) (h : Above Δ s x i a) :
    Between Δ (post N s x .zero) x (plus (count s) .one) i := by
  let k : Term n := .numeral 2
  let t := Birth.prepared N s x k
  have ds := prepareDots (Δ := Δ) N s x k
  have pre : Above Δ t x i a := ⟨transferEdge ds (prepareDown N s x k) h.edge,
    (mapTwo Lists.lookup ds (.refl _)).eqTrans h.top,h.roof⟩
  have cut := atSecond N pre
  have e : Proof Δ (.eq (.unary .succ (count t)) (plus (count s) .one)) :=
    (mapOne .succ (mapOne Lists.size ds)).eqTrans
      ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))).symmEq
  have init := (loopZero (Δ := Δ) N (mid N s x k)).eqTrans (insertedPair N t x)
  exact ⟨growLoop.edges k init (shiftEdge (.refl _) e cut.left),
    growLoop.edges k init (shiftEdge e (.refl _) cut.right)⟩

def completed (N y : Term n) (h : Above Δ s x i a) :
    Between Δ (inserted N s x y) x (plus (count s) .one) i :=
  let mid := between N h
  ⟨Birth.stable N y (.numeral 2) (Birth.stable N y (.numeral 2) mid.left),
    Birth.stable N y (.numeral 2) (Birth.stable N y (.numeral 2) mid.right)⟩

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
