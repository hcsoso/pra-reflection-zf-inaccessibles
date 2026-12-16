import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydClose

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

namespace Floyd

def closed (d g : Term n) := valid d g d

def transport (len : Proof Δ (.eq a d)) (eq : Proof Δ (.eq x g))
    (h : Proof Δ (closed d g)) : Proof Δ (closed a x) :=
  (mapTwo (Inputs.check (nest (nest test))) len
    (mapTwo .pairCode len (mapTwo .pairCode eq len))).eqTrans h

def completed (d g : Term n) : Proof Δ (closed d (.binary Diagram.closeEdges d g)) :=
  transport (.refl _) (Grid.closeEq d g) (.impElim (all d g d) (withinSelf d))

def boardClosed (s : Term n) :=
  Formula.conj (closed (count s) (Travel.graph s)) (closed (count s) (Birth.below s))

def saturate (len : Proof Δ (.eq (count s) d)) (eq : Proof Δ (.eq (diagram s) (sat d g h))) :
    Proof Δ (boardClosed s) :=
  .conjIntro (transport len ((mapOne .leftCode eq).eqTrans (satEq d g h)) (completed d (Grid.address Grid.glue d g)))
    (transport len ((mapOne .rightCode eq).eqTrans (downEq d g h)) (completed d (Grid.address Grid.arrows d (pair (eqPart d g) h))))

def birthClosed (N s t : Term n) : Proof Δ (boardClosed (born N s t)) := by
  have rest := (mapOne .rightCode (Birth.board (Δ := Δ) N s t)).eqTrans (pairFields.right _ _)
  exact saturate (countNext N s t)
    (((mapOne .leftCode rest).eqTrans (pairFields.left _ _)).eqTrans (Birth.updateEq s t))

def drawClosed (N s x k : Term n) : Proof Δ (boardClosed (output N s x (.unary .succ k))) := by
  have e := loopNext (Δ := Δ) N (mid N s x (.unary .succ k)) k
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode e))
  have diag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e))
  have h := birthClosed (Δ := Δ) N (loop N (mid N s x (.unary .succ k)) k) .zero
  exact .conjIntro (transport len (mapOne .leftCode diag) (.conjLeft h))
    (transport len (mapOne .rightCode diag) (.conjRight h))

variable {m : Term n}
def projectBoth (ds len eq down ctl : Program 3) (ys : Fin 3 → Term n)
    (e : Proof Δ (.eq (.app len ys) m)) (p : Proof Δ (.eq (.app eq ys) g))
    (q : Proof Δ (.eq (.app down ys) h)) :
    Proof Δ (.eq (fst (snd (.app (pairCode.apply₂ ds
      (pairCode.apply₂ (Diagram.saturate.apply₃ len eq down) ctl)) ys))) (sat m g h)) := by
  have satOk := ternaryComp Diagram.saturate len eq down ys e p q
  have inner := binaryComp .pairCode _ ctl ys satOk (.refl _)
  have rest := (mapOne .rightCode (binaryComp .pairCode ds _ ys (.refl _) inner)).eqTrans
    (pairFields.right _ _)
  exact (mapOne .leftCode rest).eqTrans (pairFields.left _ _)

def pasteBoth (s a d u v j z : Term n) :
    Proof Δ (.eq (diagram (result s a d u v j z))
      (sat (plus (width u) (count s)) (raw s a d u v j) (combined s u z))) := by
  let ys := input u (snd s) (Travel.fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have len := binaryComp .add _ _ ys
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old))
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys cur))
  have board : Proof Δ (.eq (snd (result s a d u v j z))
      (.ternary Trip.pasteBoard u (snd s) (Travel.fields a d v j z))) := pairFields.right _ _
  exact (mapOne .leftCode (mapOne .rightCode board)).eqTrans
    (projectBoth _ _ pasteLinks Trip.arrows _ ys len (rawEq _ _ _ _ _ _ _) (combinedEq _ _ _ _ _ _ _))

def tripClosed (s a d u v j z : Term n) : Proof Δ (boardClosed (result s a d u v j z)) :=
  saturate (countTrip _ _ _ _ _ _ _) (pasteBoth _ _ _ _ _ _ _)

def orderTrans (ok : Proof Δ (boardClosed s)) (left : Proof Δ (boundedEdge s a b))
    (right : Proof Δ (boundedEdge s b c)) : Proof Δ (boundedEdge s a c) := by
  have l := Proof.conjLeft left
  have m := Proof.conjLeft right
  have r := Proof.conjLeft (Proof.conjRight right)
  exact .conjIntro l (.conjIntro r (compose (.conjRight ok) l m r m
    (.conjRight (.conjRight left)) (.conjRight (.conjRight right))))

def sameTrans (ok : Proof Δ (boardClosed s)) (left : Proof Δ (boundedSame s a b))
    (right : Proof Δ (boundedSame s b c)) : Proof Δ (boundedSame s a c) := by
  have l := Proof.conjLeft left
  have m := Proof.conjLeft right
  have r := Proof.conjLeft (Proof.conjRight right)
  exact .conjIntro l (.conjIntro r (compose (.conjLeft ok) l m r m
    (.conjRight (.conjRight left)) (.conjRight (.conjRight right))))

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
