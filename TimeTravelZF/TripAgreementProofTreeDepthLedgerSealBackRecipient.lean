import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCompare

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

open Support.Check.Scope (argsOf bodyOf)
open Support.Check.Origin (Answer colHole colMatrix)
open Support.Check (chosen)
open Annotation (origin)
variable {ps images : Term n}

def compareTarget (fit : Proof Δ (fitsAt (.unary .succ (.unary .succ (size ps))) c))
    (rows : Proof Δ (Rows.done s h (push i (push j ps)) y)) :
    let f := tagTerm 10 (targetJoin roofFormula (colMatrix c))
    Proof Δ (ObjectWalk.Joint.valid f f s (push i (push j ps)) y) := by
  let l := size ps
  have M := ObjectWalk.Scoped.matrix fit
  have I := ObjectWalk.Scoped.member (incBound (incBound (incBound (fitOfGap (zeroAdd (Δ := Δ) l)))))
  have P := (I.join M).bind
  have len := (sizeCons (Δ := Δ) i (push j ps)).eqTrans (mapOne .succ (sizeCons _ _))
  have ready : ObjectWalk.Scoped.Presentation Δ (size (push i (push j ps)))
      (tagTerm 10 (targetJoin roofFormula (colMatrix c))) :=
    ⟨P.code,liveEq (mapTwo scopedZF len.symmEq (.refl _)) P.scope,P.eq⟩
  exact ready.check rows

def inputEdge (old : Proof Δ (Store.returned N p s log stack trees (Mixed.frameFor t) t r arg out))
    (data : Answer Δ N s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (full : Proof Δ (Full.completeAt labels tape N p s log stack trees t r arg out))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 5))
    (slot : Proof Δ (Travel.slot (argsOf (Annotation.frame t)) (fst (bodyOf (Annotation.frame t)))
      (chosen (Annotation.frame t)))) :
    let x := Cert.sent (origin t) arg
    Proof Δ (boundedEdge (Mixed.boardFor s t) (lhs x) (chosen (Annotation.frame t))) := by
  let x := Cert.sent (origin t) arg
  let w := Annotation.frame t
  let m := fst (bodyOf w)
  have objs := Proof.conjLeft (LeftPlan.bindingsAt x data.frame zero (Proof.conjLeft parts))
  have edge := Proof.conjLeft (children old full data.source)
  have entry := Proof.conjLeft (Physical.read (Proof.conjLeft (Proof.conjLeft edge))
    (Proof.conjLeft (Proof.conjRight edge)))
  have l := (mapTwo getDefault objs (leftField 1 .zero (plus m (.numeral 2)))).eqTrans (Env.first _ _)
  have index := (rightField (Δ := Δ) 1 .zero (plus m (.numeral 2))).eqTrans (twoEq m)
  have rgt := (mapTwo getDefault objs index).eqTrans
    ((Env.next _ _ _).eqTrans ((Env.next _ _ _).eqTrans (Inputs.value slot)))
  have path := Physical.reindex l rgt entry
  exact .impElim (.conjLeft (.conjRight path)) (headEq _ _)

def recipientCaller
    (call : Proof Δ (Track.caller N p (result s a d u v b z) log f x t r w images h y q))
    (joint : Proof Δ (ObjectWalk.Joint.valid h h (result s a d u v b z) (Env.obj c) q))
    (nums : Proof Δ (.eq (Env.nums y) (Env.nums c))) :
    Proof Δ (Track.caller N p (result s a d u v b z) log f x t r w images h c (Env.obj c)) := by
  have rest := Proof.conjRight call
  have info := Proof.conjRight rest
  exact .conjIntro (.conjLeft call) (.conjIntro (.conjLeft rest)
    (.conjIntro ((Proof.conjLeft info).eqTrans (Cert.Vault.Frozen.codeEq nums (.refl _)))
      (LeftPlan.compose (.conjRight info) joint)))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
