import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularDispatch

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

namespace Seal.Regular
open TriggerDraw

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

open Annotation (origin)
variable {arg out : Term n}

def deniedAt (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    Proof Δ (mem (push (sourceF r) (Links.context r)) (neg goal)) := by
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (checkedRow row)))
  exact memTail _ ((mapTwo Lists.member eq (.refl _)).eqTrans (memHead _ _))

def skipOverlap (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    Proof Δ (Formula.eq (sourceF r) (neg goal)).neg := by
  have code := (Proof.conjLeft (checkedRow row)).eqTrans questionEq
  exact .impIntro (.impElim (Anchor.distinct 10 8 (by decide))
    ((headEq _ _).symmEq.eqTrans ((mapOne .leftCode
      (mapOne .pred ((PRA.under _ code).symmEq.eqTrans assumeEq))).eqTrans (headEq _ _))))

def readDenial (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one))
    (sel : Proof Δ (Exit.selected (push (sourceF r) (Links.context r))
      (push x (Annotation.deps t)) (neg goal) y)) :
    Proof Δ (.eq (hd (Annotation.deps t)) y) := by
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (checkedRow row)))
  have index := (mapTwo findSlot eq (.refl (neg goal))).eqTrans (posHit _ _)
  have skip := (posMiss _ (skipOverlap row)).eqTrans (mapOne .succ index)
  have got := (mapTwo getDefault (.refl (push x (Annotation.deps t))) skip).eqTrans
    ((Env.next _ _ .zero).eqTrans (Row.headSlot _))
  exact got.symmEq.eqTrans (Inputs.value sel)

def frameBack (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (Context.equalEnv (Annotation.frame t) (Mixed.frameFor t)) := by
  have eq : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ zero
  have data := mapOne bindings eq.symmEq
  exact .conjIntro (mapOne .leftCode data) (mapOne .rightCode data)

def selectedReturn (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (complete : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    let N := (source driver).budget p
    let b := Mixed.boardFor s t
    let h := Mixed.traceFor g t
    let x := Cert.sent (origin t) arg
    let z := pick (push (sourceF r) (Links.context r)) (push (noteAt (pointer out)) (notes r)) (neg goal)
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor (wholeTape h b (lhs x)) z)
      (Mixed.boardFor (offered N h b (lhs x)) z)
      (Mixed.nextFor z (argument b (Facts.pt (Annotation.frame t) .zero) (lhs x)
        (hd (Annotation.deps t)) (lhs (rhs x)))) := by
  have control := Gate.restoreAt s row (Proof.conjLeft (Proof.conjRight complete))
  have shape := Proof.conjLeft (Proof.conjRight (checkedRow row))
  have kind := (mapOne .leftCode shape).eqTrans (pairFields.left _ _)
  have edge := Proof.conjRight (challenge old complete row)
  have path := Store.route (Proof.conjLeft old.sites) old.back.data (deniedAt row)
  have cap := large (Δ := Δ) driver p
  have pos := positiveOf (withinPrev (replaceBound (Proof.conjLeft control).symmEq (.refl _) (Birth.predLower cap)))
  have run := Minimum.Reply.recodeSpecial old
  exact synchronize run pos
    (renewedPlay (.conjLeft (.conjRight run.state)) cap (.conjLeft control) (.conjRight control) edge)
    (emitRenewed _ _ _ _ _ _ kind) (readDenial row path.sel) path.ret path.jump

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
