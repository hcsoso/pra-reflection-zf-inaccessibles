import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackDispatch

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

open Support (inc)
open Support.Check (extra)
def priorPoint (N q k : Term n) :=
  Support.point N (.unary .pred q) (.unary .pred k) .one

def crossed (N s x q k : Term n) :=
  let a := priorPoint N q k
  let b := Birth.mark N (originAt N s x)
  let u := Support.marked N s x
  result (post N s x .zero) a b u a (.unary .pred q) q

def crossWidth (N s x : Term n) :
    Proof Δ (.eq (width (Support.marked N s x)) (offset s)) :=
  (countNext N (originAt N s x) .zero).eqTrans
    ((mapOne .succ (widthAt N s x)).eqTrans (addSucc _ (.numeral 2)).symmEq)

def crossGuards (x : Term n)
    (key : Proof Δ (Travel.slot (dots s) (.unary .pred q) (priorPoint N q k)))
    (upper : Proof Δ (Travel.slot (dots s) q (Support.point N q k .one)))
    (early : Proof Δ (validAt (.unary .pred q) i))
    (paid : Proof Δ (Internal.lower N .one)) :
    let l := Term.unary .pred q
    let a := priorPoint N q k
    let o := originAt N s x
    Travel.Guards Δ N (post N s x .zero) l q (plus (count s) (.numeral 2)) (offset s) l
      a (Support.point N q k .one) (fresh N o) (Birth.mark N o) (Support.marked N s x) a l := by
  let l := Term.unary .pred q
  let o := originAt N s x
  have pos := extendBound (Transfer.predBound q) (extendBound early (incBound (fitOfGap (zeroAdd _))))
  have succ := Proof.impElim (zeroCases q) (positiveOf pos)
  have hist := (historyOne (Δ := Δ) N q k).eqTrans ((mapOne Lists.indices succ).eqTrans
    ((rangeNext l).eqTrans (mapTwo Batch.extend (.refl _) (historyOne N l (.unary .pred k)).symmEq)))
  have reserve := drawReserve (Δ := Δ) N s x .zero
  have size := widthAt (Δ := Δ) N s x
  have endEq := (addSucc (Δ := Δ) (count s) (.numeral 2)).eqTrans (mapOne .succ size.symmEq)
  have marker := reserve.live.shape
  have pairEq := marker.last.eqTrans (mapTwo Batch.extend (mapTwo .nodeCode size (.refl _)) (.refl _))
  have here := Support.onMarked N x key
  have image := (mapTwo Lists.lookup (freshHist N (Birth.roof N o)) (.refl l)).eqTrans (rangeSlot (inside here))
  have creditEq : Proof Δ (.eq (credit (priorPoint N q k)) N) :=
    Annotation.head (Annotation.tail (pairFields.right _ _))
  have now := Birth.outputSlot N x (.numeral 2) key
  have self := drawDiagonal (Δ := Δ) N s x .one (inside now)
  exact ⟨now,Birth.outputSlot _ _ _ upper,
    (mapTwo Lists.lookup (.refl _) size.symmEq).eqTrans reserve.live.key,
    (mapTwo Lists.lookup (.refl _) endEq).eqTrans reserve.live.mark,
    mates hist (pairFields.left _ _),marker.keyRoof,mates pairEq marker.markRoof,
    reserve.page,here,image,positiveOf (replaceBound creditEq.symmEq (.refl _) paid),
    creditEq,.conjLeft (.conjRight (.conjRight self))⟩

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
