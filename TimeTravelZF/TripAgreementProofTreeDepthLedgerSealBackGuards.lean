import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCollect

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

open Support (inc point)

def keyPoint (N q k : Term n) := Support.point N (inc q) (inc k) .one
def markPoint (N q k : Term n) := Support.point N (inc (inc q)) (inc (inc k)) .one

def destination (N s q k u : Term n) :=
  result s (keyPoint N q k) (markPoint N q k) u (keyPoint N q k) (inc q) (inc (inc q))

def historyOne (N i k : Term n) :
    Proof Δ (.eq (history (Support.point N i k .one)) (indices i)) :=
  Annotation.tail (Annotation.tail (pairFields.right _ _))

def guards (src : Support.Evidence Δ N s q k b u)
    (paid : Proof Δ (Internal.lower N .one)) (diag : Diagonal Δ s) :
    let a := keyPoint N q k
    let d := markPoint N q k
    Travel.Guards Δ N s (inc q) (inc (inc q)) (inc q) (inc (inc q)) (inc q) a d a d u a (inc q) := by
  have hist := historyOne (Δ := Δ) N (inc (inc q)) (inc (inc k))
  have mate := mates (hist.eqTrans ((rangeNext (inc q)).eqTrans
    (mapTwo Batch.extend (.refl _) (historyOne N (inc q) (inc k)).symmEq))) (pairFields.left _ _)
  have time : Proof Δ (.eq (Travel.stamp (markPoint N q k)) (inc (inc k))) :=
    Annotation.head (pairFields.right _ _)
  have past := (mapTwo Lists.lookup (Proof.refl (fst s)) time).eqTrans src.archived
  have image := (mapTwo Lists.lookup hist (Proof.refl (inc q))).eqTrans (rangeSlot (withinSelf _))
  have full : Proof Δ (.eq (credit (keyPoint N q k)) N) :=
    Annotation.head (Annotation.tail (pairFields.right _ _))
  have self := diag (inside src.key)
  exact ⟨src.key,src.mark,src.key,src.mark,mate,pairFields.left _ _,mate,past,src.first,
    image,positiveOf (replaceBound full.symmEq (.refl _) paid),full,.conjRight (.conjRight (.conjRight self))⟩

def one (q : Term n) : Proof Δ (.eq (plus q .one) (inc q)) :=
  (addSucc q .zero).eqTrans (mapOne .succ (addZero _))

def twoEq (q : Term n) : Proof Δ (.eq (shift q) (inc (inc q))) :=
  (addSucc q .one).eqTrans (mapOne .succ (one q))

def legal (src : Support.Evidence Δ N s q k b u)
    (paid : Proof Δ (Internal.lower N .one)) (board : Proof Δ (Color.Checked.state s)) :
    let dst := destination N s q k u
    Proof Δ (.conj (.eq (.ternary Batch.runBlock N (.unary .succ s) (push (move q) .zero))
      (.unary .succ dst)) (Color.Checked.state dst)) := by
  have trip := guards src paid (Color.Checked.read (.conjRight board))
  exact .conjIntro (Travel.block trip) (Color.Checked.trip trip board)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
