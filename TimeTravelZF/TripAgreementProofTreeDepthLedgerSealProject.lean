import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRecordOpen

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

/-- The variable renaming of an insertion skips position one. The two
pivots may therefore be inserted independently after comparing the witness. -/
def project (j k : Term n) (rows : Proof Δ (Rows.done s g ps q))
    (fit : Proof Δ (fitsAt (.unary .succ (size ps)) c)) (wit : Proof Δ (agrees s i x)) :
    Proof Δ (ObjectWalk.Joint.valid (insMatrix c) (insMatrix c) s
      (push i (push j ps)) (push x (push k q))) := by
  have original := ObjectWalk.Joint.enter (ObjectWalk.Scoped.once rows fit) wit
  have left := ObjectWalk.Reverse.flipValid (ObjectWalk.Relabel.insertMatrix j fit
    (ObjectWalk.Reverse.flipValid original))
  exact ObjectWalk.Relabel.insertMatrix k fit left

def historyAt (N j k : Term n) :
    Proof Δ (.eq (history (Support.point N j k .zero)) (indices j)) :=
  Annotation.tail (Annotation.tail (pairFields.right _ _))

def stampAt (N j k : Term n) :
    Proof Δ (.eq (Travel.stamp (Support.point N j k .zero)) k) :=
  Annotation.head (pairFields.right _ _)

def parameters (board : Proof Δ (Color.Checked.state s))
    (key : Proof Δ (Travel.slot (dots s) y (Support.point N y k .zero)))
    (pivot : Proof Δ (Travel.slot (fst u) j (Support.point N j k .zero)))
    (early : Proof Δ (Env.live y ps)) (saved : Proof Δ (Env.live j ps)) :
    Proof Δ (Rows.pending s u (Support.point N y k .zero) (Support.point N j k .zero) ps ps ps) := by
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  let idx := Inputs.witness (Inputs.inspect (Rows.test true))
    (size ps) (Inputs.bundle (Rows.positions s u (Support.point N y k .zero)
      (Support.point N j k .zero)) ps ps ps)
  let P := Inputs.inRange ps idx
  have left := Env.everyIndex (PRA.under P saved) idx
  have right := Env.everyIndex (PRA.under P early) idx
  have live := extendBound (withinPrev (inside (PRA.under P key))) right
  have self := Color.Checked.read (PRA.under P (.conjRight board)) live
  exact Rows.encode (link
    ((mapTwo Lists.lookup (historyAt _ _ _) (.refl _)).eqTrans (rangeSlot left))
    ((mapTwo Lists.lookup (historyAt _ _ _) (.refl _)).eqTrans (rangeSlot right))
    (extendBound (withinPrev (inside (PRA.under _ pivot))) left)
    live live (.conjLeft (.conjRight (.conjRight self))))

def onPaste (z : Term n) (board : Proof Δ (Color.Checked.state s))
    (key : Proof Δ (Travel.slot (dots s) y (Support.point N y k .zero)))
    (pivot : Proof Δ (Travel.slot (fst u) j (Support.point N j k .zero)))
    (early : Proof Δ (Env.live y ps)) (saved : Proof Δ (Env.live j ps))
    (fit : Proof Δ (fitsAt (.unary .succ (size ps)) c))
    (imgs : Proof Δ (images s d i j x y)) (l : Proof Δ (validAt (width u) i))
    (down : Proof Δ (mem (pastDown u) (pair i j))) :
    let dst := result s (Support.point N y k .zero) d u (Support.point N j k .zero) j z
    Proof Δ (ObjectWalk.Joint.valid (insMatrix c) (insMatrix c) dst
      (push i (push j ps)) (shift (push x (push y ps)) (width u))) := by
  have rows := Rows.deliver d j z (parameters board key pivot early saved)
  have pos := Proof.conjLeft imgs
  have edge := Proof.conjRight pos
  have wit := memberAgree (Support.point N y k .zero) (Support.point N j k .zero) z l
    (Proof.conjLeft edge) (Proof.conjLeft (Proof.conjRight edge))
    (Proof.conjLeft pos) down (Proof.conjRight (Proof.conjRight edge))
  have eq := (shiftCons (Δ := Δ) x (push y ps) (width u)).eqTrans
    (mapTwo .nodeCode (.refl _) (shiftCons y ps (width u)))
  exact ObjectWalk.Reverse.resetRight eq (project j _ rows fit wit)

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
