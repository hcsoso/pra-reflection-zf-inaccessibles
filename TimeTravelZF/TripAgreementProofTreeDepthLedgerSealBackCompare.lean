import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackAlign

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
variable {ps : Term n}

def doubleShift (v q ps : Term n) := Travel.shift (Travel.shift ps (shift q)) (offset v)
def doublePoint (v q i : Term n) := plus (offset v) (plus (shift q) i)

def twiceAt (v q i ps : Term n) :
    Proof Δ (.eq (doubleShift v q (push i ps)) (push (doublePoint v q i) (doubleShift v q ps))) :=
  (mapTwo shiftSlots (shiftCons _ _ _) (.refl _)).eqTrans (shiftCons _ _ _)

def doubleSame (g : Term n) (src : Support.Evidence Δ N s q k .one u)
    (board : Proof Δ (Color.Checked.state s)) (graph : Proof Δ (extra N q k j u))
    (early : Proof Δ (validAt (.unary .pred q) i)) :
    let v := destination N s q k u
    Proof Δ (agrees (crossed N v g q k) i (doublePoint v q i)) := by
  let v := destination N s q k u
  have key : Proof Δ (Travel.slot (dots v) (.unary .pred q) (priorPoint N q k)) :=
    Denials.prefixSlot _ _ _ _ _ _ (.conjLeft graph)
  have now := parameterSame g key early
  have small := extendBound (fitOfGap (one q)) (extendBound (Transfer.predBound q) early)
  have thenAt := laterSame N g q k (firstSame src board small)
  exact LeftPlan.chain (Floyd.tripClosed _ _ _ _ _ _ _) now thenAt

def doubleRows (g : Term n) (src : Support.Evidence Δ N s q k .one u)
    (board : Proof Δ (Color.Checked.state s)) (graph : Proof Δ (extra N q k j u))
    (early : Proof Δ (Env.live (.unary .pred q) ps)) :
    let v := destination N s q k u
    Proof Δ (Rows.done (crossed N v g q k) ps ps (doubleShift v q ps)) := by
  let v := destination N s q k u
  let o := crossed N v g q k
  have len := Rows.movedSize (Δ := Δ) (shift q) (Proof.refl (size ps))
  refine Inputs.build (.refl _) (Rows.movedSize _ len) (.impIntro ?_)
  let i := Inputs.witness (Inputs.inspect (Rows.test false)) (size ps)
    (Inputs.bundle (Rows.positions o .zero .zero .zero) ps ps (doubleShift v q ps))
  let P := Inputs.inRange ps i
  have lifted : Support.Evidence (P :: Δ) N s q k .one u :=
    ⟨PRA.under P src.archived,PRA.under P src.width,PRA.under P src.before,PRA.under P src.first,
      PRA.under P src.now,PRA.under P src.key,PRA.under P src.mark⟩
  have both := doubleSame g lifted (PRA.under P board) (PRA.under P graph)
    (Env.everyIndex (PRA.under P early) i)
  have first := Rows.shifted (Δ := P :: Δ) (shift q) (Proof.refl (size ps)) (show Proof (P :: Δ) P from assumeEq)
  have second := Rows.shifted (offset v) (PRA.under P len) (show Proof (P :: Δ) P from assumeEq)
  exact Rows.encode (agreeEq (.refl _) ((mapTwo .add (.refl _) first).eqTrans second) both)

def compareRows (g : Term n) (src : Support.Evidence Δ N s q k .one u)
    (board : Proof Δ (Color.Checked.state s)) (graph : Proof Δ (extra N q k j u))
    (early : Proof Δ (Env.live (.unary .pred q) ps))
    (edge : Proof Δ (boundedEdge s i j)) :
    let v := destination N s q k u
    let x := Anchor.index v g
    let obj := push (plus (shift q) i) (push (roofSlot v q) ps)
    Proof Δ (Rows.done (crossed N v x q k) obj obj (doubleShift v q (push i (push q ps)))) := by
  let v := destination N s q k u
  let x := Anchor.index v g
  have tail := doubleRows x src board graph early
  have roof := laterSame N x q k (firstSame src board (withinSelf (inc q)))
  have middle := Rows.changeCaller (twiceAt v q q ps).symmEq (Rows.prepend (roofSlot v q) tail roof)
  have head := memberSameAt N g q k (argumentBelow src board graph edge)
  exact Rows.changeCaller (twiceAt v q i (push q ps)).symmEq (Rows.prepend (plus (shift q) i) middle head)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
