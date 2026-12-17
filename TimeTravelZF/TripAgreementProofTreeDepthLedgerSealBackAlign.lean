import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackExistential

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

def agreeEq (l : Proof Δ (.eq i a)) (r : Proof Δ (.eq j b)) (old : Proof Δ (agrees s i j)) :
    Proof Δ (agrees s a b) := by
  have fwd := TraceOrder.sameAt l r (Physical.forward old)
  have rev := TraceOrder.sameAt r l (Physical.backward old)
  exact .conjIntro (.conjLeft fwd) (.conjIntro (.conjLeft rev)
    (.conjIntro (.conjRight (.conjRight fwd)) (.conjRight (.conjRight rev))))

def firstSame (src : Support.Evidence Δ N s q k .one u)
    (board : Proof Δ (Color.Checked.state s)) (early : Proof Δ (validAt (inc q) i)) :
    Proof Δ (agrees (destination N s q k u) i (plus (shift q) i)) :=
  agreeEq (.refl _) (mapTwo .add (src.width.eqTrans (twoEq _).symmEq) (.refl _))
    (alignedAt src (Color.Checked.read (.conjRight board)) early)

def laterSame (N g q k : Term n) (old : Proof Δ (agrees s i j)) :
    Proof Δ (agrees (crossed N s g q k) (plus (offset s) i) (plus (offset s) j)) :=
  agreeEq (mapTwo .add (crossWidth _ _ _) (.refl _)) (mapTwo .add (crossWidth _ _ _) (.refl _))
    (ObjectWalk.Joint.carryEdge _ _ _ _ _ _ (ObjectWalk.Joint.drawEdge _ _ _ old))

def parameterSame (g : Term n) (key : Proof Δ (Travel.slot (dots s) (.unary .pred q) (priorPoint N q k)))
    (early : Proof Δ (validAt (.unary .pred q) i)) :
    Proof Δ (agrees (crossed N s g q k) i (plus (offset s) i)) := by
  let l := Term.unary .pred q
  let a := priorPoint N q k
  let d := Birth.mark N (originAt N s g)
  let page := Support.marked N s g
  have atI := (mapTwo Lists.lookup (historyOne N l (.unary .pred k)) (Proof.refl i)).eqTrans
    (rangeSlot early)
  have broad := extendBound (fitOfGap (one l)) early
  have live := extendBound (inside (Birth.outputSlot N g (.numeral 2) key)) broad
  have past := extendBound (inside (Support.onMarked N g key)) broad
  have same := drawDiagonal (Δ := Δ) N s g .one live
  have both := deliver d l q (u := page)
    (link atI atI past live live (.conjLeft (.conjRight (.conjRight same))))
  exact agreeEq (.refl _) (mapTwo .add (crossWidth _ _ _) (.refl _)) both

def memberSameAt (N g q k : Term n) (edge : Proof Δ (boundedEdge s i (.unary .pred q))) :
    let a := Anchor.index s g
    Proof Δ (agrees (crossed N s a q k) i (plus (offset s) i)) := by
  let x := Anchor.index s g
  let a := priorPoint N q k
  let d := Birth.mark N (originAt N s x)
  have past := Match.edgeAt N g edge
  have live := Proof.conjLeft (Birth.stable N x (.numeral 2) edge)
  have same := drawDiagonal (Δ := Δ) N s x .one live
  have hist := (mapTwo Lists.lookup (freshHist N (Birth.roof N (originAt N s x))) (.refl i)).eqTrans
    (rangeSlot (Proof.conjLeft past))
  have both := memberAgree a a q (u := Support.marked N s x)
    (Proof.conjLeft past) live live hist (Proof.conjRight past)
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight same)))
  exact agreeEq (.refl _) (mapTwo .add (crossWidth _ _ _) (.refl _)) both

def argumentBelow (src : Support.Evidence Δ N s q k .one u)
    (board : Proof Δ (Color.Checked.state s))
    (graph : Proof Δ (extra N q k j u)) (edge : Proof Δ (boundedEdge s i j)) :
    Proof Δ (boundedEdge (destination N s q k u) (plus (shift q) i) (.unary .pred q)) := by
  let a := keyPoint N q k
  let d := markPoint N q k
  have l := Proof.conjLeft (Proof.conjRight graph)
  have r := inside (Proof.conjLeft graph)
  have past := extendBound r (extendBound (fitOfGap (one (.unary .pred q))) l)
  have cnt := (countTrip (Δ := Δ) s a d u a (inc q) (inc (inc q))).symmEq
  have saved : Proof Δ (boundedEdge (destination N s q k u) j (.unary .pred q)) :=
    .conjIntro (replaceBound cnt (.refl _) (oldBound s past))
      (.conjIntro (replaceBound cnt (.refl _) (oldBound s r))
        (pasteEdge _ _ _ _ (oldBound s past) (oldBound s r) (catLeft _ (catLeft _ (.conjRight (.conjRight graph))))))
  have small := extendBound (fitOfGap (one q)) (extendBound (Transfer.predBound q) l)
  have same := firstSame src board small
  have len := src.width.eqTrans (twoEq _).symmEq
  have moved := TriggerDraw.shiftEdge (mapTwo .add len (.refl _)) (mapTwo .add len (.refl _))
    (shiftedEdge a d u a (inc q) (inc (inc q)) edge)
  have first := Floyd.replaceRight (Floyd.tripPhysical _ _ _ _ _ _ _) moved (Physical.backward same)
  exact Floyd.orderTrans (Floyd.tripClosed _ _ _ _ _ _ _) first saved

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
