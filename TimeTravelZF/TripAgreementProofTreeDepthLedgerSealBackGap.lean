import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRoof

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
open Support.Check.Origin (colMatrix)
variable {ps : Term n}

/-- The translated matrix has no occurrence of its third object slot. -/
def skipRoof (l r : Term n) (rows : Proof Δ (Rows.done s h ps ps))
    (fit : Proof Δ (fitsAt (inc (inc (size ps))) c))
    (argSelf : Proof Δ (agrees s i i)) (witnessSelf : Proof Δ (agrees s j j)) :
    Proof Δ (ObjectWalk.Joint.valid (colMatrix c) (colMatrix c) s
      (push j (push i (push l ps))) (push j (push i (push r ps)))) := by
  have same := ObjectWalk.Joint.enter (ObjectWalk.Joint.enter (ObjectWalk.Scoped.twice rows fit)
    witnessSelf) argSelf
  have left := ObjectWalk.Relabel.collectMatrix l fit (ObjectWalk.Reverse.flipValid same)
  exact ObjectWalk.Relabel.collectMatrix r fit (ObjectWalk.Reverse.flipValid left)

def roofSlot (s q : Term n) := plus (offset s) q

def roofSlotEq (src : Support.Evidence Δ N s q k b u) :
    Proof Δ (.eq (roofSlot (destination N s q k u) q)
      (plus (shift q) (roofSlot s q))) := by
  have cnt : Proof Δ (.eq (count (destination N s q k u)) (plus (shift q) (count s))) :=
    (countTrip _ _ _ _ _ _ _).eqTrans (mapTwo .add (src.width.eqTrans (twoEq _).symmEq) (.refl _))
  have off := (mapTwo .add cnt (Proof.refl (.numeral 3))).eqTrans (addAssoc _ _ _)
  exact (mapTwo .add off (.refl _)).eqTrans (addAssoc _ _ _)

def recipient (v q i ps : Term n) :=
  Env.packed .one .zero .zero (pair (push (plus (shift q) i) (push (roofSlot v q) ps)) .zero)

def openedAtRoof (i j : Term n) (src : Support.Evidence Δ N s q k b u)
    (board : Proof Δ (Color.Checked.state s)) (early : Proof Δ (Env.live q ps)) :
    let t := indexNote N q k u
    let v := recipient (destination N s q k u) q i ps
    let w := Env.extended false v (plus (shift q) j)
    Proof Δ (ObjectWalk.Nested.ready s (Annotation.page t) (Annotation.keyData t) (Annotation.pivot t)
      (push .zero (push .zero (push .zero ps))) (Env.obj w) (push j (push i (push (roofSlot s q) ps)))) := by
  let v := recipient (destination N s q k u) q i ps
  have saved := ObjectWalk.Mixed.onEncoded (inc q) (inc (inc q)) (inc q) (markPoint N q k)
    .zero .zero .zero .zero (initialRows src board (Env.enlarge early (fitOfGap (one q))))
  have ready := ObjectWalk.Nested.openAt j (ObjectWalk.Nested.openAt i
    (ObjectWalk.Nested.openAt (roofSlot s q) (ObjectWalk.Nested.beginAt (.conjIntro saved (.refl _)))))
  have len := (indexWidth src).symmEq
  have slot := (roofSlotEq src).eqTrans (mapTwo .add len (.refl _))
  have base := (Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) v))).eqTrans
    (mapTwo .nodeCode (mapTwo .add len (.refl _)) (mapTwo .nodeCode slot (.refl _)))
  have top := Proof.conjLeft (Env.extendEq (Δ := Δ) false v (plus (shift q) j))
  exact castReady (top.eqTrans (mapTwo .nodeCode (mapTwo .add len (.refl _)) base)) ready

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
