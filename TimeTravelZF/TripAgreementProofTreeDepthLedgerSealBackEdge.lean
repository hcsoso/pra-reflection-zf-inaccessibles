import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackWitness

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
open Support.Check.Origin (Side rightHole)
open Support.Check.Scope (bodyOf)
open Annotation (origin)

def alignedAt (src : Support.Evidence Δ N s q k b u)
    (diag : Diagonal Δ s) (early : Proof Δ (validAt (inc q) i)) :
    Proof Δ (agrees (destination N s q k u) i (plus (width u) i)) := by
  have atI := (mapTwo Lists.lookup (historyOne N (inc q) (inc k)) (Proof.refl i)).eqTrans
    (rangeSlot early)
  have before := extendBound (inside src.before) early
  have now := extendBound (inside src.now) early
  have self := diag now
  exact deliver _ _ _ (link atI atI before now now (.conjLeft (.conjRight (.conjRight self))))

def returnEdge (src : Support.Evidence Δ N s q k b u)
    (diag : Diagonal Δ s) (edge : Proof Δ (boundedEdge s i q)) :
    Proof Δ (boundedEdge (destination N s q k u) (plus (shift q) i) q) := by
  let a := keyPoint N q k
  let d := markPoint N q k
  have same := alignedAt src diag (withinSelf (inc q))
  have copied := shiftedEdge a d u a (inc q) (inc (inc q)) edge
  have movedEdge := Floyd.replaceRight (Floyd.tripPhysical _ _ _ _ _ _ _) copied (Physical.backward same)
  exact TriggerDraw.shiftEdge (mapTwo .add (src.width.eqTrans (twoEq _).symmEq) (.refl _)) (.refl _) movedEdge

def rightEdge (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    :
    let N := (source driver).budget p
    let x := Cert.sent (origin t) arg
    let q := rep (Annotation.frame t)
    Proof Δ (boundedEdge (restored N s t) (locate q x) q) := by
  let x := Cert.sent (origin t) arg
  have prior := Proof.conjLeft full
  have eq := Proof.conjLeft (SetLog.incoming old.back.data (Proof.conjLeft prior) data.reply.source)
  have objs := Proof.conjLeft (LeftPlan.bindingsAt x data.reply.frame old.zero eq)
  have edge := Proof.conjLeft (children old.back.data full data.reply.source)
  have entry := Proof.conjLeft (Physical.read (Proof.conjLeft (Proof.conjLeft edge))
    (Proof.conjLeft (Proof.conjRight edge)))
  have l := (mapTwo getDefault objs (leftField 2 .zero .one)).eqTrans (Env.first _ _)
  have rgt := (mapTwo getDefault objs (rightField 2 .zero .one)).eqTrans
    ((Env.next _ _ _).eqTrans (Env.first _ _))
  have path := Physical.reindex l rgt entry
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight prior))
  exact returnEdge data.reply.page.dots (Color.Checked.read (.conjRight board))
    (.impElim (.conjRight (.conjRight path)) (headEq _ _))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
