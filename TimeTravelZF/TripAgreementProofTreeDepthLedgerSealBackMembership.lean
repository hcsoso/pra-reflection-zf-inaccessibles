import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackWrite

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

open Support.Check.Origin (Side rightHole label)
open Support.Check.Scope (bodyOf)
open Annotation (origin)
variable {ps : Term n}

def sealedGeometry (hit : Proof Δ (Travel.slot labels (timeAt s j) (label c ps))) :
    Proof Δ (Geometry.needed labels s i j x) := by
  have h : Proof Δ (Member.needed (flagAt s j) (label c ps) (TraceOrder.valid s i (Row.chain x))) :=
    .impIntro (.conjIntro (inactive (by decide)) (inactive (by decide)))
  exact Member.map (.refl _) (Inputs.value hit).symmEq h id

def issuedMember (old : Issued Δ labels tape N p (output N s g (.numeral 2)) log stack trees i j
      (issuedCode s i j x))
    (key : Proof Δ (Travel.slot (dots s) j (Support.point N j k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label c ps)))
    (edge : Proof Δ (boundedEdge s i j))
    (same : Proof Δ (agrees s j a)) :
    Regular.Evidence Δ labels tape (output N s g (.numeral 2)) i a (issuedCode s i j x) := by
  have board := LeftPlan.Pages.board old.archives.frozen.pagesOk
  have matchAt := ObjectWalk.Joint.drawEdge N g (.numeral 2) same
  have pointEq := Color.Checked.matchAt board matchAt
  have now := Inputs.value (Birth.outputSlot N g (.numeral 2) key)
  have stamp := (mapOne .leftCode (mapOne .rightCode now)).eqTrans (Match.stampAt _ _ _)
  have loc := (Proof.conjRight pointEq).symmEq.eqTrans stamp
  have tag := (mapTwo Lists.lookup (.refl _) loc).eqTrans hit
  have phys := Floyd.drawPhysical (Δ := Δ) N s g .one
  have path := Birth.stable N g (.numeral 2) edge
  have left := Physical.forward (Color.Checked.read (Proof.conjRight board) (Proof.conjLeft path))
  have right := Physical.forward matchAt
  have checkAt := rebind phys left right (Proof.refl _) old.checked
  exact ⟨Atomic.ofSeal (by decide),Member.sealed tag,Floyd.replaceRight phys path right,
    .impIntro (.impIntro (PRA.under _ (PRA.under _ checkAt))),sealedGeometry tag⟩

def rightMember (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    let N := (source driver).budget p
    let x := Cert.sent (origin t) arg
    let q := rep (Annotation.frame t)
    Regular.Evidence Δ (Support.Check.Origin.next labels (.numeral 2)) (rightTape tape N g s t x out)
      (drawn N g s t) (locate q x) (plus (shift q) q) (freshSeal N s t x) := by
  let q := rep (Annotation.frame t)
  have src := data.reply.page.dots
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have same := alignedAt src (Color.Checked.read (Proof.conjRight board)) (withinSelf (Support.inc q))
  have eq := mapTwo .add (src.width.eqTrans (twoEq _).symmEq) (Proof.refl q)
  have l := TraceOrder.sameAt (.refl _) eq (Physical.forward same)
  have rgt := TraceOrder.sameAt eq (.refl _) (Physical.backward same)
  exact issuedMember (writeRight old tag data full) (Denials.prefixSlot _ _ _ _ _ _ src.before)
    (blankDraw _ _ data.entry) (rightEdge old data full)
    (.conjIntro (.conjLeft l) (.conjIntro (.conjLeft rgt)
      (.conjIntro (.conjRight (.conjRight l)) (.conjRight (.conjRight rgt)))))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
