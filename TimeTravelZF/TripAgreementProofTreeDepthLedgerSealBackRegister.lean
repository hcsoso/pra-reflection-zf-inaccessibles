import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackArchives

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

open Support.Check.Origin (insMatrix label)
variable {ps : Term n}

structure Issued (Δ : List (Formula n)) (labels tape N p s log stack trees i j e : Term n) where
  archives : Archives Δ labels tape N p s log stack trees
  checked : Proof Δ (check s tape (size tape) i j e)

def register (g : Term n) (old : Archives Δ labels tape N p s log stack trees)
    (key : Proof Δ (Travel.slot (dots s) j (Support.point N j k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label a ps)))
    (edge : Proof Δ (boundedEdge s i j)) (early : Proof Δ (Env.live j ps))
    (obj : Proof Δ (.eq (Env.obj w) (push i (push j ps)))) (nums : Proof Δ (.eq (Env.nums w) .zero))
    (pos : Proof Δ (evidenceAt labels tape N p s log w (insMatrix a) x c)) :
    let next := Support.Check.Origin.next labels (.numeral 2)
    let more := Records.newTape tape N s g i j w (insMatrix a) x c
    Issued Δ next more N p (Exit.dst N s g) log stack trees i j (issuedCode s i j x) := by
  have archive := old.frozen.pagesOk
  have sync := Proof.conjLeft (Proof.conjRight archive)
  have diag : Diagonal Δ s := Color.Checked.read (Proof.conjRight (LeftPlan.Pages.board archive))
  have A := Physical.forward (diag (Proof.conjLeft edge))
  have B := Physical.forward (diag (Proof.conjLeft (Proof.conjRight edge)))
  have data := Proof.conjRight pos
  have arg : Proof Δ (TriggerDraw.verified labels N p s log w (insMatrix a) x c) :=
    .conjIntro (.conjLeft pos) (.conjLeft data)
  have trace := Proof.conjLeft (Proof.conjRight data)
  have book := old.ledger
  have pages := LeftPlan.Pages.issue archive g book key hit edge early (.refl _) obj nums arg trace
  have geo := TapeGeometry.issue g i j book (LeftPlan.Pages.records archive) old.tapeOk
    arg trace (.conjRight (.conjRight data))
  let body := Records.body (Exit.page N s g) w (insMatrix a) c
  have ok := old.draw (Anchor.index s g) (.numeral 2) (blankDraw _ _) (blankRise _ _)
    (writeRise tape i j x body) pages geo
  have len := Proof.conjLeft (Proof.conjRight pages)
  exact ⟨ok,extend (fun h => h) (fitOfGap ((addZero _).eqTrans len.symmEq))
    (writeCheck N (Anchor.index s g) x body sync A B)⟩

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
