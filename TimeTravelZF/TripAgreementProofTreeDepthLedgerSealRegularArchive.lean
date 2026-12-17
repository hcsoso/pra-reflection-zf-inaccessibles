import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularStore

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

namespace Write
variable (rows : Rows Δ labels tape N p (view (offered N g s y) (sheet N g s y)) log
  (frame a y) depsCtx (stash d m) ann₀ refs₀ ms₀ cs₀)
include rows

def joint (h : Proof Δ (checks labels N p (offered N g s y) log stack trees ctx xs cs)) :
    Proof Δ (checks labels N p (offered N g s y) (register N g s a y d m log question depsCtx ann₀ refs₀)
      (snoc stack ms₀) (snoc trees cs₀) ctx xs cs) := by
  let q := base N g s y
  have page : Proof Δ (mem (fst (offered N g s y)) (sheet N g s y)) :=
    Saved.reserve _ _ _
  have guard := Joint.guard h
  have sound := Joint.sound h
  have book := Joint.book h
  have G := Guard.append (ms := ms₀) (w := frame a y) (u := sheet N g s y) (Proof.conjLeft guard)
    (.conjIntro rows.context rows.safety) question (count q) (Birth.fresh N q) .zero .zero ann₀ refs₀
  have D := Deep.Saved.append question (count q) (Birth.fresh N q) .zero .zero (frame a y)
    (sheet N g s y) ann₀ refs₀ (Proof.conjLeft sound) rows.arithmetic
  have A := Saved.append question (count q) (Birth.fresh N q) .zero .zero (frame a y) ann₀ refs₀
    (Ledger.State.saved book) page rows.ledger
  exact .conjIntro (.conjIntro G (.conjRight guard))
    (.conjIntro (.conjIntro D (.conjRight sound))
      (.conjIntro (Ledger.State.sync book) (.conjIntro (Ledger.State.boards book)
        (.conjIntro A (Ledger.State.active book)))))

def full (old : Proof Δ (Full.active labels tape N p (offered N g s y) log stack trees ctx xs cs)) :
    Proof Δ (Full.active labels tape N p (offered N g s y)
      (register N g s a y d m log question depsCtx ann₀ refs₀) (snoc stack ms₀) (snoc trees cs₀)
      ctx xs cs) := by
  let q := base N g s y
  have prev := Proof.conjLeft old
  have basic := Proof.conjLeft prev
  have physical := Proof.conjLeft (Proof.conjRight basic)
  have marks := Proof.conjLeft (Proof.conjRight prev)
  have geo := Proof.conjRight (Proof.conjRight old)
  have bound : Proof Δ (mem (fst (offered N g s y)) (sheet N g s y)) := Saved.reserve _ _ _
  have P := PhysicalSaved.append (u := sheet N g s y) question (count q) (Birth.fresh N q)
    .zero .zero (frame a y) ann₀ refs₀ (Physical.State.saved physical) rows.physical
  have T := ArchiveCheck.append question (count q) (Birth.fresh N q) .zero .zero (frame a y)
    ann₀ refs₀ (Seal.State.saved marks) bound rows.records
  have G := GeometryArchive.append question (count q) (Birth.fresh N q) .zero .zero (frame a y)
    ann₀ refs₀ (Geometry.State.saved geo) bound rows.geometry
  exact .conjIntro (.conjIntro (.conjIntro (joint rows (.conjLeft basic))
    (.conjIntro (.conjIntro (Physical.State.board physical)
      (.conjIntro P (Physical.State.active physical)))
      (preserveLog _ _ _ _ _ _ _ _ _ (.conjRight (.conjRight basic)))))
    (.conjIntro (.conjIntro (Seal.State.sync marks) (.conjIntro T (Seal.State.active marks)))
      (LeftPlan.Pages.append (.conjRight (.conjRight prev)) _)))
    (.conjIntro (.conjLeft (.conjRight old)) (.conjIntro G (Geometry.State.active geo)))

end Write

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
