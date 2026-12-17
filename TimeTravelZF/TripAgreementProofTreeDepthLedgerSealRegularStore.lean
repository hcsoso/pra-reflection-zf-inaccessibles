import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularRows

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

def item (N g s a y d m log ann refs : Term n) :=
  let q := base N g s y
  Mixed.item (size log) question (count q) (Birth.fresh N q) .zero .zero
    (frame a y) (sheet N g s y) depsCtx (stash d m) ann refs

namespace Write
variable (rows : Rows Δ labels tape N p (view (offered N g s y) (sheet N g s y)) log
  (frame a y) depsCtx (stash d m) ann₀ refs₀ ms₀ cs₀)
include rows

def archive (old : Proof Δ (Track.Batch.Pages.valid N p (offered N g s y) log stack)) :
    Proof Δ (Track.Batch.Pages.valid N p (offered N g s y)
      (register N g s a y d m log question depsCtx ann₀ refs₀) (snoc stack ms₀)) := by
  let e := item N g s a y d m log ann₀ refs₀
  let q := base N g s y
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (snoc stack ms₀)) len).eqTrans (Birth.last stack ms₀)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => Track.Batch.Pages.preserve e ms₀ h))
      (Track.Batch.Pages.encode question (count q) (Birth.fresh N q) .zero .zero
        (Track.Batch.Pages.assign slot (Track.Batch.appendAll e rows.packets))))

def store (old : Proof Δ (Store.state N p (offered N g s y) log stack trees w ctx xs ann refs ms cs)) :
    Proof Δ (Store.state N p (offered N g s y) (register N g s a y d m log question depsCtx ann₀ refs₀)
      (snoc stack ms₀) (snoc trees cs₀) w ctx xs ann refs ms cs) := by
  let e := item N g s a y d m log ann₀ refs₀
  let q := base N g s y
  have prev := Proof.conjLeft old
  have data := Proof.conjRight old
  exact .conjIntro (.conjIntro (archive rows (.conjLeft prev)) (Track.Batch.appendAll e (.conjRight prev)))
    (.conjIntro (Store.append (w := frame a y) (u := sheet N g s y) (.conjLeft data)
      (.conjIntro rows.context rows.linked) question (count q) (Birth.fresh N q) .zero .zero ann₀ refs₀)
      (.conjIntro (Move.append e (Store.current old)) (.conjRight (.conjRight data))))

end Write

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
