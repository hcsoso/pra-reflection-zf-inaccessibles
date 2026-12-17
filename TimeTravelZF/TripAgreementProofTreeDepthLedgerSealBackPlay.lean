import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackGuards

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

open Support.Check (Returned earlier)
open Support.Check.Origin (Answer)
open Support (inc)

def restored (N s t : Term n) :=
  let w := Annotation.frame t
  destination N (Mixed.boardFor s t) (rep w) (Exit.key w) (earlier s w)

def historyAfter (g t : Term n) := push (move (rep (Annotation.frame t))) (Mixed.traceFor g t)

def seedAt (N g s t : Term n) := Anchor.index (restored N s t) (historyAfter g t)

def drawn (N g s t : Term n) := output N (restored N s t) (seedAt N g s t) (.numeral 2)

def drawnHistory (N g s t : Term n) := push (Birth.action (seedAt N g s t) (.numeral 2)) (historyAfter g t)

def room (data : Returned Δ N s t b) : Proof Δ (Reindex.room (restored N s t)) :=
  replaceBound (mapOne .leftCode (Exit.restoredControls _ _ _ _ _ _ _)).symmEq (.refl _) data.budget

def playback (data : Answer Δ N s f t r h c b)
    (old : Proof Δ (Anchor.valid N (Mixed.traceFor g t) (Mixed.boardFor s t)))
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t))) :
    let q := rep (Annotation.frame t)
    Multi.Played Δ N (Mixed.traceFor g t) (Mixed.boardFor s t) (batch q (seedAt N g s t))
      (drawnHistory N g s t) (drawn N g s t) := by
  have paid := extendBound data.paid (Denials.positive _)
  have first := (Multi.empty old).trip (guards data.page.dots paid (Color.Checked.read (.conjRight board)))
  exact first.draw (Anchor.ready (.conjRight first.full) (room data.page)) (Proof.succNotZero .one)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
