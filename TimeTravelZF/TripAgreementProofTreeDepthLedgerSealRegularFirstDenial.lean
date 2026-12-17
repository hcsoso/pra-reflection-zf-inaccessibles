import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularRebind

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

open SetLog (withSets)

def firstTree (i a w ctx xs ann refs ms : Term n) :=
  let no := neg (target a)
  Minimum.denialTree goal (Exit.get ctx xs no) (frame (Facts.pt w a) (Facts.pt w i))
    (pick ctx ann no) (pick ctx refs no) (Track.Batch.images (pick ctx ms no))

def firstDenial (I : Nat) (i labels tape : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (no : Proof Δ (mem ctx (neg (target (.numeral I))))) :
    Entry Δ labels tape N p s log (frame (Facts.pt w (.numeral I)) (Facts.pt w i))
      (neg goal) (Exit.get ctx xs (neg (target (.numeral I))))
      (firstTree i (.numeral I) w ctx xs ann refs ms) := by
  have slot := Track.Batch.selectedCall (Proof.conjRight (Proof.conjLeft old)) no
  have read := Exit.getEq (Proof.conjLeft (Proof.conjRight slot))
  have call := changePayload read (Track.fromPending slot)
  exact denialEntry labels tape (changeCaller I _ range (.refl _) (targetEq I).symmEq call)

def initialRegistration (I : Nat)
    (old : Running Δ driver (withSets Gate.code) p j g s (Funding.terminal 20 (pair i (.numeral I)) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (clear : Proof Δ (Clear.state s log))
    (range : Proof Δ (Inputs.inRange (Env.obj w) (.numeral I)))
    (hit : Proof Δ (mem ctx (joinCode 1 i (.numeral I))))
    (no : Proof Δ (mem ctx (neg (target (.numeral I))))) :
    let a := Term.numeral (n := n) I
    Proof Δ (registered labels tape ((source driver).budget p) p g s (Facts.pt w a) (Facts.pt w i)
      (Exit.get ctx xs (neg (target a))) (Exit.get ctx xs (joinCode 1 i a))
      log stack trees w ctx xs ann refs ms cs (firstTree i a w ctx xs ann refs ms)) := by
  have ok := Proof.conjLeft (Proof.conjRight old.run.site.sync.state)
  have pos := positiveOf (withinPrev (Funding.enough old.run.funds.localBound))
  have pinnedRows := pinBlock (Facts.pt w i) ok pos (.conjIntro old.data active)
  exact initialWrite old active clear hit (firstDenial I i _ _ (.conjLeft pinnedRows) range no)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
