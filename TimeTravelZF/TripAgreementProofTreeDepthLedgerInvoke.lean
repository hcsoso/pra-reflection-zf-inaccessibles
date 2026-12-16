import TimeTravelZF.TripAgreementProofTreeDepthLedgerState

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

namespace State
open Exit (neg)
open Cert (sent)
open Context (usable)
variable (h₀ : Proof Δ (state labels s log trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
include h₀ data guard

def invoke (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (ok : Proof Δ (TreeCheck.ok labels s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (state labels (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) x) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft data)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  exact .conjIntro ((sync h₀).eqTrans (mapOne Lists.size (pairFields.left _ _).symmEq))
    (.conjIntro (Path.LedgerCopy.nextBoard caller (boards h₀))
      (.conjIntro (Saved.trip _ _ _ _ _ _ (sync h₀) (boards h₀) guard (saved h₀))
        (TreeCheck.invoke data (boards h₀) (sync h₀) denied arg ok (Saved.fetch (saved h₀) site))))

def clash (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state labels (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) :=
  invoke h₀ data guard denied (Context.select (Store.current data) hit) (TreeCheck.select (active h₀) hit)
end State

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
