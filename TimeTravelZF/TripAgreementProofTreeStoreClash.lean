import TimeTravelZF.TripAgreementProofTreeStoreSave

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg)
open Inputs (pick)
open Cert (sent)

def atClash (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (moved (Annotation.keyData t) (Annotation.page t) (pick ctx ann f)) (notes r))
      (push (pick ctx refs f) (children r))
      (push (Context.response ctx ann refs ms f) (Env.get stack (Links.number r)))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) := by
  have pages := Proof.conjLeft old
  have rows := Proof.conjRight pages
  have B := Proof.conjRight old
  have data := Proof.conjRight B
  have caller := Track.fromPending (selectedCall rows denied)
  have D := Track.read (Proof.conjLeft caller)
  have saved := fetch (Proof.conjLeft B) D.acc.index
  exact .conjIntro (Pages.atClash pages denied hit)
    (.conjIntro (trip _ _ _ _ _ _ (.conjLeft B))
      (.conjIntro (Context.resumeChecked rows (.conjLeft data) (.conjRight data) denied hit
        (Move.restore _ _ _ _ _ (.conjLeft saved)))
        (Context.linkedReturn rows (.conjRight data) denied hit (.conjRight saved))))
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
