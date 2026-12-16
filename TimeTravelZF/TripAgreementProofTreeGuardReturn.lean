import TimeTravelZF.TripAgreementProofTreeGuardSave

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
namespace Guard
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg)
open Inputs (pick)
open Cert (sent)
open Context (usable)

def cut (g f pc l : Term n)
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (h : Proof Δ (state N p s log stack trees ctx xs cs)) :
    let t := Annotation.token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    let m := Exit.markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Proof Δ (state N p (Exit.dst N s g) next (snoc stack ms) (snoc trees cs)
      (push (neg f) ctx) (Exit.saved N s g (Exit.branch pc w) xs)
      (push (node (header (neg f) x w z) .zero .zero) cs)) :=
  .conjIntro (store _ _ _ _ _ _ (.conjLeft h) (Store.current data) _ (.conjRight h))
    (Depth.Inspect.add (Depth.Transport.draw (Anchor.index s g) (.unary .succ .one)
      (Store.current data) (.conjRight h)) (Depth.Inspect.leaf (by decide)
        (Depth.Atomic.other (by decide) (by decide) (by decide) (by decide))))

def invoke (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (ok : Proof Δ (Depth.Inspect.ok s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) x) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft old)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  have saved := fetch (Proof.conjLeft guard) site
  exact .conjIntro (trip _ _ _ _ _ _ (.conjLeft guard))
    (Depth.Inspect.invoke old denied arg ok (.conjRight saved))

def clash (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) :=
  invoke old guard denied (Context.select (Store.current old) hit) (Depth.Inspect.select (.conjRight guard) hit)
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
