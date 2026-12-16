import TimeTravelZF.TripAgreementProofTreeDepthRebuildRows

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

def unpack (g : Term n)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (h : Proof Δ (state N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    let c := pick ctx cs (tagTerm 9 d)
    Proof Δ (state N p (output N s (index s g) .one) log stack trees
      (push (fst d) (push (snd d) ctx)) (Links.projected ctx xs d)
      (push (lhs c) (push (rhs c) cs))) := by
  have tree := Store.lookup old hit
  have kids := Proof.conjRight (ProofTree.split (Proof.conjLeft tree))
  have e := Proof.conjRight tree
  have pair := Depth.Inspect.split (Proof.conjLeft tree) (Depth.Inspect.select (Proof.conjRight h) hit)
  exact advance (index s g) .one (.conjIntro (.conjLeft h)
    (Depth.Inspect.add (Depth.Inspect.add (.conjRight h) (.conjRight pair)) (.conjLeft pair)))
    (Context.add (Context.add (Store.current old)
      (Context.changeEnv e (Context.useExact (.conjRight kids))))
      (Context.changeEnv e (Context.useExact (.conjLeft kids))))

def splitPair (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) :
    let F := neg (joinCode 9 f h)
    let t := pick ctx ann F
    let r := pick ctx refs F
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) (Store.joined y ctx xs cs f h)
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.pairArg ctx xs f h)) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have l := Store.lookup old left
  have r := Store.lookup old right
  exact invoke old guard denied (Reframe.join .zero l r) (Depth.Inspect.combine
    (Depth.Rebind.preserve (.conjLeft l) (Depth.Inspect.select (.conjRight guard) left))
    (Depth.Rebind.preserve (.conjLeft r) (Depth.Inspect.select (.conjRight guard) right)))
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
