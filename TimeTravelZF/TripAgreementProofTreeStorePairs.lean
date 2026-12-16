import TimeTravelZF.TripAgreementProofTreeStoreEnter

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

open Context (usable)
open Inputs (pick)
open Exit (neg)
open Cert (sent)

def lookup (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (usable N p s log y f (Exit.get ctx xs f) (pick ctx cs f)) := by
  have h := Inputs.select (current old) hit
  have tree := Context.select (current old) hit
  exact .conjIntro (relabel (.refl _) (.refl _) (Exit.getEq (.conjLeft h)).symmEq (.conjLeft tree))
    (.conjRight tree)

def atUnpack (g : Term n) (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    let c := pick ctx cs (tagTerm 9 d)
    let a := pointer (lhs c)
    let b := pointer (rhs c)
    Proof Δ (state N p (output N s (index s g) .one) log stack trees y
      (push (fst d) (push (snd d) ctx)) (Links.projected ctx xs d)
      (push (noteAt a) (push (noteAt b) ann)) (push (refAt a) (push (refAt b) refs))
      (push a (push b ms)) (push (lhs c) (push (rhs c) cs))) := by
  have tree := lookup old hit
  have kids := Proof.conjRight (ProofTree.split (Proof.conjLeft tree))
  have e := Proof.conjRight tree
  exact advance (index s g) .zero (enter (enter old
    (Context.changeEnv e (Context.useExact (.conjRight kids))))
    (Context.changeEnv e (Context.useExact (.conjLeft kids))))

def joined (y ctx xs cs f h : Term n) :=
  node (header (joinCode 9 f h) (Cert.Vault.pairArg ctx xs f h) y .zero)
    (Reframe.run y (pick ctx cs f)) (Reframe.run y (pick ctx cs h))

def atSplit (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) :
    let F := neg (joinCode 9 f h)
    let t := pick ctx ann F
    let r := pick ctx refs F
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) (joined y ctx xs cs f h)
    let z := pointer out
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.pairArg ctx xs f h)) (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))) :=
  invoke old denied (Reframe.join .zero (lookup old left) (lookup old right))
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
