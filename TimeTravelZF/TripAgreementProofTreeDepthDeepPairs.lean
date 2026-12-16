import TimeTravelZF.TripAgreementProofTreeDepthDeepReturn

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
namespace Deep
open Context (usable)
open Cert (sent)

def combine (l : Proof Δ (ok a)) (r : Proof Δ (ok b)) :
    Proof Δ (ok (node (header (joinCode 9 f g) x y z) a b)) :=
  make _ _ (.conjIntro (.conjIntro
    (Truth.change (Cert.Vault.Dynamic.conjunction true f g (Env.nums y)).symmEq
      (.conjIntro (inactive (by decide)) (inactive (by decide)))) (inactive (by decide)))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def object (h : Proof Δ (ok a)) :
    Proof Δ (ok (node (header (tagTerm 10 f) x y z) a .zero)) :=
  make _ _ (.conjIntro (.conjIntro
    (Truth.change (Cert.Vault.Dynamic.object true f (Env.nums y)).symmEq
      (.conjIntro (inactive (by decide)) (inactive (by decide)))) (inactive (by decide)))
    (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ h)) (inactive (by decide)))))

def number {A : F} (e : Proof Δ (.eq (lhs x) t))
    (body : Proof Δ (valid N p s log (Env.extended true y t) (val (form A)) q a))
    (h : Proof Δ (ok a)) :
    Proof Δ (ok (node (header (tagTerm 11 (val (form A))) x y z) a .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (read body h))
  exact make _ _ (.conjIntro
    (Truth.ofNumber (Encode.tag 11 (Encode.ident (form A))) (Truth.introduce e root))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))))

def unpack (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (h : Proof Δ (state log trees ctx xs cs)) (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    let c := pick ctx cs (tagTerm 9 d)
    Proof Δ (state log trees (push (fst d) (push (snd d) ctx)) (Links.projected ctx xs d)
      (push (lhs c) (push (rhs c) cs))) := by
  have tree := Store.lookup old hit
  have kids := split (Proof.conjLeft tree) (select (Proof.conjRight h) hit)
  exact extend (extend h (.conjRight kids)) (.conjLeft kids)

def splitPair (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) :
    let F := neg (joinCode 9 f h)
    let t := pick ctx ann F
    let r := pick ctx refs F
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) (Store.joined y ctx xs cs f h)
    Proof Δ (state log trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.pairArg ctx xs f h)) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have l := Store.lookup old left
  have r := Store.lookup old right
  exact invoke old guard denied (Reframe.join .zero l r) (combine
    (reframe y (.conjLeft l) (select (.conjRight guard) left))
    (reframe y (.conjLeft r) (select (.conjRight guard) right)))

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
