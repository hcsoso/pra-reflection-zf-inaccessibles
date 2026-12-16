import TimeTravelZF.TripAgreementProofTreeNumericInstance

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
namespace NumericLift
open Cert.Vault.Correspondence (agreement)
open Track.Batch
open Library.Encode Source.Quote

open Exit (neg)
open Inputs (pick)
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
variable {ctx xs cs ms stack trees ann refs : Term n}

def atWitness {Γ : Ctx} (g : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    let x := Exit.get ctx xs (tagTerm 11 d)
    let c := lhs (pick ctx cs (tagTerm 11 d))
    let z := pointer c
    Proof Δ (Store.state N p (output N s (index s g) .one) log stack trees
      (Env.extended true y (lhs x)) (push d (val (Library.Encode.env (Γ.map F.liftN))))
      (push (rhs x) xs) (push (noteAt z) ann) (push (refAt z) refs) (push z ms)
      (push c (lifted y (lhs x) xs cs Γ))) := by
  have body := Proof.conjRight (Reframe.openNumber (Store.lookup old hit))
  exact Store.advance _ .zero (Store.enter (atNumber _ same old) body)

def packed (A : F) (b : Num) (y x c : Term n) :=
  let t := valueAt y b
  node (header (tagTerm 11 (val (form A))) (tagTerm 4 (pair t x)) y .zero)
    (rebuild A (Env.extended true y t) x (Reframe.run y c)) .zero

def atInstance (A : F) (b : Num)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.instN b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (val (form A)))))) :
    let F := neg (tagTerm 11 (val (form A)))
    let t := pick ctx ann F
    let r := pick ctx refs F
    let c := packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) c
    let z := pointer out
    Proof Δ (Store.state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.numArg y (val (num b)) ctx xs l)) (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))) := by
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := instanceBody (y := y) A b (.conjIntro ok (.conjRight prior))
  exact Store.invoke old denied (Context.useExact (packNumber .zero .zero body))
end NumericLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
