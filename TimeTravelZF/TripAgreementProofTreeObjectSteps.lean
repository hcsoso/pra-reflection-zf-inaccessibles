import TimeTravelZF.TripAgreementProofTreeObjectContext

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
namespace ObjectLift
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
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
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    let z := pointer c
    Proof Δ (Store.state N p (output N s (Anchor.index s g) .one) log stack trees
      (Env.extended false y (lhs x)) (push d (val (Library.Encode.env (Γ.map F.lift))))
      (push (rhs x) xs) (push (noteAt z) ann) (push (refAt z) refs) (push z ms)
      (push c (lifted y (lhs x) xs cs Γ))) := by
  have body := Proof.conjRight (Proof.conjRight (Reframe.openObject (Store.lookup old hit)))
  exact Store.advance _ .zero (Store.enter (atObject _ same old) body)

def packed (A : F) (b : Nat) (y x c : Term n) :=
  let t := valueAt y b
  node (header (tagTerm 10 (val (form A))) (tagTerm 3 (pair t x)) y .zero)
    (NumericLift.rebuild A (Env.extended false y t) x (Reframe.run y c)) .zero

def atInstance (A : F) (b : Nat)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (inside : Proof Δ (inRange (Env.obj y) (val (lit b))))
    (live : Proof Δ (Rows.done s (Env.obj y) (Env.obj y) (Env.obj y)))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A)))))) :
    let F := neg (tagTerm 10 (val (form A)))
    let t := pick ctx ann F
    let r := pick ctx refs F
    let c := packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) c
    let z := pointer out
    Proof Δ (Store.state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.instArg y (val (lit b)) ctx xs l)) (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))) := by
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := instanceBody (y := y) A b inside (.conjIntro ok (.conjRight prior))
  have e := (Env.objectEq (Δ := Δ) y (val (lit b))).symmEq
  have self := Occurrence.transport e e (Rows.recovered live inside)
  exact Store.invoke old denied (Context.useExact (packObject .zero .zero self body))
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
