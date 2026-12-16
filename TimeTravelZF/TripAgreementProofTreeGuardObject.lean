import TimeTravelZF.TripAgreementProofTreeGuardNumeric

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
open Library.Encode Source.Quote
open ObjectWalk Occurrence

def objectWitness {Γ : Ctx} (g : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    Proof Δ (state N p (output N s (Anchor.index s g) .one) log stack trees
      (push d (val (Library.Encode.env (Γ.map F.lift))))
      (push (rhs x) xs)
      (push c (ObjectLift.lifted y (lhs x) xs cs Γ))) := by
  have tree := Store.lookup old hit
  have body := Proof.conjRight (Proof.conjRight (Reframe.openObject tree))
  have kid := Depth.Inspect.unpackObject (Proof.conjLeft tree)
    (Depth.Inspect.select (Proof.conjRight guard) hit)
  have checked := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight guard)
  exact advance _ .one (.conjIntro (.conjLeft guard)
    (Depth.Inspect.add (Depth.Inspect.mapped F.lift _ (fun A => Signature.objects A Nat.succ)
      Γ checked prior) kid))
    (Context.add (Store.current (ObjectLift.atObject _ same old)) body)

def objectInstance (A : F) (b : Nat)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (inside : Proof Δ (inRange (Env.obj y) (val (lit b))))
    (live : Proof Δ (Rows.done s (Env.obj y) (Env.obj y) (Env.obj y)))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A)))))) :
    let F := neg (tagTerm 10 (val (form A)))
    let t := pick ctx ann F
    let r := pick ctx refs F
    let c := ObjectLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) c
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.instArg y (val (lit b)) ctx xs l)) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := ObjectLift.instanceBody (y := y) A b inside (.conjIntro ok (.conjRight prior))
  have e := (Env.objectEq (Δ := Δ) y (val (lit b))).symmEq
  have self := Occurrence.transport e e (Rows.recovered live inside)
  have link := Links.join (Links.formulaEq prem)
    (Signature.reverse (Signature.objects A (ZF.push b id)))
  exact invoke old guard denied (Context.useExact (packObject .zero .zero self body))
    (Depth.Inspect.object (Depth.Inspect.rebuildAt A
      (Reframe.exactFrame prior) (Depth.Rebind.preserve (.conjLeft prior)
        (Depth.Inspect.select (.conjRight guard) hit)) link))
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
