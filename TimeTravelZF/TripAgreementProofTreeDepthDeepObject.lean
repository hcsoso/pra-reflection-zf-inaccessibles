import TimeTravelZF.TripAgreementProofTreeDepthDeepNumeric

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
open Cert.Vault.Correspondence (agreement)
open ObjectWalk Occurrence
def objectWitness {Γ : Ctx} (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    Proof Δ (state log trees
      (push d (val (Library.Encode.env (Γ.map F.lift))))
      (push (rhs x) xs)
      (push c (ObjectLift.lifted y (lhs x) xs cs Γ))) := by
  have tree := Store.lookup old hit
  have kid := unpackObject (Proof.conjLeft tree)
    (select (Proof.conjRight guard) hit)
  have checked := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Store.current old)
  have prior := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjRight guard)
  let a := lhs (Exit.get ctx xs (tagTerm 10 d))
  exact extend (.conjIntro (.conjLeft guard)
    (mapped F.lift (Env.extended false y a) (fun A => Signature.objects A Nat.succ)
      (fun A => (Library.Partial.Walk.codeEq _ _).eqTrans
        ((Library.Partial.objectLift y a A).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq))
      (fun A ⦃_ _⦄ h => ObjectLift.liftOne a A h) Γ checked prior)) kid

def objectInstance (A : F) (b : Nat)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (inside : Proof Δ (inRange (Env.obj y) (val (lit b))))
    (live : Proof Δ (Rows.done s (Env.obj y) (Env.obj y) (Env.obj y)))
    (guard : Proof Δ (state log trees ctx xs cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A)))))) :
    let F := neg (tagTerm 10 (val (form A)))
    let t := pick ctx ann F
    let r := pick ctx refs F
    let c := ObjectLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs F) c
    Proof Δ (state log trees
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (Cert.Vault.instArg y (val (lit b)) ctx xs l)) (Annotation.deps t))
      (push out (Env.get trees (Links.number r)))) := by
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := ObjectLift.instanceBody (y := y) A b inside (.conjIntro ok (.conjRight prior))
  have e := (Env.objectEq (Δ := Δ) y (val (lit b))).symmEq
  have self := Occurrence.transport e e (Rows.recovered live inside)
  have nums : Proof Δ (agreement y (Env.extended false y (ObjectLift.valueAt y b))
      (val (form (A.inst b))) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.renameLabel (Proof.conjRight (Env.extendEq false y (ObjectLift.valueAt y b))).symmEq
        0 (ZF.push b id) A).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)
  have src := ProofTree.relabel (.refl _) prem (.refl _) (Reframe.exactFrame prior)
  have transferred := rebuild src body
    (Signature.reverse (Signature.objects A (ZF.push b id))) nums
    (reframe y (.conjLeft prior) (select (.conjRight guard) hit))
  exact invoke old guard denied (Context.useExact (packObject .zero .zero self body))
    (object transferred)

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
