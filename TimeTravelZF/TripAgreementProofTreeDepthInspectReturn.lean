import TimeTravelZF.TripAgreementProofTreeDepthTransportViews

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

namespace Inspect
open Context (usable)
open Track.Batch (noteAt)
open Cert (sent)

def applyAt (receiver : Proof Δ (usable N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (usable N p s log y g x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (ok (Mixed.boardFor s (noteAt (pointer b))) (.binary Path.Copy.applyCode b c)) := by
  have eq := Proof.conjRight argument
  have D := Context.callerEnv (w := Context.owner c) (.conjIntro (Proof.conjLeft eq).symmEq
    (Proof.conjRight eq).symmEq) (Context.call receiver)
  have data := Proof.conjLeft argument
  exact .impElim (.conjRight (Path.Copy.changeOutput (Path.Copy.applyEq b data)
    (Path.Copy.receiveCertified data D))) h

def returnSchema : Formula 3 := ok (Mixed.boardFor (.var 0) (.var 1)) (.var 2)
def returnArgs (s t c : Term n) : Fin 3 → Term n := Fin.cases s (Fin.cases t (Fin.cases c Fin.elim0))
theorem returnSub (s t c : Term n) :
    returnSchema.subst (returnArgs s t c) = ok (Mixed.boardFor s t) c := by
  simp only [returnSchema,ok,value,Mixed.boardFor,Travel.result,Travel.fields,
    Annotation.keyData,Annotation.markData,Annotation.page,Annotation.pivot,Annotation.markDot,origin,
    pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,Term.subst]
  rfl

def retarget (e : Proof Δ (.eq t a)) (h : Proof Δ (ok (Mixed.boardFor s t) c)) :
    Proof Δ (ok (Mixed.boardFor s a) c) := by
  rw [← returnSub] at h ⊢
  exact Annotation.transport (.eq _ _) (consEq (.refl _) (consEq e
    (consEq (.refl _) (fun j => Fin.elim0 j)))) h

def invoke (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (h : Proof Δ (ok s c))
    (saved : let t := pick ctx ann (neg f)
             let r := pick ctx refs (neg f)
             Proof Δ (aligned (view s (Annotation.page t)) (Links.context r)
               (Annotation.deps t) (Env.get trees (Links.number r)))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (aligned (Mixed.boardFor s t) (push (sourceF r) (Links.context r))
      (push (sent (origin t) x) (Annotation.deps t))
      (push (.binary Path.Copy.applyCode (pick ctx cs (neg f)) c) (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft old)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  have data := Store.fetch (Proof.conjLeft (Proof.conjRight old)) site
  have e := Context.sameSelection rows (Proof.conjRight (Proof.conjRight (Proof.conjRight old))) denied
  exact add (Transport.restore _ _ _ _ _ (.conjLeft data) saved)
    (retarget (.conjLeft e) (applyAt (Context.select (Store.current old) denied) arg h))

def clash (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (active : Proof Δ (aligned s ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f))
    (saved : let t := pick ctx ann (neg f)
             let r := pick ctx refs (neg f)
             Proof Δ (aligned (view s (Annotation.page t)) (Links.context r)
               (Annotation.deps t) (Env.get trees (Links.number r)))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (aligned (Mixed.boardFor s t) (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (Context.answer ctx cs f) (Env.get trees (Links.number r)))) :=
  invoke old denied (Context.select (Store.current old) hit) (select active hit) saved
end Inspect
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
