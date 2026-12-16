import TimeTravelZF.TripAgreementProofTreeContextReturn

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
namespace Context
open Cert (sent)
open Cert.Vault.Special
open Track.Batch (noteAt refAt images)
open Annotation (origin)
variable {ctx xs cs : Term n}

open Exit (neg)
open Inputs (pick)
open Track.Batch (allRows)
variable {ann refs ms : Term n}

def returned (N p s log t r x c : Term n) :=
  usable N p (Mixed.boardFor s t) log (resume t) (sourceF r) (sent (origin t) x) c

def returnSchema : Formula 8 := returned (.var 0) (.var 1) (.var 2) (.var 3)
  (.var 4) (.var 5) (.var 6) (.var 7)
theorem returnFree : QuantifierFree returnSchema :=
  .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))

theorem returnSub (N p s log t r x c : Term n) :
    returnSchema.subst (values N p s log t r x c) = returned N p s log t r x c := by
  simp only [returnSchema,returned,usable,valid,owner,equalEnv,Env.obj,Env.nums,child,ProofTree.stamp,
    header,pointer,details,node,value,config,lhs,rhs,hd,tl,Mixed.boardFor,Travel.result,Travel.fields,
    Annotation.keyData,Annotation.markData,Annotation.page,Annotation.pivot,Annotation.markDot,origin,
    Annotation.counter,Annotation.frame,resume,Exit.branch,sourceF,sent,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,Term.subst]
  rfl

def retarget (et : Proof Δ (.eq t a)) (er : Proof Δ (.eq r b))
    (ok : Proof Δ (returned N p s log t r x c)) :
    Proof Δ (returned N p s log a b x c) := by
  rw [← returnSub] at ok ⊢
  refine Annotation.transport returnFree ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _)
    (consEq et (consEq er (consEq (.refl _) (consEq (.refl _) (fun j => Fin.elim0 j))))))))

def resumeChecked (rows : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (old : Proof Δ (checks N p s log y ctx xs cs))
    (link : Proof Δ (linked ctx cs ms)) (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f))
    (saved : let t := pick ctx ann (neg f)
             let r := pick ctx refs (neg f)
             Proof Δ (checks N p (Mixed.boardFor s t) log (Annotation.frame t)
               (Links.context r) (Annotation.deps t) l)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (checks N p (Mixed.boardFor s t) log (resume t)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (answer ctx cs f) l)) := by
  have e := sameSelection rows link denied
  exact add (reframe (branchEnv _ _) saved)
    (retarget (.conjLeft e) (.conjRight e) (atClash old denied hit))
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
