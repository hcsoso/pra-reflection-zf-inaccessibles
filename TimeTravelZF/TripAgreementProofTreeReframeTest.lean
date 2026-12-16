import TimeTravelZF.TripAgreementProofTreeReframeProgram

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
namespace Reframe
open Context (owner equalEnv)
open Move (form proofAt)

def claim (N p s log w c : Term n) :=
  Formula.imp (valid N p s log (owner c) (form c) (proofAt c) c)
    (valid N p s log (frame w (owner c)) (form c) (proofAt c) (run w c))

def schema : Formula 6 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def values (N p s log w c : Term n) : Fin 6 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases w (Fin.cases c Fin.elim0)))))
theorem free : QuantifierFree schema := .imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
theorem inst (N p s log w c : Term n) :
    schema.subst (values N p s log w c) = claim N p s log w c := by
  simp only [schema,claim,owner,form,proofAt,valid,child,ProofTree.stamp,header,pointer,details,node,
    frame,run,Env.obj,Env.nums,Env.packed,value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def params (N p s log w : Term n) := pair (config N p s log) w
def fields : Arguments 2 6 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (R (.proj 1)) (.cons (.proj 0) .nil)))))
def test : Program 2 := .comp (Test.code schema) fields
def below (N p s log w i : Term n) := Inputs.passes test i (params N p s log w)

open Path.Copy (L R)
def testEq (N p s log w c : Term n) :
    Proof Δ (.eq (.binary test c (params N p s log w))
      (.app (Test.code schema) (values N p s log w c))) := by
  let ts := Path.binaryArgs c (params N p s log w)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log w)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values N p s log w c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (R env)) (consEq (L (R (R env))) (consEq (R (R (R env)))
    (consEq (R b) (consEq a (fun j => Fin.elim0 j))))))

def earlier (ih : Proof Δ (below N p s log w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (valid N p s log (frame w y) f x (run w c)) := by
  have law := (Test.correct _ free).take
    ((testEq N p s log w c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  have head := (mapOne .leftCode (mapOne .pred (Proof.conjLeft old))).eqTrans (headEq _ _)
  have e := mapOne bindings (Context.ownerEq old)
  exact relabel (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapOne .leftCode e) (mapOne .rightCode e)))))
    (Annotation.head head) (Annotation.head (Annotation.tail head)) (.impElim law (Move.canonical old))
end Reframe
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
