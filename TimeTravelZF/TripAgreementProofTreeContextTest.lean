import TimeTravelZF.TripAgreementProofTreeContextFrame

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

/-- Keep one full proof certificate per physical context entry.
A duplicate formula may occur with different evidence at each index. -/
def base (N p s log y : Term n) := pair (config N p s log) y
def schema : Formula 8 := usable (.var 0) (.var 1) (.var 2) (.var 3)
  (.var 4) (.var 5) (.var 6) (.var 7)
def values (N p s log y f x c : Term n) : Fin 8 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases y (Fin.cases f
    (Fin.cases x (Fin.cases c Fin.elim0)))))))
theorem free : QuantifierFree schema := .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
theorem inst (N p s log y f x c : Term n) :
    schema.subst (values N p s log y f x c) = usable N p s log y f x c := by
  simp only [schema,usable,valid,owner,equalEnv,Env.obj,Env.nums,child,ProofTree.stamp,header,pointer,details,node,value,config,lhs,rhs,hd,
    tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def fields : Arguments 2 8 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  let a : Program 2 := .proj 0
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (R (.proj 1)) (.cons (L a) (.cons (L (R a)) (.cons (R (R a)) .nil)))))))
def test : Program 2 := .comp (Test.code schema) fields
def checks (N p s log y ctx xs cs : Term n) :=
  Inputs.aligned test (base N p s log y) ctx xs cs

open Path.Copy (L R)
def testEq (N p s log y f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) (base N p s log y))
      (.app (Test.code schema) (values N p s log y f x c))) := by
  let ts := Path.binaryArgs (pair f (pair x c)) (base N p s log y)
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (base N p s log y)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values N p s log y f x c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (R env)) (consEq (L (R (R env))) (consEq (R (R (R env)))
    (consEq (R b) (consEq (L a) (consEq (L (R a)) (consEq (R (R a)) (fun j => Fin.elim0 j))))))))

def give (h : Proof Δ (usable N p s log y f x c)) :
    Proof Δ (Inputs.row test (base N p s log y) f x c) := by
  rw [← inst] at h
  exact (testEq _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def take (h : Proof Δ (Inputs.row test (base N p s log y) f x c)) :
    Proof Δ (usable N p s log y f x c) := by
  rw [← inst]
  exact (Test.correct _ free).take ((testEq _ _ _ _ _ _ _ _).symmEq.eqTrans h)
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
