import TimeTravelZF.BoundaryTableInduction
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree.Parametric
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt)
open Annotation (consEq)
variable {log : Term n}


namespace Checked
open Context (owner equalEnv base values)
variable (op : Program 2) {ctx xs cs : Term n}

def usable (N p s log y f x c : Term n) :=
  Formula.conj (valid op N p s log (owner c) f x c) (equalEnv y (owner c))

def schema : Formula 8 := usable op (.var 0) (.var 1) (.var 2) (.var 3)
  (.var 4) (.var 5) (.var 6) (.var 7)
theorem free : QuantifierFree (schema op) := .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
theorem inst (N p s log y f x c : Term n) :
    (schema op).subst (values N p s log y f x c) = usable op N p s log y f x c := by
  simp only [schema,usable,valid,owner,equalEnv,Env.obj,Env.nums,child,ProofTree.stamp,header,pointer,details,node,value,config,lhs,rhs,hd,
    tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def test : Program 2 := .comp (Test.code (schema op)) Context.fields
def checks (N p s log y ctx xs cs : Term n) :=
  Inputs.aligned (test op) (base N p s log y) ctx xs cs

open Path.Copy (L R)
def testEq (N p s log y f x c : Term n) :
    Proof Δ (.eq (.binary (test op) (pair f (pair x c)) (base N p s log y))
      (.app (Test.code (schema op)) (values N p s log y f x c))) := by
  let ts := Path.binaryArgs (pair f (pair x c)) (base N p s log y)
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (base N p s log y)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ts Context.fields)
    (ys := values N p s log y f x c) (.equation (.comp _ Context.fields ts)) ?_
  exact consEq (L env) (consEq (L (R env)) (consEq (L (R (R env))) (consEq (R (R (R env)))
    (consEq (R b) (consEq (L a) (consEq (L (R a)) (consEq (R (R a)) (fun j => Fin.elim0 j))))))))

variable {op : Program 2}

def give (h : Proof Δ (usable op N p s log y f x c)) :
    Proof Δ (Inputs.row (test op) (base N p s log y) f x c) := by
  rw [← inst] at h
  exact (testEq op _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give h)

def take (h : Proof Δ (Inputs.row (test op) (base N p s log y) f x c)) :
    Proof Δ (usable op N p s log y f x c) := by
  rw [← inst]
  exact (Test.correct _ (free op)).take ((testEq op _ _ _ _ _ _ _ _).symmEq.eqTrans h)

theorem original (N p s log y ctx xs cs : Term n) :
    checks Track.Batch.testAt N p s log y ctx xs cs = Context.checks N p s log y ctx xs cs := rfl

def rows {nextOp : Program 2} {dst nextLog : Term n}
    (D : Transport.Raised op nextOp N p s log q dst nextLog)
    (old : Proof Δ (checks op N p s log y ctx xs cs)) :
    Proof Δ (checks nextOp N q dst nextLog y ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact give (.conjIntro (Transport.preserve D
    (.conjLeft (take (Inputs.atRow (PRA.under _ old) assumeEq))))
    (.conjRight (take (Inputs.atRow (PRA.under _ old) assumeEq))))

end Checked
end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
