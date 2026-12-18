import TimeTravelZF.BoundaryTableCanonical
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


namespace Transport
open Context (owner)
open Move (form proofAt)
variable {dst nextLog : Term n}
variable (op nextOp : Program 2)
def claim (N p s log q dst nextLog c : Term n) :=
  Formula.imp (valid op N p s log (owner c) (form c) (proofAt c) c)
    (.eq (value nextOp N q dst nextLog c) .one)

def schema : Formula 8 := claim op nextOp (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
def values (N p s log q dst nextLog c : Term n) : Fin 8 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases q (Fin.cases dst
    (Fin.cases nextLog (Fin.cases c Fin.elim0)))))))
theorem free : QuantifierFree (schema op nextOp) := .imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
theorem inst (N p s log q dst nextLog c : Term n) :
    (schema op nextOp).subst (values N p s log q dst nextLog c) = claim op nextOp N p s log q dst nextLog c := by
  simp only [schema,claim,owner,form,proofAt,valid,child,ProofTree.stamp,header,pointer,details,node,
    value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst]
  rfl

def params (N p s log q dst nextLog : Term n) := pair (config N p s log) (pair q (pair dst nextLog))
def fields : Arguments 2 8 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  let e := R (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (L e) (.cons (L (R e)) (.cons (R (R e)) (.cons (.proj 0) .nil)))))))
def test : Program 2 := .comp (Test.code (schema op nextOp)) fields
def below (N p s log q dst nextLog i : Term n) :=
  Inputs.passes (test op nextOp) i (params N p s log q dst nextLog)

open Path.Copy (L R)
def testEq (N p s log q dst nextLog c : Term n) :
    Proof Δ (.eq (.binary (test op nextOp) c (params N p s log q dst nextLog))
      (.app (Test.code (schema op nextOp)) (values N p s log q dst nextLog c))) := by
  let ts := Path.binaryArgs c (params N p s log q dst nextLog)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log q dst nextLog)) := .equation (.proj 1 ts)
  have env := L b
  refine Proof.replaceArgs (f := Test.code (schema op nextOp)) (xs := argumentTerms ts fields)
    (ys := values N p s log q dst nextLog c) (.equation (.comp _ fields ts)) ?_
  exact consEq (L env) (consEq (L (R env)) (consEq (L (R (R env))) (consEq (R (R (R env)))
    (consEq (L (R b)) (consEq (L (R (R b))) (consEq (R (R (R b))) (consEq a (fun j => Fin.elim0 j))))))))

variable {op nextOp : Program 2}

def earlier (ih : Proof Δ (below op nextOp N p s log q dst nextLog i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid op N p s log y f x c)) :
    Proof Δ (valid nextOp N q dst nextLog y f x c) := by
  have law := (Test.correct _ (free op nextOp)).take
    ((testEq op nextOp N p s log q dst nextLog c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .conjIntro (.conjLeft old) (.impElim law (canonical old))

end Transport
end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
