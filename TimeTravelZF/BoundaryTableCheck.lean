import TimeTravelZF.BoundaryTableFields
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


/- Parameterize only the packet test. The tree layout, course recursion
    and operand order agree definitionally with the original checker. -/
variable (op : Program 2)
def check (N p s log f x y z a b i j : Term n) :=
  Formula.conj (row op (baseAt N p s log y (Env.obj y)) f x z)
    (.conj (.imp (.eq (hd f) (.numeral 9))
      (.conj (.eq x (evidencePair (lhs x) (rhs x)))
        (.conj (child y (lhs f) (lhs x) a i) (child y (rhs f) (rhs x) b j))))
    (.conj (.imp (.eq (hd f) (.numeral 10))
      (.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))
        (.conj (agrees s (lhs x) (lhs x))
          (child (Env.extended false y (lhs x)) (tl f) (rhs x) a i))))
      (.imp (.eq (hd f) (.numeral 11))
        (.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))
          (child (Env.extended true y (lhs x)) (tl f) (rhs x) a i)))))

def schema : Formula 12 := check op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
theorem free : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 800000 in
theorem inst (N p s log f x y z a b i j : Term n) :
    (schema op).subst (vals N p s log f x y z a b i j) = check op N p s log f x y z a b i j := by
  simp only [schema,vals,check,Inputs.row,Track.Batch.baseAt,Env.obj,Env.extended,child,stamp,header,pointer,
    details,evidencePair,node,tagTerm,agrees,validAt,count,size,dots,same,graph,Internal.lower,
    lhs,rhs,fst,snd,hd,tl,pair,Formula.subst,Term.subst_one,Term.subst_binary,
    Term.subst_unary,Term.numeral,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def step : Program 3 := .comp (Test.code (schema op)) fields
def value (N p s log c : Term n) := Term.binary (paramCourse (step op)) c (config N p s log)
def valid (N p s log y f x c : Term n) := child y f x c (value op N p s log c)
def facts (N p s log f x y z a b : Term n) :=
  check op N p s log f x y z a b (value op N p s log a) (value op N p s log b)

theorem original (N p s log y f x c : Term n) :
    valid Track.Batch.testAt N p s log y f x c = ProofTree.valid N p s log y f x c := rfl
end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
