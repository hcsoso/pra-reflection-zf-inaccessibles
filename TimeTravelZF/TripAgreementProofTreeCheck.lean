import TimeTravelZF.TripAgreementNestedRoute

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}

/-- A node records the formula, physical proof, current frame and
the packet read by the context check. The frame is checked again
at each child, so an object witness cannot choose its own bindings. -/
def stamp (y f x c : Term n) :=
  Formula.eq c (node (header f x y (pointer c)) (lhs c) (rhs c))

def child (y f x c i : Term n) := Formula.conj (stamp y f x c) (.eq i .one)

def check (N p s log f x y z a b i j : Term n) :=
  Formula.conj (row testAt (baseAt N p s log y (Env.obj y)) f x z)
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

def schema : Formula 12 := check (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (N p s log f x y z a b i j : Term n) : Fin 12 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases f (Fin.cases x
    (Fin.cases y (Fin.cases z (Fin.cases a (Fin.cases b (Fin.cases i (Fin.cases j Fin.elim0)))))))))))

set_option maxHeartbeats 800000 in
theorem inst (N p s log f x y z a b i j : Term n) :
    schema.subst (vals N p s log f x y z a b i j) = check N p s log f x y z a b i j := by
  simp only [schema,vals,check,Inputs.row,Track.Batch.baseAt,Env.obj,Env.extended,child,stamp,header,pointer,
    details,evidencePair,node,tagTerm,agrees,validAt,count,size,dots,same,graph,Internal.lower,
    lhs,rhs,fst,snd,hd,tl,pair,Formula.subst,Term.subst_one,Term.subst_binary,
    Term.subst_unary,Term.numeral,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 3 12 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let i : Program 3 := .proj 0
  let env : Program 3 := .proj 2
  let h := tagP i
  let a := L (bodyP i)
  let b := R (bodyP i)
  let get := fun c => readTable.apply₃ i (.proj 1) c
  .cons (L env) (.cons (L (R env)) (.cons (L (R (R env))) (.cons (R (R (R env)))
    (.cons (L h) (.cons (L (R h)) (.cons (L (R (R h))) (.cons (R (R (R h)))
    (.cons a (.cons b (.cons (get a) (.cons (get b) .nil)))))))))))

def step : Program 3 := .comp (Test.code schema) fields
def config (N p s log : Term n) := pair N (pair p (pair s log))
def value (N p s log c : Term n) := Term.binary (paramCourse step) c (config N p s log)
def valid (N p s log y f x c : Term n) := child y f x c (value N p s log c)
def facts (N p s log f x y z a b : Term n) :=
  check N p s log f x y z a b (value N p s log a) (value N p s log b)
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
