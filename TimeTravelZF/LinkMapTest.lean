import TimeTravelZF.LinkMapCode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Transport
variable {key other : Term n}
def premise (N p s y z j a d u v key other l log k c h : Term n) :=
  Formula.conj (Denials.usable N p s y z j a d u v key other l)
    (.conj (valid (world N p s) (pair log k) (formula c) (physical c) c)
      (.conj (compatible (formula c) h)
        (Internal.lower (Denials.rank other) (Denials.rank (formula c)))))

def claim (N p s y z j a d u v key other l log k c h : Term n) :=
  Formula.imp (premise N p s y z j a d u v key other l log k c h)
    (valid (world N p (result s a d u v j z)) (pair log k) h (sent j (physical c)) (tree a u j c h))

def schema : Formula 17 := claim
  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16)

set_option maxHeartbeats 1000000 in
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def values (N p s y z j a d u v key other l log k c h : Term n) : Fin 17 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases y (Fin.cases z (Fin.cases j (Fin.cases a (Fin.cases d (Fin.cases u (Fin.cases v (Fin.cases key (Fin.cases other (Fin.cases l (Fin.cases log (Fin.cases k (Fin.cases c (Fin.cases h (Fin.elim0)))))))))))))))))

set_option maxHeartbeats 1600000 in
theorem instantiate (N p s y z j a d u v key other l log k c h : Term n) :
    schema.subst (values N p s y z j a d u v key other l log k c h) = claim N p s y z j a d u v key other l log k c h := by
  simp only [schema,values,claim,premise,valid,value,matchesAt,node,header,note,pointer,details,
    formula,physical,world,result,Travel.fields,sent,tree,address,request,compatible,Links.shape,
    Denials.rank,lhs,rhs,hd,tl,Denials.usable,Denials.record,Denials.live,Denials.held,Travel.slot,
    tableAt,compiledTable,part,tailAt,entries,drop,cat,Internal.lower,required,cost,reserve,plus,
    depth,demand,summary,width,dots,same,graph,stamp,credit,history,snoc,size,push,fst,snd,pair,
    Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def data (N p s y z j a d u v key other l log k : Term n) :=
  pair N (pair p (pair s (pair y (pair z (pair j (pair a (pair d (pair u (pair v (pair key (pair other (pair l (pair log (k))))))))))))))

def selectors : Arguments 2 17 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let q0 : Program 2 := .proj 1
  let q1 := R q0
  let q2 := R q1
  let q3 := R q2
  let q4 := R q3
  let q5 := R q4
  let q6 := R q5
  let q7 := R q6
  let q8 := R q7
  let q9 := R q8
  let q10 := R q9
  let q11 := R q10
  let q12 := R q11
  let q13 := R q12
  let q14 := R q13
  .cons (L q0) (.cons (L q1) (.cons (L q2) (.cons (L q3) (.cons (L q4) (.cons (L q5) (.cons (L q6) (.cons (L q7) (.cons (L q8) (.cons (L q9) (.cons (L q10) (.cons (L q11) (.cons (L q12) (.cons (L q13) (.cons q14 (.cons (L i) (.cons (R i) (.nil)))))))))))))))))

def test : Program 2 := .comp (Test.code schema) selectors
def below (N p s y z j a d u v key other l log k i : Term n) := passes test i (data N p s y z j a d u v key other l log k)
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
