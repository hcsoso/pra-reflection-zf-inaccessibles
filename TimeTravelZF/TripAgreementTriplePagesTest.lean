import TimeTravelZF.TripAgreementTripleSourceCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track.Batch
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Exit Reindex Lowering Placement Funding Annotation
open Vault.Correspondence (agreement)
variable {ctx xs ann refs ms log : Term n}
namespace Pages
variable {stack pc orig : Term n}

/-- Each log entry checks its own ordered row packets at the saved
page, using the frame in the immutable site and the current log. -/
def condition (N p s log stack k w u ctx xs ann refs : Term n) :=
  Formula.conj (Travel.slot stack k (Env.get stack k))
    (allRows N p (view s u) log w (Env.obj w) ctx xs ann refs (Env.get stack k))

def config (N p s log stack : Term n) := pair N (pair p (pair s (pair log stack)))
def schema : Formula 12 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
def values (N p s log stack k w u ctx xs ann refs : Term n) : Fin 12 → Term n :=
  (Fin.cases N
      (Fin.cases p
      (Fin.cases s
      (Fin.cases log
      (Fin.cases stack
      (Fin.cases k
      (Fin.cases w
      (Fin.cases u
      (Fin.cases ctx
      (Fin.cases xs
      (Fin.cases ann
      (Fin.cases refs
      Fin.elim0))))))))))))

theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

theorem inst (N p s log stack k w u ctx xs ann refs : Term n) :
    schema.subst (values N p s log stack k w u ctx xs ann refs) = condition N p s log stack k w u ctx xs ann refs := by
  simp only [schema,values,condition,Travel.slot,Env.get,allRows,aligned,size,Inputs.passes,Inputs.bad,bundle,
    baseAt,view,Env.obj,fst,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 12 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let cfg : Program 2 := .proj 1
  let c1 := R cfg
  let c2 := R c1
  let c3 := R c2
  let rest := R data
  let mid := R rest
  let id0 := L mid
  let i1 := R id0
  let i2 := R i1
  let i3 := R i2
  let info := R mid
  let entry := L info
  let body := R entry
  let lists := R body
  (.cons (L cfg)
      (.cons (L c1)
      (.cons (L c2)
      (.cons (L c3)
      (.cons (R c3)
      (.cons (L data)
      (.cons (R i3)
      (.cons (L entry)
      (.cons (L body)
      (.cons (L lists)
      (.cons (R lists)
      (.cons (R info)
      .nil))))))))))))

def inspect : Program 2 := .comp (Test.code schema) fields

def equation (N p s log stack k orig j v pc l w u ctx xs ann refs : Term n) :
    Proof Δ (.eq (.binary inspect (Mixed.item k orig j v pc l w u ctx xs ann refs) (config N p s log stack))
      (.app (Test.code schema) (values N p s log stack k w u ctx xs ann refs))) := by
  let item := Mixed.item k orig j v pc l w u ctx xs ann refs
  let base := config N p s log stack
  let ys : Fin 2 → Term n := Fin.cases item (Fin.cases base Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) item) := .equation (.proj 0 ys)
  have cfg : Proof Δ (.eq (.app (.proj 1) ys) base) := .equation (.proj 1 ys)
  have c1 := ((unaryComp .rightCode _ ys cfg).eqTrans (pairFields.right _ _))
  have c2 := ((unaryComp .rightCode _ ys c1).eqTrans (pairFields.right _ _))
  have c3 := ((unaryComp .rightCode _ ys c2).eqTrans (pairFields.right _ _))
  have rest := ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))
  have mid := ((unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _))
  have id0 := ((unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _))
  have i1 := ((unaryComp .rightCode _ ys id0).eqTrans (pairFields.right _ _))
  have i2 := ((unaryComp .rightCode _ ys i1).eqTrans (pairFields.right _ _))
  have i3 := ((unaryComp .rightCode _ ys i2).eqTrans (pairFields.right _ _))
  have info := ((unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _))
  have entry := ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
  have body := ((unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _))
  have lists := ((unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _))
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := values N p s log stack k w u ctx xs ann refs) (.equation (.comp _ fields ys)) ?_
  exact (consEq ((unaryComp .leftCode _ ys cfg).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .leftCode _ ys c1).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .leftCode _ ys c2).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .leftCode _ ys c3).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .rightCode _ ys c3).eqTrans (pairFields.right _ _))
      (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .rightCode _ ys i3).eqTrans (pairFields.right _ _))
      (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .leftCode _ ys lists).eqTrans (pairFields.left _ _))
      (consEq ((unaryComp .rightCode _ ys lists).eqTrans (pairFields.right _ _))
      (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))))))))

def encode (orig j v pc l : Term n) (h : Proof Δ (condition N p s log stack k w u ctx xs ann refs)) :
    Proof Δ (Entries.valid inspect (config N p s log stack) (Mixed.item k orig j v pc l w u ctx xs ann refs)) := by
  rw [← inst] at h
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (Entries.valid inspect (config N p s log stack)
    (Mixed.item k orig j v pc l w u ctx xs ann refs))) : Proof Δ (condition N p s log stack k w u ctx xs ann refs) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)
end Pages
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
