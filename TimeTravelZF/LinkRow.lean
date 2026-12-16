import TimeTravelZF.LinkShape

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

/-- A reference contains the index, source formula, source context,
saved annotations and their own references. The latter may only refer
to strictly earlier rows. -/
def ref (k orig ctx ann kids : Term n) := pair k (pair orig (pair ctx (pair ann kids)))
def number (r : Term n) := fst r
def sourceF (r : Term n) := fst (snd r)
def context (r : Term n) := fst (snd (snd r))
def notes (r : Term n) := fst (snd (snd (snd r)))
def children (r : Term n) := snd (snd (snd (snd r)))

def site (j v pc l w : Term n) := pair j (pair v (pair pc (pair l w)))
def fixedPart (t : Term n) :=
  site (origin t) (Annotation.pivot t) (counter t) (Annotation.left t) (Annotation.frame t)

def record (k orig id e kids : Term n) := pair k (pair orig (pair id (pair e kids)))
def target (t r : Term n) :=
  record (number r) (sourceF r) (fixedPart t)
    (Ledger.entry (Annotation.page t) (context r) (Annotation.deps t) (notes r)) (children r)

def pointsTo (log k f t r : Term n) :=
  Formula.conj (Internal.lower k (.unary .succ (number r)))
    (.conj (Travel.slot log (number r) (target t r)) (compatible f (sourceF r)))

def rule (log k f t r : Term n) :=
  Formula.imp (.eq (hd f) (.numeral 8)) (pointsTo log k (tl f) t r)

def schema : Formula 5 := rule (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem free : QuantifierFree schema :=
  .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

def values (log k f t r : Term n) : Fin 5 → Term n :=
  Fin.cases log (Fin.cases k (Fin.cases f (Fin.cases t (Fin.cases r Fin.elim0))))

theorem inst (log k f t r : Term n) :
    schema.subst (values log k f t r) = rule log k f t r := by
  simp only [schema,values,rule,pointsTo,number,sourceF,context,notes,children,site,fixedPart,
    record,target,Ledger.entry,Annotation.page,Annotation.deps,Annotation.frame,Annotation.left,
    Annotation.pivot,counter,origin,compatible,shape,Denials.rank,Travel.slot,Internal.lower,hd,tl,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.numeral,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 5 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let base : Program 2 := .proj 1
  .cons (L base) (.cons (R base) (.cons (L data) (.cons (L (R data)) (.cons (R (R data)) .nil))))

def test : Program 2 := .comp (Test.code schema) fields

def testEq (log k f t r : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair t r)) (pair log k))
      (.app (Test.code schema) (values log k f t r))) := by
  let ys := args (pair log k) f t r
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair t r))) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (pair log k)) := .equation (.proj 1 ys)
  have info := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := values log k f t r) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys base).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys base).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))

def encode (h : Proof Δ (rule log k f t r)) :
    Proof Δ (row test (pair log k) f t r) := by
  rw [← inst] at h
  exact (testEq _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (row test (pair log k) f t r)) : Proof Δ (rule log k f t r) := by
  rw [← inst]
  exact (Test.correct _ free).take ((testEq _ _ _ _ _).symmEq.eqTrans h)

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
