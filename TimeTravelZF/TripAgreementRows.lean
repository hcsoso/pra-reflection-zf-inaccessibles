import TimeTravelZF.TripAgreementBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows
open Inputs

def positions (s u a v : Term n) := pair s (pair u (pair a v))
def values (s u a v i x y : Term n) : Fin 7 → Term n :=
  Fin.cases s (Fin.cases u (Fin.cases a (Fin.cases v (Fin.cases i (Fin.cases x (Fin.cases y Fin.elim0))))))

def relation (before : Bool) (s u a v i x y : Term n) :=
  if before then linked s u a v i x y else agrees s x y

def schema (before : Bool) : Formula 7 :=
  relation before (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

theorem free (before : Bool) : QuantifierFree (schema before) := by
  cases before <;> repeat' first | apply QuantifierFree.conj | exact .eq _ _

theorem subst (before : Bool) (s u a v i x y : Term n) :
    (schema before).subst (values s u a v i x y) = relation before s u a v i x y := by
  cases before <;>
    simp only [schema,values,relation,Bool.false_eq_true,ite_false,ite_true,linked,agrees,Travel.slot,
      validAt,Internal.lower,image,Env.get,history,width,count,size,dots,same,graph,pair,fst,snd,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,Fin.cases_zero] <;> rfl

def selectors : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let d : Program 2 := .proj 0
  let p : Program 2 := .proj 1
  .cons (L p) (.cons (L (R p)) (.cons (L (R (R p))) (.cons (R (R (R p)))
    (.cons (L d) (.cons (L (R d)) (.cons (R (R d)) .nil))))))

def test (before : Bool) : Program 2 := .comp (Test.code (schema before)) selectors

def equation (before : Bool) (s u a v i x y : Term n) :
    Proof Δ (.eq (.binary (test before) (pair i (pair x y)) (positions s u a v))
      (.app (Test.code (schema before)) (values s u a v i x y))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i (pair x y)) (Fin.cases (positions s u a v) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i (pair x y))) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (positions s u a v)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  have last := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema before)) (xs := argumentTerms ys selectors)
    (ys := values s u a v i x y) (.equation (.comp _ selectors ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys last).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys last).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))
      (fun j => Fin.elim0 j)))))))

variable {before : Bool}
def encode (h : Proof Δ (relation before s u a v i x y)) :
    Proof Δ (row (test before) (positions s u a v) i x y) := by
  rw [← subst] at h
  exact (equation _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free _)).give h)

def decode (h : Proof Δ (row (test before) (positions s u a v) i x y)) :
    Proof Δ (relation before s u a v i x y) := by
  rw [← subst]
  exact (Test.correct _ (free _)).take ((equation _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def pending (s u a v g x y : Term n) := aligned (test true) (positions s u a v) g x y
def done (s g x y : Term n) := aligned (test false) (positions s .zero .zero .zero) g x y

end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
