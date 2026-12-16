import TimeTravelZF.TripAgreementPassReplay

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
/-- Two walks over the same syntax supply the two premises of a local
rule. Their addresses agree at every recursive call. -/
def claim (f r g t u v w : Term n) :=
  Formula.imp (Internal.lower r f) (.imp (Internal.lower t g)
    (.imp (ObjectWalk.check f r g t u) (.imp (ObjectWalk.check f r g t v)
      (ObjectWalk.check f r g t w))))

def schema : Formula 7 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.imp | exact .eq _ _

def vals (f r g t u v w : Term n) : Fin 7 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases u (Fin.cases v (Fin.cases w Fin.elim0))))))

theorem inst (f r g t u v w : Term n) :
    schema.subst (vals f r g t u v w) = claim f r g t u v w := by
  simp only [schema,claim,vals,ObjectWalk.check,addr,pair,Internal.lower,
    Formula.subst,Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 7 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L i)) (.cons (R (L i)) (.cons (L (R i)) (.cons (R (R i))
    (.cons (L e) (.cons (L (R e)) (.cons (R (R e)) .nil))))))
def test : Program 2 := .comp (Test.code schema) fields
def below (u v w i : Term n) := Inputs.passes test i (pair u (pair v w))
def testEq (f r g t u v w : Term n) :
    Proof Δ (.eq (.binary test (addr f r g t) (pair u (pair v w)))
      (.app (Test.code schema) (vals f r g t u v w))) := by
  let ys : Fin 2 → Term n := Fin.cases (addr f r g t) (Fin.cases (pair u (pair v w)) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (addr f r g t)) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (pair u (pair v w))) := .equation (.proj 1 ys)
  have L := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have rest := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals f r g t u v w) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys L).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys L).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))


def earlier (ih : Proof Δ (below u v w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (addr f r g t))))
    (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t g))
    (A : Proof Δ (ObjectWalk.check f r g t u)) (B : Proof Δ (ObjectWalk.check f r g t v)) :
    Proof Δ (ObjectWalk.check f r g t w) := by
  have e := (Test.correct _ free).take ((testEq f r g t u v w).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim (.impElim (.impElim (.impElim e L) R) A) B
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
