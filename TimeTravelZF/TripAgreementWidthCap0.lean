import TimeTravelZF.TripAgreementWidthPrograms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan
namespace Capped
open ObjectWalk Occurrence Inputs


/-- A variant of the diagonal induction with the extra bound r ≤ fst u.
Closing a binder uses this bound because depth uses truncated subtraction. -/
def claim (f r u w : Term n) :=
  Formula.imp (.conj (Internal.lower r f) (Internal.lower (fst u) r)) (.imp (ObjectWalk.check f r f r u)
    (ObjectWalk.check f r f r w))

def schema : Formula 4 := claim (.var 0) (.var 1) (.var 2) (.var 3)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (f r u w : Term n) : Fin 4 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases u (Fin.cases w Fin.elim0)))

theorem inst (f r u w : Term n) :
    schema.subst (vals f r u w) = claim f r u w := by
  simp only [schema,claim,vals,ObjectWalk.check,addr,pair,fst,Term.subst_unary,Internal.lower,
    Formula.subst,Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 4 :=
  .cons (leftCode.apply₁ (.proj 0)) (.cons (rightCode.apply₁ (.proj 0))
    (.cons (leftCode.apply₁ (.proj 1)) (.cons (rightCode.apply₁ (.proj 1)) .nil)))
def test : Program 2 := .comp (Test.code schema) fields
def below (u w i : Term n) := Inputs.passes test i (pair u w)

def testEq (f r u w : Term n) :
    Proof Δ (.eq (.binary test (pair f r) (pair u w))
      (.app (Test.code schema) (vals f r u w))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair f r) (Fin.cases (pair u w) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f r)) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (pair u w)) := .equation (.proj 1 ys)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals f r u w) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))

def earlier (ih : Proof Δ (below u w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (pair f r))))
    (L : Proof Δ (Internal.lower r f)) (cap : Proof Δ (Internal.lower (fst u) r)) (A : Proof Δ (ObjectWalk.check f r f r u)) :
    Proof Δ (ObjectWalk.check f r f r w) := by
  have e := (Test.correct _ free).take ((testEq f r u w).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim (.impElim e (.conjIntro L cap)) A
end Capped
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
