import TimeTravelZF.TripAgreementTripleSlot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Triple
variable {E : Formula n}

def key (f r g t h p : Term n) := pair (addr f r g t) (pair h p)
def params (u v a b w : Term n) := pair u (pair v (pair a (pair b w)))
def premise (f r g t h p u v a b : Term n) :=
  Formula.conj (Internal.lower r f) (.conj (Internal.lower (fst u) r)
    (.conj (Internal.lower t g) (.conj (Internal.lower p h) (.conj (Internal.lower (fst v) p)
    (.conj (.eq (Rename.depth u r) (Rename.depth v p))
    (.conj (ObjectWalk.check f r g t u) (.conj (ObjectWalk.check h p g t v)
    (.conj (ObjectWalk.check f r g t a) (ObjectWalk.check h p g t b)))))))))

def claim (f r g t h p u v a b w : Term n) :=
  Formula.imp (premise f r g t h p u v a b) (ObjectWalk.check f r h p w)
def schema : Formula 11 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (f r g t h p u v a b w : Term n) : Fin 11 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases h (Fin.cases p (Fin.cases u (Fin.cases v (Fin.cases a (Fin.cases b (Fin.cases w (Fin.elim0)))))))))))

theorem inst (f r g t h p u v a b w : Term n) :
    schema.subst (vals f r g t h p u v a b w) = claim f r g t h p u v a b w := by
  simp only [schema,claim,vals,premise,ObjectWalk.check,addr,pair,Internal.lower,
    Rename.depth,fst,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 11 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L (L i))) (.cons (R (L (L i))) (.cons (L (R (L i))) (.cons (R (R (L i))) (.cons (L (R i)) (.cons (R (R i)) (.cons (L e) (.cons (L (R e)) (.cons (L (R (R e))) (.cons (L (R (R (R e)))) (.cons (R (R (R (R e)))) (.nil)))))))))))
def test : Program 2 := .comp (Test.code schema) fields
def below (u v a b w i : Term n) := Inputs.passes test i (params u v a b w)

def testEq (f r g t h p u v a b w : Term n) :
    Proof Δ (.eq (.binary test (key f r g t h p) (params u v a b w))
      (.app (Test.code schema) (vals f r g t h p u v a b w))) := by
  let ys : Fin 2 → Term n := Fin.cases (key f r g t h p) (Fin.cases (params u v a b w) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (key f r g t h p)) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (params u v a b w)) := .equation (.proj 1 ys)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals f r g t h p u v a b w) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys ((unaryComp .leftCode _ ys ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))).eqTrans (pairFields.left _ _))).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys ((unaryComp .leftCode _ ys ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))).eqTrans (pairFields.left _ _))).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i)))))))))))

def earlier (ih : Proof Δ (below u v a b w i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (key f r g t h p))))
    (args : Proof Δ (premise f r g t h p u v a b)) :
    Proof Δ (ObjectWalk.check f r h p w) := by
  have e := (Test.correct _ free).take ((testEq f r g t h p u v a b w).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim e args
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
