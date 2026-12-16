import TimeTravelZF.TripAgreementRenameMatrixSource

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Reverse
def premise (f r g t u v : Term n) :=
  Formula.conj (Internal.lower r f) (.conj (Internal.lower (fst u) r)
    (.conj (Internal.lower t g) (.conj (Internal.lower (fst v) t)
    (.conj (.eq (Rename.depth u r) (Rename.depth v t))
    (.conj (.eq (board u) (board v)) (.conj (.eq (saved u) (caller v))
    (.conj (.eq (caller u) (saved v)) (ObjectWalk.check f r g t u))))))))

def claim (f r g t u v : Term n) :=
  Formula.imp (premise f r g t u v) (ObjectWalk.check g t f r v)
def schema : Formula 6 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (f r g t u v : Term n) : Fin 6 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases u (Fin.cases v Fin.elim0)))))

theorem inst (f r g t u v : Term n) :
    schema.subst (vals f r g t u v) = claim f r g t u v := by
  simp only [schema,claim,vals,premise,ObjectWalk.check,addr,pair,Internal.lower,board,saved,caller,
    Rename.depth,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 6 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L i)) (.cons (R (L i)) (.cons (L (R i)) (.cons (R (R i))
    (.cons (L e) (.cons (R e) .nil)))))
def test : Program 2 := .comp (Test.code schema) fields
def below (u v i : Term n) := Inputs.passes test i (pair u v)
def testEq (f r g t u v : Term n) :
    Proof Δ (.eq (.binary test (addr f r g t) (pair u v))
      (.app (Test.code schema) (vals f r g t u v))) := by
  let ys : Fin 2 → Term n := Fin.cases (addr f r g t) (Fin.cases (pair u v) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (addr f r g t)) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 1) ys) (pair u v)) := .equation (.proj 1 ys)
  have L := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have rest := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals f r g t u v) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys L).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys L).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (Annotation.consEq rest (fun i => Fin.elim0 i))))))

def earlier (ih : Proof Δ (below u v i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (addr f r g t))))
    (ok : Proof Δ (premise f r g t u v)) : Proof Δ (ObjectWalk.check g t f r v) := by
  have e := (Test.correct _ free).take ((testEq f r g t u v).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim e ok
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
