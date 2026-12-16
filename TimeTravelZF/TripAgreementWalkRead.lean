import TimeTravelZF.TripAgreementWalk

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def equation (f r g t u : Term n) :
    Proof Δ (.eq (.binary (paramCourse step) (addr f r g t) u)
      (.app (Test.code schema) (values f r g t (table f r g t u) u))) := by
  let ys := input (addr f r g t) (table f r g t u) u
  have data : Proof Δ (.eq (.app (.proj 0) ys) (addr f r g t)) := .equation (.proj 0 ys)
  have L := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have R := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine (courseEquation step _ _).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := values f r g t (table f r g t u) u) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys L).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys L).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys R).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys R).eqTrans (pairFields.right _ _))
    (Annotation.consEq (.equation (.proj 1 ys)) (Annotation.consEq (.equation (.proj 2 ys))
      (fun i => Fin.elim0 i))))))

def expose (h : Proof Δ (check f r g t u)) :
    Proof Δ (localTest f r g t (table f r g t u) u) := by
  rw [← instantiate]
  exact (Test.correct _ free).take ((equation _ _ _ _ _).symmEq.eqTrans h)

def pack (h : Proof Δ (localTest f r g t (table f r g t u) u)) :
    Proof Δ (check f r g t u) := by
  rw [← instantiate] at h
  exact (equation _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def read (f r g t u i : Term n) :=
  Formula.eq (.ternary .readTable (addr f r g t) (table f r g t u) i) .one

def resolve (lt : Proof Δ (Internal.lower (addr f r g t) (.unary .succ (addr a b c d))))
    (h : Proof Δ (read f r g t u (addr a b c d))) : Proof Δ (check a b c d u) :=
  (paramRead step u lt).symmEq.eqTrans h

def insert (lt : Proof Δ (Internal.lower (addr f r g t) (.unary .succ (addr a b c d))))
    (h : Proof Δ (check a b c d u)) : Proof Δ (read f r g t u (addr a b c d)) :=
  (paramRead step u lt).eqTrans h

def children (h : Proof Δ (check f r g t u)) :
    Proof Δ (branches f g r t (table f r g t u)) :=
  .conjRight (.conjRight (.conjRight (expose h)))
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
