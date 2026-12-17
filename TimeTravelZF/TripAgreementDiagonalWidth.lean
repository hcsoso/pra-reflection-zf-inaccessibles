import TimeTravelZF.TripAgreementDiagonalInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace DiagonalRead

def mark : Program 1 := nodeCode.apply₂ (constNat 1 1) (.proj 0)
def ones (d : Term n) := Term.binary (walk mark) d .zero

def onesNext (d : Term n) : Proof Δ (.eq (ones (.unary .succ d)) (push .one (ones d))) := by
  let ys : Fin 1 → Term n := Fin.cases (ones d) Fin.elim0
  exact (walkSucc mark d .zero).eqTrans (binaryComp .nodeCode _ _ ys
    (numeralEquation ys 1) (.equation (.proj 0 ys)))

def lengthLaw : Law where
  claim x _ _ := .eq (Joint.mask x) (ones (size x))
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Joint.mask,mapped,ones,size,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero]

def lengthRules : lengthLaw.Rules where
  nil := by
    intro m Γ _ _
    exact (mappedNil (.proj 1) .one).eqTrans
      ((mapTwo (walk mark) sizeNil (.refl .zero)).eqTrans (walkZero mark .zero)).symmEq
  cons := by
    intro m Γ a x _ _ ih
    exact (Joint.maskPush a x).eqTrans ((mapTwo .nodeCode (.refl _) ih).eqTrans
      ((mapTwo (walk mark) (sizeCons a x) (.refl .zero)).eqTrans (onesNext _)).symmEq)

def canonical (x : Term n) : Proof Δ (.eq (Joint.mask x) (ones (size x))) :=
  lengthLaw.prove lengthRules x .zero .zero

/-- A binary primitive recursive test, independent of the board and all
actual object values. It runs the ordinary walk on a list of d marks. -/
def fits (d f : Term n) := ObjectWalk.compare f f Joint.probe (ones d) (ones d)
def widthFormula : Formula 2 := fits (.var 0) (.var 1)
def widthTest := Test.code widthFormula
def accepts (d f : Term n) := Formula.eq (.binary widthTest d f) .one

theorem substitute (d f : Term n) :
    widthFormula.subst (Fin.cases d (Fin.cases f Fin.elim0)) = fits d f := by
  simp only [widthFormula,fits,ObjectWalk.compare,ObjectWalk.check,addr,world,Joint.probe,
    Joint.dots2,Joint.edges,ones,pair,push,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def read (ok : Proof Δ (accepts d f)) : Proof Δ (fits d f) := by
  rw [← substitute]
  exact (Test.correct _ (A := widthFormula) (.eq _ _)).take ok

def write (ok : Proof Δ (fits d f)) : Proof Δ (accepts d f) := by
  rw [← substitute] at ok
  exact (Test.correct _ (A := widthFormula) (.eq _ _)).give ok

def certify (guard : Proof Δ (Joint.inScope f f x x)) : Proof Δ (accepts (size x) f) :=
  write (Pass.bindings (canonical x).symmEq (canonical x).symmEq guard)

def useWidth (rows : Proof Δ (Rows.done s x x x)) (ok : Proof Δ (accepts (size x) f)) :
    Proof Δ (Joint.valid f f s x x) :=
  recover rows (Pass.bindings (canonical x) (canonical x) (read ok))
end DiagonalRead
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
