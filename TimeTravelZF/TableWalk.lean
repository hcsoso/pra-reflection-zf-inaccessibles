import TimeTravelZF.OpenArithmetic

/-! Walking back k entries from a table of length i returns the table
of length i minus k. At the empty table the left projection stays zero,
so no bound on the walk is needed. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def searchStep : Program 3 :=
  let v := succ.apply₁ (.proj 0 : Program 3)
  ifZero.apply₃ (sub.apply₂ (mul.apply₂ v v) (.proj 2)) v (.proj 1)

def rootZero : Proof Δ (.eq (.unary .rootCode .zero) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  exact (binaryComp (.recNat (.zero 1) searchStep) (.proj 0) (.proj 0) xs
    (.equation (.proj 0 xs)) (.equation (.proj 0 xs))).eqTrans (nilBase _ _)

def leftZero : Proof Δ (.eq (.unary .leftCode .zero) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  let off := sub.apply₂ (.proj 0) (mul.apply₂ rootCode rootCode)
  refine takeZero (sub.apply₂ rootCode off) rootCode off xs ?_ rootZero
  exact (binaryComp .sub rootCode off xs rootZero (.refl _)).eqTrans (zeroSub _)

def tailP := leftCode.apply₁ pred
def headP := rightCode.apply₁ pred

def tailZero : Proof Δ (.eq (.unary tailP .zero) .zero) :=
  (unaryComp .leftCode .pred (Fin.cases .zero Fin.elim0) predZero).eqTrans leftZero

def nodeEq (x y : Term n) :
    Proof Δ (.eq (.binary .nodeCode x y) (.unary .succ (.binary .pairCode x y))) :=
  unaryComp .succ .pairCode (Fin.cases x (Fin.cases y Fin.elim0)) (.refl _)

def fieldEq (f : Program 1) (x y : Term n) :
    Proof Δ (.eq (.unary (f.apply₁ pred) (.binary .nodeCode x y))
      (.unary f (.binary .pairCode x y))) := by
  let xs : Fin 1 → Term n := Fin.cases (.binary .nodeCode x y) Fin.elim0
  exact unaryComp f .pred xs ((mapOne .pred (nodeEq x y)).eqTrans (predSucc _))

def tableSucc (f : Program 3) (i p : Term n) :
    Proof Δ (.eq (.binary (paramTable f) (.unary .succ i) p)
      (.binary .nodeCode (.binary (paramTable f) i p) (.binary (paramCourse f) i p))) := by
  let xs : Fin 3 → Term n :=
    Fin.cases i (Fin.cases (.binary (paramTable f) i p) (Fin.cases p Fin.elim0))
  exact (recStep i p (.zero 1) (nodeCode.apply₂ (.proj 1) f)).eqTrans
    (binaryComp .nodeCode (.proj 1) f xs (.equation (.proj 1 xs)) (courseEquation f i p).symmEq)

def tableZero (f : Program 3) (p : Term n) :
    Proof Δ (.eq (.binary (paramTable f) .zero p) .zero) :=
  nilBase p (nodeCode.apply₂ (.proj 1) f)

structure Fields where
  left : ∀ {m : Nat} {Γ : List (Formula m)} (x y : Term m),
    Proof Γ (.eq (.unary .leftCode (.binary .pairCode x y)) x)
  right : ∀ {m : Nat} {Γ : List (Formula m)} (x y : Term m),
    Proof Γ (.eq (.unary .rightCode (.binary .pairCode x y)) y)

namespace Fields
variable (c : Fields)
include c

def tailNode (x y : Term n) : Proof Δ (.eq (.unary tailP (.binary .nodeCode x y)) x) :=
  (fieldEq .leftCode x y).eqTrans (c.left x y)

def headNode (x y : Term n) : Proof Δ (.eq (.unary headP (.binary .nodeCode x y)) y) :=
  (fieldEq .rightCode x y).eqTrans (c.right x y)

def tailTable (f : Program 3) (i p : Term n) :
    Proof Δ (.eq (.unary tailP (.binary (paramTable f) i p))
      (.binary (paramTable f) (.unary .pred i) p)) := by
  let t := paramTable f
  let a : Term (n+1) := .unary tailP (.binary t (.var 0) (rise p))
  let b : Term (n+1) := .binary t (.unary .pred (.var 0)) (rise p)
  have h : Proof Δ ((Formula.eq a b).instantiate i) := by
    refine eqInd a b i ?_ ?_
    · simp only [a, b, Formula.instantiate, Formula.subst, Term.subst_unary, Term.subst_binary,
        dropRise, Term.subst, Fin.cases_zero]
      exact (mapOne tailP (tableZero f p)).eqTrans (tailZero.eqTrans
        ((mapTwo t predZero (.refl p)).eqTrans (tableZero f p)).symmEq)
    · simp only [a, b, atSuccessor, Formula.subst, Term.subst_unary, Term.subst_binary,
        stepRise, Term.subst, Fin.cases_zero]
      exact (mapOne tailP (tableSucc f _ _)).eqTrans ((c.tailNode _ _).eqTrans
        (mapTwo t (predSucc _) (.refl _)).symmEq)
  simpa only [a, b, Formula.instantiate, Formula.subst, Term.subst_unary, Term.subst_binary,
    dropRise, Term.subst, Fin.cases_zero] using h

def backTable (f : Program 3) (i k p : Term n) :
    Proof Δ (.eq (.binary (walk tailP) k (.binary (paramTable f) i p))
      (.binary (paramTable f) (.binary .sub i k) p)) := by
  let t := paramTable f
  let a : Term (n+1) := .binary (walk tailP) (.var 0) (.binary t (rise i) (rise p))
  let b : Term (n+1) := .binary t (.binary .sub (rise i) (.var 0)) (rise p)
  have h : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a, b, Formula.instantiate, Formula.subst, Term.subst_binary, dropRise,
        Term.subst, Fin.cases_zero]
      exact (walkZero tailP _).eqTrans (mapTwo t (subZero i) (.refl p)).symmEq
    · simp only [atSuccessor, Formula.subst, a, b, Term.subst_binary, stepRise,
        Term.subst, Fin.cases_zero]
      exact (walkSucc tailP _ _).eqTrans ((mapOne tailP assumeEq).eqTrans
        ((c.tailTable f _ _).eqTrans (mapTwo t (subSucc _ _) (.refl _)).symmEq))
  simpa only [a, b, Formula.instantiate, Formula.subst, Term.subst_binary, dropRise,
    Term.subst, Fin.cases_zero] using h

end Fields
end TimeTravelZF.Aux.Replay.Numeric.Internal
