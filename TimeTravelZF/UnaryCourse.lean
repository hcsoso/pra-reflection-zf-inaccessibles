import TimeTravelZF.StackRoot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Unary

def liftStep (f : Program 2) : Program 3 := f.apply₂ (.proj 0) (.proj 1)

def liftEq (f : Program 2) (x y : Term n) : Proof Δ (.eq
    (.ternary (liftStep f) x y .zero) (.binary f x y)) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases y (Fin.cases .zero Fin.elim0))
  exact binaryComp f (.proj 0) (.proj 1) xs (.equation (.proj 0 xs)) (.equation (.proj 1 xs))

def courseEq (f : Program 2) (x : Term n) :
    Proof Δ (.eq (.unary (course f) x) (.binary f x (.unary (table f) x))) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact binaryComp f (.proj 0) (table f) xs (.equation (.proj 0 xs)) (.refl _)

def tableNext (f : Program 2) (i : Term n) : Proof Δ (.eq (.unary (table f) (.unary .succ i))
    (.binary .nodeCode (.unary (table f) i) (.unary (course f) i))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
  exact Proof.eqTrans (.equation (.recSucc (.zero 0) (nodeCode.apply₂ (.proj 1) f) Fin.elim0 i))
    (binaryComp .nodeCode (.proj 1) f xs (.equation (.proj 1 xs)) (courseEq f i).symmEq)

def courseFromTable (f : Program 2) (i : Term n)
    (e : Proof Δ (.eq (.unary (table f) i) (.binary (paramTable (liftStep f)) i .zero))) :
    Proof Δ (.eq (.unary (course f) i) (.binary (paramCourse (liftStep f)) i .zero)) :=
  (courseEq f i).eqTrans ((mapTwo f (.refl i) e).eqTrans ((liftEq f i _).symmEq.eqTrans
    (courseEquation _ _ _).symmEq))

def tableLift (f : Program 2) (x : Term n) :
    Proof Δ (.eq (.unary (table f) x) (.binary (paramTable (liftStep f)) x .zero)) := by
  let a := Term.unary (table f) (.var 0 : Term (n+1))
  let b := Term.binary (paramTable (liftStep f)) (.var 0 : Term (n+1)) .zero
  have h : Proof Δ ((Formula.eq a b).instantiate x) := by
    refine eqInd a b x ?_ ?_
    · simp only [a,b,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      exact Proof.eqTrans (.equation (.recZero (.zero 0) (nodeCode.apply₂ (.proj 1) f) Fin.elim0))
        (tableZero _ _).symmEq
    · simp only [a,b,atSuccessor,Formula.subst,Term.subst_unary,Term.subst_binary,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      exact (tableNext _ _).eqTrans ((mapTwo .nodeCode assumeEq (courseFromTable f _ assumeEq)).eqTrans
        (tableSucc _ _ _).symmEq)
  simpa only [a,b,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst,Fin.cases_zero] using h

def readBody (f : Program 2) (x y : Term n) :
    let i := Term.binary .nodeCode x y
    Proof Δ (.eq (.ternary .readTable i (.unary (table f) i) y) (.unary (course f) y)) :=
  (mapThree .readTable (.refl _) (tableLift f _) (.refl _)).eqTrans
    ((readTail _ _ _ _).eqTrans (courseFromTable f _ (tableLift f _)).symmEq)

end Unary

end TimeTravelZF.Aux.Replay.Numeric.Internal
