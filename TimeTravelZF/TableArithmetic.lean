import TimeTravelZF.TableWalk

/-! To recover an earlier entry we need the exact difference between
the current index and the successor of its parent. Prove the arithmetic
identities by quantifier-free induction in the object calculus. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def zeroAdd (x : Term n) : Proof Δ (.eq (.binary .add .zero x) x) := by
  let l : Term (n+1) := (.binary .add .zero (.var 0))
  let r : Term (n+1) := (.var 0)
  have h : Proof Δ ((Formula.eq l r).instantiate x) := by
    refine eqInd l r x ?_ ?_
    · simp only [l, r, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero]
      exact addZero _
    · simp only [l, r, atSuccessor, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero]
      exact (addSucc _ _).eqTrans (mapOne .succ assumeEq)
  simpa only [l, r, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero] using h

def succAdd (x y : Term n) : Proof Δ (.eq (.binary .add (.unary .succ x) y) (.unary .succ (.binary .add x y))) := by
  let l : Term (n+1) := (.binary .add (.unary .succ (rise x)) (.var 0))
  let r : Term (n+1) := (.unary .succ (.binary .add (rise x) (.var 0)))
  have h : Proof Δ ((Formula.eq l r).instantiate y) := by
    refine eqInd l r y ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (addZero _).eqTrans (mapOne .succ (addZero _)).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (addSucc _ _).eqTrans ((mapOne .succ assumeEq).eqTrans
        (mapOne .succ (addSucc _ _)).symmEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero] using h

def addComm (x y : Term n) : Proof Δ (.eq (.binary .add x y) (.binary .add y x)) := by
  let l : Term (n+1) := (.binary .add (rise x) (.var 0))
  let r : Term (n+1) := (.binary .add (.var 0) (rise x))
  have h : Proof Δ ((Formula.eq l r).instantiate y) := by
    refine eqInd l r y ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (addZero _).eqTrans (zeroAdd _).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (addSucc _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (succAdd _ _).symmEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero] using h

def addAssoc (x y z : Term n) : Proof Δ (.eq (.binary .add (.binary .add x y) z) (.binary .add x (.binary .add y z))) := by
  let l : Term (n+1) := (.binary .add (.binary .add (rise x) (rise y)) (.var 0))
  let r : Term (n+1) := (.binary .add (rise x) (.binary .add (rise y) (.var 0)))
  have h : Proof Δ ((Formula.eq l r).instantiate z) := by
    refine eqInd l r z ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (addZero _).eqTrans (mapTwo .add (.refl _) (addZero _)).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (addSucc _ _).eqTrans ((mapOne .succ assumeEq).eqTrans
        ((mapTwo .add (.refl _) (addSucc _ _)).eqTrans (addSucc _ _)).symmEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero] using h

def subBoth (x y : Term n) : Proof Δ (.eq (.binary .sub (.unary .succ x) (.unary .succ y)) (.binary .sub x y)) := by
  let l : Term (n+1) := (.binary .sub (.unary .succ (rise x)) (.unary .succ (.var 0)))
  let r : Term (n+1) := (.binary .sub (rise x) (.var 0))
  have h : Proof Δ ((Formula.eq l r).instantiate y) := by
    refine eqInd l r y ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (subSucc _ _).eqTrans ((mapOne .pred (subZero _)).eqTrans
        ((predSucc _).eqTrans (subZero _).symmEq))
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (subSucc _ _).eqTrans ((mapOne .pred assumeEq).eqTrans (subSucc _ _).symmEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero] using h

def cancelAdd (x y : Term n) : Proof Δ (.eq (.binary .sub (.binary .add x y) y) x) := by
  let l : Term (n+1) := (.binary .sub (.binary .add (rise x) (.var 0)) (.var 0))
  let r : Term (n+1) := (rise x)
  have h : Proof Δ ((Formula.eq l r).instantiate y) := by
    refine eqInd l r y ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (subZero _).eqTrans (addZero _)
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (mapTwo .sub (addSucc _ _) (.refl _)).eqTrans
        ((subBoth _ _).eqTrans assumeEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero] using h

def selectAdd (x y z t : Term n) : Proof Δ (.eq (.ternary .ifZero t (.binary .add x z) (.binary .add y z)) (.binary .add (.ternary .ifZero t x y) z)) := by
  let l : Term (n+1) := (.ternary .ifZero (.var 0) (.binary .add (rise x) (rise z)) (.binary .add (rise y) (rise z)))
  let r : Term (n+1) := (.binary .add (.ternary .ifZero (.var 0) (rise x) (rise y)) (rise z))
  have h : Proof Δ ((Formula.eq l r).instantiate t) := by
    refine eqInd l r t ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_ternary, Term.subst, Fin.cases_zero]
      exact (zeroBranch _ _).eqTrans (mapTwo .add (zeroBranch _ _) (.refl _)).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst_ternary, Term.subst, Fin.cases_zero]
      exact (succBranch _ _ _).eqTrans (mapTwo .add (succBranch _ _ _) (.refl _)).symmEq
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_ternary, Term.subst, Fin.cases_zero] using h

end TimeTravelZF.Aux.Replay.Numeric.Internal
