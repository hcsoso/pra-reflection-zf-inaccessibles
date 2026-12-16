import TimeTravelZF.ReplayNode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def mulLoop : Program 2 := .recNat (.zero 1) (add.apply₂ (.proj 1) (.proj 2))

def mulOpen (x y : Term n) :
    Proof Δ (.eq (.binary .mul x y) (.binary mulLoop y x)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  exact binaryComp mulLoop (.proj 1) (.proj 0) xs (.equation (.proj 1 xs)) (.equation (.proj 0 xs))

def mulZero (x : Term n) : Proof Δ (.eq (.binary .mul x .zero) .zero) :=
  (mulOpen x .zero).eqTrans (nilBase x _)

def mulSucc (x y : Term n) : Proof Δ (.eq (.binary .mul x (.unary .succ y))
    (.binary .add (.binary .mul x y) x)) := by
  let xs : Fin 3 → Term n := Fin.cases y (Fin.cases (.binary mulLoop y x) (Fin.cases x Fin.elim0))
  exact (mulOpen x _).eqTrans ((recStep y x (.zero 1) (add.apply₂ (.proj 1) (.proj 2))).eqTrans
    (binaryComp .add (.proj 1) (.proj 2) xs
      (Proof.eqTrans (.equation (.proj 1 xs)) (mulOpen x y).symmEq) (.equation (.proj 2 xs))))

def swapLast (x y z : Term n) :
    Proof Δ (.eq (.binary .add (.binary .add x y) z) (.binary .add (.binary .add x z) y)) :=
  (addAssoc x y z).eqTrans ((mapTwo .add (.refl _) (addComm y z)).eqTrans
    (addAssoc x z y).symmEq)

def succMul (x y : Term n) : Proof Δ (.eq (.binary .mul (.unary .succ x) y) (.binary .add (.binary .mul x y) y)) := by
  let l : Term (n+1) := (.binary .mul (.unary .succ (rise x)) (.var 0))
  let r : Term (n+1) := (.binary .add (.binary .mul (rise x) (.var 0)) (.var 0))
  have h : Proof Δ ((Formula.eq l r).instantiate y) := by
    refine eqInd l r y ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (mulZero _).eqTrans ((addZero _).eqTrans (mulZero _)).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      let i : Term (n+1) := .var 0
      let a := rise x
      exact (mulSucc _ _).eqTrans ((mapTwo .add assumeEq (.refl _)).eqTrans
        ((addSucc _ _).eqTrans ((mapOne .succ (swapLast (.binary .mul a i) i a)).eqTrans
        ((mapTwo .add (mulSucc a i) (.refl (.unary .succ i))).eqTrans (addSucc _ _)).symmEq)))
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero] using h

def zeroMul (x : Term n) : Proof Δ (.eq (.binary .mul .zero x) .zero) := by
  let l : Term (n+1) := (.binary .mul .zero (.var 0))
  let r : Term (n+1) := .zero
  have h : Proof Δ ((Formula.eq l r).instantiate x) := by
    refine eqInd l r x ?_ ?_
    · simp only [l, r, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero]
      exact mulZero _
    · simp only [l, r, atSuccessor, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero]
      exact (mulSucc _ _).eqTrans ((addZero _).eqTrans assumeEq)
  simpa only [l, r, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero] using h

def mulComm (x y : Term n) : Proof Δ (.eq (.binary .mul x y) (.binary .mul y x)) := by
  let l : Term (n+1) := (.binary .mul (rise x) (.var 0))
  let r : Term (n+1) := (.binary .mul (.var 0) (rise x))
  have h : Proof Δ ((Formula.eq l r).instantiate y) := by
    refine eqInd l r y ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (mulZero _).eqTrans (zeroMul _).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (mulSucc _ _).eqTrans ((mapTwo .add assumeEq (.refl _)).eqTrans (succMul _ _).symmEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero] using h

def mulAdd (x y z : Term n) : Proof Δ (.eq (.binary .mul x (.binary .add y z)) (.binary .add (.binary .mul x y) (.binary .mul x z))) := by
  let l : Term (n+1) := (.binary .mul (rise x) (.binary .add (rise y) (.var 0)))
  let r : Term (n+1) := (.binary .add (.binary .mul (rise x) (rise y)) (.binary .mul (rise x) (.var 0)))
  have h : Proof Δ ((Formula.eq l r).instantiate z) := by
    refine eqInd l r z ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (mapTwo .mul (.refl _) (addZero _)).eqTrans
        ((mapTwo .add (.refl _) (mulZero _)).eqTrans (addZero _)).symmEq
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero]
      exact (mapTwo .mul (.refl _) (addSucc _ _)).eqTrans ((mulSucc _ _).eqTrans
        ((mapTwo .add assumeEq (.refl _)).eqTrans ((addAssoc _ _ _).eqTrans
          (mapTwo .add (.refl _) (mulSucc _ _)).symmEq)))
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst, Fin.cases_zero] using h

def sq (x : Term n) := Term.binary .mul x x

def squareNext (x : Term n) :
    Proof Δ (.eq (sq (.unary .succ x)) (.unary .succ (.binary .add (sq x) (.binary .add x x)))) :=
  (mulSucc _ _).eqTrans ((mapTwo .add (succMul x x) (.refl _)).eqTrans
    ((addSucc _ _).eqTrans (mapOne .succ (addAssoc _ _ _))))

def squareExtra (x d : Term n) :=
  Term.binary .add (.binary .mul x d) (.binary .mul (.binary .add x d) d)

def squareSum (x d : Term n) :
    Proof Δ (.eq (sq (.binary .add x d)) (.binary .add (sq x) (squareExtra x d))) :=
  (mulAdd _ x d).eqTrans ((mapTwo .add ((mulComm _ x).eqTrans (mulAdd x x d))
    (.refl _)).eqTrans (addAssoc _ _ _))

end TimeTravelZF.Aux.Replay.Numeric.Internal
