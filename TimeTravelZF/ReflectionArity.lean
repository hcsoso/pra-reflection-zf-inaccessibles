import TimeTravelZF.CertificateGoal

/-! Specialize the parameter count in the closed generator law.
The formula code is the outer binder. The inner binder is the declared
number of parameters, including any that the formula does not use. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program Stopping PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction

def atCount (m : Nat) (f : Program 2) : Program 1 :=
  f.apply₂ (constNat 1 m) (.proj 0)

theorem atCountEval (m : Nat) (f : Program 2) (e : Nat) :
    (atCount m f).eval (Fin.cases e Fin.elim0) = f.eval (two m e) := by
  rw [atCount,app₂,eval_constNat]
  rfl

theorem fixedTarget (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    (atCount m (Target.statement k)).eval (Fin.cases A.code Fin.elim0) =
      Checked.statement k m A := by
  rw [atCountEval,Target.statementEq k m A ok]

def fixedLaw (m : Nat) (check : Program 3) (target f : Program 1) :=
  Formula.close 1 (.imp (admissible (.numeral m) (.var 0))
    (.eq (.ternary check .zero (.unary target (.var 0)) (.unary f (.var 0))) .one))

def atCountEq {n : Nat} {Δ : List (Formula n)} (m : Nat) (f : Program 2) (e : Term n) :
    Proof Δ (.eq (.unary (atCount m f) e) (.binary f (.numeral m) e)) :=
  binaryComp f _ _ (Fin.cases e Fin.elim0) (constantAt m _)
    (.equation (.proj 0 (Fin.cases e Fin.elim0)))

/-- A closed PRA proof for a single formula-code input at any fixed arity. -/
def narrowAt (m : Nat) (check : Program 3) (target f : Program 2)
    (h : Proof [] (law check target f)) :
    Proof [] (fixedLaw m check (atCount m target) (atCount m f)) := by
  let e := Term.var (n := 1) 0
  have r : Proof [] (.imp (admissible (.numeral m) e)
      (succeeds check target f (.numeral m) e)) := by
    have d := Specialize.closed (Δ := []) (Fin.elim0 : Fin 0 → Term 1) h
    simp only [law,Formula.close,Formula.subst,admissible,succeeds,
      Term.subst_ternary,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst] at d
    have u := Proof.allElim e d
    simp only [Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,
      Term.subst_zero,Term.subst_one] at u
    have v := Proof.allElim (.numeral m) u
    simp only [Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,
      Term.subst_zero,Term.subst_one] at v
    exact v
  exact Proof.close (.impIntro ((mapThree check (.refl _) (atCountEq m target e)
    (atCountEq m f e)).eqTrans (.impElim (PRA.under _ r) (.logical (.premise .zero)))))

end TimeTravelZF.Arithmetic.Certificate.Uniform
