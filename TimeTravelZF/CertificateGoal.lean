import TimeTravelZF.CertificateUniform
import TimeTravelZF.SpecializeProof

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program Stopping PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal

def arityP := pred.apply₁ ArityProgram.formulaArity
def arity (e : Nat) := arityP.eval (Fin.cases e Fin.elim0)
def atArity (f : Program 2) := f.apply₂ arityP (.proj 0)

theorem arityValue (e : Nat) : arity e = Signed.Arity.f e - 1 := by
  rw [arity,arityP,app₁,eval_pred]
  exact congrArg (fun i => i-1) (ArityProgram.eval_formula e)
theorem arityCode (A : Signed.Formula) : arity A.code = A.arity := by
  rw [arityValue,Signed.Arity.f_code]; rfl

theorem allCodes (e : Nat) : scopeTest.eval (two (arity e) e) = 1 ↔
    ∃ A : Signed.Formula, A.code = e := by
  rw [scopedIff,Signed.formArithAt_iff]
  constructor
  · rintro ⟨A,rfl,_⟩; exact ⟨A,rfl⟩
  · rintro ⟨A,rfl⟩; exact ⟨A,rfl,Nat.le_of_eq (arityCode A).symm⟩

theorem atEval (f : Program 2) (e : Nat) :
    (atArity f).eval (Fin.cases e Fin.elim0) = f.eval (two (arity e) e) := rfl

def unaryLaw (check : Program 3) (target f : Program 1) :=
  Formula.close 1 (.imp (admissible (.unary arityP (.var 0)) (.var 0))
    (.eq (.ternary check .zero (.unary target (.var 0)) (.unary f (.var 0))) .one))

def atEq {n : Nat} {Δ : List (Formula n)} (f : Program 2) (e : Term n) :
    Proof Δ (.eq (.unary (atArity f) e) (.binary f (.unary arityP e) e)) :=
  binaryComp f _ _ (Fin.cases e Fin.elim0) (.refl _)
    (.equation (.proj 0 (Fin.cases e Fin.elim0)))

def Open (check : Program 3) (target f : Program 2) : Formula 2 :=
  .imp (admissible (.var 0) (.var 1)) (succeeds check target f (.var 0) (.var 1))

def narrow (check : Program 3) (target f : Program 2)
    (h : Proof [] (Open check target f)) :
    Proof [] (unaryLaw check (atArity target) (atArity f)) := by
  let e := Term.var (n := 1) 0
  let m := Term.unary arityP e
  have r : Proof [] (.imp (admissible m e) (succeeds check target f m e)) := by
    have d := Specialize.closed (Δ := []) (slots m e) h
    simp only [Open,admissible,succeeds,Formula.subst,Term.subst_ternary,Term.subst_binary,
      Term.subst_zero,Term.subst_one,Term.subst] at d
    exact d
  exact Proof.close (.impIntro ((mapThree check (.refl _) (atEq target e) (atEq f e)).eqTrans
    (.impElim (PRA.under _ r) (.logical (.premise .zero)))))

open Inaccessible Inaccessible.Induction

def engine (k : Nat) := Scan.MP.dispatch (rules (language k)).last
def input (k : Nat) := Target.premiseP (program (Theory.check k))
def requirement (k : Nat) (f : Program 2) :=
  Proof [admissible (.var 0) (.var 1)]
    (child (engine k) (input k) Target.formP f (.var (n := 2) 0) (.var 1))

def openProof (k : Nat) (f : Program 2) (h : requirement k f) :
    Proof [] (Open (Checked.checker k) (Target.statement k) (generate f)) :=
  .impIntro (finish (engine k) (input k) Target.formP f _ _ h)

def parameterProof (k : Nat) (f : Program 2) (h : requirement k f) :
    Proof [] (law (Checked.checker k) (Target.statement k) (generate f)) :=
  Proof.close (openProof k f h)

def canonicalProof (k : Nat) (f : Program 2) (h : requirement k f) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k))
      (atArity (generate f))) :=
  narrow _ _ _ (openProof k f h)

theorem canonicalTarget (k : Nat) (A : Signed.Formula) :
    (atArity (Target.statement k)).eval (Fin.cases A.code Fin.elim0) =
      Checked.statement k A.arity A := by
  rw [atEval,arityCode,Target.statementEq k _ A (Nat.le_refl _)]

end TimeTravelZF.Arithmetic.Certificate.Uniform