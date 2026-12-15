import TimeTravelZF.FixedZF

/-!
# Numeral parameters in the ZF translation

The program grows the formula for a numeral by adding a successor relation and
one existential witness at each step. It quotes only fixed formulas structurally.
For a single parameter the inner existential binds that numeral at slot zero of
the translated matrix, leaving slot one for the least inductive set.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program

open Schema Stopping

private def numeralStep (B : ZF.Formula) : Program 2 :=
  exP (conjP (.proj 1) (fixedZF 2 B))

private theorem numeralStep_eval (B A : ZF.Formula) (n : Nat) :
    (numeralStep B).eval (two n A.code) = (ZF.Formula.ex (.conj A B)).code := by
  have prev : (proj (n := 2) 1).eval (two n A.code) = A.code := rfl
  exact eval_exP (eval_conjP prev (eval_fixedZF B (two n A.code)))

private def grow (A B : ZF.Formula) : Program 1 :=
  .recNat (fixedZF 0 A) (numeralStep B)

private theorem grow_eval (A B : ZF.Formula) (F : Nat → ZF.Formula)
    (base : F 0 = A) (next : ∀ k, F (k + 1) = .ex (.conj (F k) B)) (n : Nat) :
    (grow A B).eval (Fin.cases n Fin.elim0) = (F n).code := by
  induction n with
  | zero =>
    exact (eval_fixedZF A Fin.elim0).trans (congrArg ZF.Formula.code base.symm)
  | succ n ih =>
    have h := congrArg (fun u ↦ (numeralStep B).eval (two n u)) ih
    exact h.trans ((numeralStep_eval B (F n) n).trans (congrArg ZF.Formula.code (next n).symm))

def numeralZF : Program 1 := grow (ZF.Omega.zero 0) (ZF.Omega.successor 0 1)

theorem eval_numeralZF (n : Nat) :
    numeralZF.eval (Fin.cases n Fin.elim0) = (ZF.Omega.numeral n).code :=
  grow_eval (ZF.Omega.zero 0) (ZF.Omega.successor 0 1) ZF.Omega.numeral rfl (fun _ ↦ rfl) n

private def enclose (S : Program 1) (W : ZF.Formula) : Program 2 :=
  exP (conjP (fixedZF 2 W) (exP (conjP (S.apply₁ (.proj 1)) (.proj 0))))

private theorem enclose_eval (S : Program 1) (W B N : ZF.Formula) (n : Nat)
    (sn : S.eval (Fin.cases n Fin.elim0) = N.code) :
    (enclose S W).eval (two B.code n) =
      (ZF.Formula.ex (.conj W (.ex (.conj N B)))).code := by
  have body : (proj (n := 2) 0).eval (two B.code n) = B.code := rfl
  have param : (S.apply₁ (.proj 1)).eval (two B.code n) = N.code := by
    rw [app₁, project, last₂, sn]
  exact eval_exP (eval_conjP (eval_fixedZF W (two B.code n)) (eval_exP (eval_conjP param body)))

/-- Inputs are the translated matrix code followed by the numerical parameter. -/
def sentenceZF : Program 2 := enclose numeralZF (ZF.Omega.leastInductive 0)

theorem eval_sentenceZF (A : Signed.Formula) (n : Nat) :
    sentenceZF.eval (two (ZF.Omega.translate 1 A).code n) = (ZF.Omega.sentence A [n]).code :=
  (enclose_eval numeralZF (ZF.Omega.leastInductive 0) (ZF.Omega.translate 1 A)
    (ZF.Omega.numeral n) n (eval_numeralZF n)).trans
    (congrArg ZF.Formula.code (show ZF.Formula.ex (.conj (ZF.Omega.leastInductive 0)
      (.ex (.conj (ZF.Omega.numeral n) (ZF.Omega.translate 1 A)))) =
        ZF.Omega.sentence A [n] from rfl))

end TimeTravelZF.Arithmetic.Program
