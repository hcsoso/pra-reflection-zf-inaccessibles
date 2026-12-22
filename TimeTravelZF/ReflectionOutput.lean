import TimeTravelZF.CertificateSessionMinimumSeedSelectedReduction
import TimeTravelZF.CertificateSessionMinimumStandard

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open Program Stopping PRLogic PRA
open Inaccessible Inaccessible.Induction

private theorem evalLaw {check : Program 3} {target F : Program 2}
    (pf : Proof [] (Uniform.law check target F)) (m e : Nat)
    (valid : Signed.FormArithAt m e = true) :
    check.eval (three 0 (target.eval (two m e)) (F.eval (two m e))) = 1 := by
  have h := Pattern.Standard.sound pf Fin.elim0 (fun _ i => nomatch i)
  change ∀ e m : Nat, Uniform.scopeTest.eval (two m e) = 1 →
    check.eval (three 0 (target.eval (two m e)) (F.eval (two m e))) = 1 at h
  exact h e m ((Uniform.scopedIff m e).mpr valid)

/-- The same binary program produces a deduction code at every admissible
    parameter count, including counts greater than the formula's arity. -/
theorem outputOfResults {k : Nat} (h : MinimumFold.Pack.Physical.Setup.Results k) :
    ∃ F : Program 2, ∀ (m : Nat) (A : Signed.Formula), A.arity ≤ m →
      ∃ d : HistoryInduction.Proof (language k) [] (Theory.reflection k m A),
        F.eval (two m A.code) = deduction d := by
  obtain ⟨F, ⟨pf⟩, _⟩ := h
  refine ⟨F, ?_⟩
  intro m A ok
  have accepted := evalLaw pf m A.code (Signed.formArithAt_iff.mpr ⟨A, rfl, ok⟩)
  rw [Target.statementEq k m A ok] at accepted
  exact (Checked.checkerIff k m A _).mp accepted

end TimeTravelZF.Arithmetic.Certificate
